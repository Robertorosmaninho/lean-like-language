/* Runtime do código C gerado pelo lll (o papel do lean.h).
 *
 * Valores: um Nat pequeno (< 2^63) é um escalar (n << 1) | 1, sem alocação, como no Lean; um Nat grande é um
 * objeto com um mpz_t do GMP. Uma lista é um ponteiro para uma célula cons; [] é o escalar 1 (box 0). Bool é
 * uint8_t sem caixa. Objetos têm contagem de referências; células únicas são reaproveitadas pelo código gerado.
 * A memória vem de listas livres de blocos de 24 bytes, como o alocador de objetos pequenos do Lean.
 */
#ifndef LLL_H
#define LLL_H

/* Só cabeçalhos freestanding, como o lean.h: o toolchain do Lean não traz os da libc. O pouco que se usa dela é
 * declarado aqui. */
#include <stddef.h>
#include <stdint.h>

void *malloc(size_t);
void free(void *);
void abort(void);
void _exit(int);
long write(int, const void *, size_t);

/* As poucas funções do GMP usadas, declaradas aqui como no gmp.h (ABI estável desde o GMP 4). Assim basta a
 * libgmp, como no toolchain do Lean, que traz libgmp.a mas não o gmp.h. */
typedef struct { int _mp_alloc; int _mp_size; void *_mp_d; } __mpz_struct;
typedef __mpz_struct mpz_t[1];
#define mpz_init __gmpz_init
#define mpz_init_set __gmpz_init_set
#define mpz_init_set_ui __gmpz_init_set_ui
#define mpz_init_set_str __gmpz_init_set_str
#define mpz_clear __gmpz_clear
#define mpz_set __gmpz_set
#define mpz_add __gmpz_add
#define mpz_sub __gmpz_sub
#define mpz_mul __gmpz_mul
#define mpz_fdiv_q __gmpz_fdiv_q
#define mpz_fdiv_r __gmpz_fdiv_r
#define mpz_cmp __gmpz_cmp
#define mpz_sizeinbase __gmpz_sizeinbase
#define mpz_get_ui __gmpz_get_ui
#define mpz_get_str __gmpz_get_str
void mpz_init(__mpz_struct *);
void mpz_init_set(__mpz_struct *, const __mpz_struct *);
void mpz_init_set_ui(__mpz_struct *, unsigned long);
int mpz_init_set_str(__mpz_struct *, const char *, int);
void mpz_clear(__mpz_struct *);
void mpz_set(__mpz_struct *, const __mpz_struct *);
void mpz_add(__mpz_struct *, const __mpz_struct *, const __mpz_struct *);
void mpz_sub(__mpz_struct *, const __mpz_struct *, const __mpz_struct *);
void mpz_mul(__mpz_struct *, const __mpz_struct *, const __mpz_struct *);
void mpz_fdiv_q(__mpz_struct *, const __mpz_struct *, const __mpz_struct *);
void mpz_fdiv_r(__mpz_struct *, const __mpz_struct *, const __mpz_struct *);
int mpz_cmp(const __mpz_struct *, const __mpz_struct *);
size_t mpz_sizeinbase(const __mpz_struct *, int);
unsigned long mpz_get_ui(const __mpz_struct *);
char *mpz_get_str(char *, int, const __mpz_struct *);
#define mpz_sgn(z) ((z)->_mp_size < 0 ? -1 : (z)->_mp_size > 0)

typedef uintptr_t obj;

#define LLL_LIKELY(x) __builtin_expect(!!(x), 1)
#define LLL_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define LLL_INLINE static inline __attribute__((always_inline))
#define LLL_NIL ((obj)1)

typedef struct { uint32_t rc; uint32_t tag; } lll_hdr; /* tag 0: cons; 1: Nat grande */
typedef struct { lll_hdr h; obj head; obj tail; } lll_cons;
typedef struct { lll_hdr h; __mpz_struct z; } lll_big;

_Static_assert(sizeof(lll_cons) == 24, "célula de 24 bytes");
_Static_assert(sizeof(lll_big) == 24, "Nat grande de 24 bytes");

LLL_INLINE int lll_is_scalar(obj o) { return (int)(o & 1); }
LLL_INLINE obj lll_box(uint64_t n) { return (obj)((n << 1) | 1); }
LLL_INLINE uint64_t lll_unbox(obj o) { return (uint64_t)(o >> 1); }

/* ------------------------------------------------------------------------------------------- memória */

static void *lll_free_list = 0;

static void lll_die(const char *msg) {
    size_t n = 0;
    while (msg[n]) n++;
    if (write(2, msg, n) < 0) _exit(4);
    _exit(3);
}

#ifdef LLL_DEBUG
/* Depuração (`lllc -DLLL_DEBUG`): cada bloco vem do malloc, para o AddressSanitizer pegar uso depois de liberar, e
 * os blocos vivos são contados; ao sair, sobrar algum é vazamento. */
static long lll_live = 0;
static void *lll_alloc24(void) { lll_live++; return malloc(24); }
static void lll_free24(void *p) { lll_live--; free(p); }
__attribute__((destructor)) static void lll_check_leaks(void) {
    if (lll_live != 0) { lll_die("lll: blocos vazaram\n"); }
}
#else

static void lll_refill(void) {
    enum { N = 4096 };
    char *chunk = (char *)malloc((size_t)N * 24);
    if (!chunk) lll_die("lll: sem memória\n");
    for (int i = 0; i < N - 1; i++) *(void **)(chunk + (size_t)i * 24) = chunk + (size_t)(i + 1) * 24;
    *(void **)(chunk + (size_t)(N - 1) * 24) = lll_free_list;
    lll_free_list = chunk;
}

LLL_INLINE void *lll_alloc24(void) {
    if (LLL_UNLIKELY(!lll_free_list)) lll_refill();
    void *p = lll_free_list;
    lll_free_list = *(void **)p;
    return p;
}

LLL_INLINE void lll_free24(void *p) { *(void **)p = lll_free_list; lll_free_list = p; }
#endif

static void lll_del(obj o);

LLL_INLINE void lll_inc(obj o) { if (!lll_is_scalar(o)) ((lll_hdr *)o)->rc++; }
LLL_INLINE void lll_dec(obj o) {
    if (!lll_is_scalar(o) && --((lll_hdr *)o)->rc == 0) lll_del(o);
}

/* Libera um objeto que chegou a zero; a cauda de uma lista é solta num laço, sem recursão. */
static void lll_del(obj o) {
    for (;;) {
        lll_hdr *h = (lll_hdr *)o;
        if (h->tag == 1) {
            mpz_clear(&((lll_big *)o)->z);
            lll_free24(h);
            return;
        }
        lll_cons *c = (lll_cons *)o;
        obj hd = c->head, tl = c->tail;
        lll_free24(c);
        lll_dec(hd);
        if (lll_is_scalar(tl) || --((lll_hdr *)tl)->rc != 0) return;
        o = tl;
    }
}

/* ------------------------------------------------------------------------------------------- listas */

LLL_INLINE obj lll_cons_reuse(obj ru, obj hd, obj tl) {
    lll_cons *c = ru ? (lll_cons *)ru : (lll_cons *)lll_alloc24();
    c->h.rc = 1;
    c->h.tag = 0;
    c->head = hd;
    c->tail = tl;
    return (obj)c;
}
LLL_INLINE obj lll_cons_new(obj hd, obj tl) { return lll_cons_reuse(0, hd, tl); }
LLL_INLINE obj lll_head(obj l) { return ((lll_cons *)l)->head; }
LLL_INLINE obj lll_tail(obj l) { return ((lll_cons *)l)->tail; }
LLL_INLINE int lll_unique(obj o) { return ((lll_hdr *)o)->rc == 1; }
LLL_INLINE void lll_dec_shared(obj o) { ((lll_hdr *)o)->rc--; } /* só quando rc > 1 */
LLL_INLINE void lll_free_cell(obj o) { lll_free24((void *)o); }   /* célula única cujos campos já foram movidos */

/* ------------------------------------------------------------------------------------------- Nat */

static obj lll_big_of(mpz_t z) { /* consome z; normaliza: o que cabe em 63 bits vira escalar */
    if (mpz_sizeinbase(z, 2) <= 63) {
        uint64_t v = (uint64_t)mpz_get_ui(z);
        mpz_clear(z);
        return lll_box(v);
    }
    lll_big *b = (lll_big *)lll_alloc24();
    b->h.rc = 1;
    b->h.tag = 1;
    b->z = *z;
    return (obj)b;
}

static void lll_to_mpz(mpz_t z, obj a) {
    if (lll_is_scalar(a)) mpz_init_set_ui(z, (unsigned long)lll_unbox(a));
    else mpz_init_set(z, &((lll_big *)a)->z);
}

static obj lll_nat_lit(const char *digits) {
    mpz_t z;
    mpz_init_set_str(z, digits, 10);
    return lll_big_of(z);
}

/* op: 0 add, 1 sub, 2 mul, 3 div, 4 mod; com a semântica do Lean (sub truncada, x/0 = 0, x%0 = x) */
static obj lll_nat_slow(int op, obj a, obj b) {
    mpz_t x, y, r;
    lll_to_mpz(x, a);
    lll_to_mpz(y, b);
    mpz_init(r);
    switch (op) {
    case 0: mpz_add(r, x, y); break;
    case 1: if (mpz_cmp(x, y) > 0) mpz_sub(r, x, y); break;
    case 2: mpz_mul(r, x, y); break;
    case 3: if (mpz_sgn(y) != 0) mpz_fdiv_q(r, x, y); break;
    default: if (mpz_sgn(y) != 0) mpz_fdiv_r(r, x, y); else mpz_set(r, x); break;
    }
    mpz_clear(x);
    mpz_clear(y);
    return lll_big_of(r);
}

static int lll_nat_cmp_slow(obj a, obj b) {
    mpz_t x, y;
    lll_to_mpz(x, a);
    lll_to_mpz(y, b);
    int c = mpz_cmp(x, y);
    mpz_clear(x);
    mpz_clear(y);
    return c;
}

/* Os argumentos são emprestados; o resultado é novo. */
LLL_INLINE obj lll_nat_add(obj a, obj b) {
    /* Soma com a tag e testa o carry. A forma do lean.h (tirar a tag, somar, testar o sinal) mediu 1,55 G contra
     * 1,12 G ciclos no laço dos primos. No fib as duas ficam dentro do ruído de layout, que só de alinhamento
     * varia 56-74 M ciclos. */
    obj r;
    if (LLL_LIKELY(lll_is_scalar(a & b)) && !__builtin_add_overflow(a, b - 1, &r)) return r;
    return lll_nat_slow(0, a, b);
}
LLL_INLINE obj lll_nat_sub(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a & b))) return a >= b ? a - b + 1 : lll_box(0);
    return lll_nat_slow(1, a, b);
}
LLL_INLINE obj lll_nat_mul(obj a, obj b) {
    uint64_t r;
    if (LLL_LIKELY(lll_is_scalar(a & b)) && !__builtin_mul_overflow(lll_unbox(a), lll_unbox(b), &r) &&
        r < ((uint64_t)1 << 63))
        return lll_box(r);
    return lll_nat_slow(2, a, b);
}
LLL_INLINE obj lll_nat_div(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a & b))) return lll_unbox(b) == 0 ? lll_box(0) : lll_box(lll_unbox(a) / lll_unbox(b));
    return lll_nat_slow(3, a, b);
}
LLL_INLINE obj lll_nat_mod(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a & b))) return lll_unbox(b) == 0 ? a : lll_box(lll_unbox(a) % lll_unbox(b));
    return lll_nat_slow(4, a, b);
}
LLL_INLINE uint8_t lll_nat_eq(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a) || lll_is_scalar(b))) return a == b; /* grandes nunca são escalares */
    return lll_nat_cmp_slow(a, b) == 0;
}
LLL_INLINE uint8_t lll_nat_le(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a & b))) return a <= b;
    return lll_nat_cmp_slow(a, b) <= 0;
}
LLL_INLINE uint8_t lll_nat_lt(obj a, obj b) {
    if (LLL_LIKELY(lll_is_scalar(a & b))) return a < b;
    return lll_nat_cmp_slow(a, b) < 0;
}
LLL_INLINE uint8_t lll_nat_is_zero(obj a) { return a == lll_box(0); }
LLL_INLINE obj lll_nat_pred(obj a) { /* a != 0 */
    if (LLL_LIKELY(lll_is_scalar(a))) return a - 2;
    return lll_nat_slow(1, a, lll_box(1));
}

/* ------------------------------------------------------------------------------------------- saída */

static void lll_write_line(const char *p, size_t n) {
    if (write(1, p, n) != (long)n) lll_die("lll: erro ao escrever\n");
}

static void lll_println_nat(obj a) {
    if (lll_is_scalar(a)) {
        char buf[24];
        size_t i = sizeof buf;
        uint64_t v = lll_unbox(a);
        buf[--i] = '\n';
        do { buf[--i] = (char)('0' + v % 10); v /= 10; } while (v);
        lll_write_line(buf + i, sizeof buf - i);
        return;
    }
    __mpz_struct *z = &((lll_big *)a)->z;
    size_t cap = mpz_sizeinbase(z, 10) + 2;
    char *buf = (char *)malloc(cap + 1);
    if (!buf) lll_die("lll: sem memória\n");
    mpz_get_str(buf, 10, z);
    size_t n = 0;
    while (buf[n]) n++;
    buf[n++] = '\n';
    lll_write_line(buf, n);
    free(buf);
}
static void lll_println_bool(uint8_t b) { if (b) lll_write_line("true\n", 5); else lll_write_line("false\n", 6); }
static void lll_unreachable(void) { lll_die("lll: caso impossível\n"); }

#endif
