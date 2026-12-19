# lean-like-language (`lll`)

Um subconjunto do Lean 4, escrito em [Rattle](https://github.com/anthropics/rattle). O Rattle prova o próprio `lll`
seguro (sem erro de memória e sem comportamento indefinido) quando o compila.

O objetivo é aceitar os mesmos arquivos `.lean` do subconjunto e fazer neles o mesmo trabalho que o Lean faz:
elaborar, checar tipos, terminação e provas num kernel, compilar para C nativo e executar. Assim a comparação de
desempenho é justa.

## Uso

```sh
lll check ARQ.lean [--no-proofs]   # como `lean ARQ.lean`: elabora e checa tudo no kernel, teoremas inclusive
lll c ARQ.lean SAIDA.c             # como `lean -c`: checa tudo e só então gera C
scripts/lllc SAIDA.c -o prog       # como `leanc`: compila o C com o runtime (runtime/lll.h)
lll run ARQ.lean                   # como `lean --run`: checa tudo e interpreta `main`
lll core ARQ.core                  # checa declarações escritas direto na linguagem do kernel
lll prelude                        # só checa o prelúdio
```

## Como funciona

O pipeline segue o do Lean 4.37:

1. **Léxico e parser** (`lex.rs`, `syntax.rs`).
2. **Elaborador** (`elab.rs`). Gera os mesmos termos que o Lean:
   - `match` vira árvores de `casesOn`.
   - Recursão estrutural vira `brecOn`, com `below` feito de `PProd`.
   - Os operadores passam pelas classes (`HAdd.hAdd Nat Nat Nat (instHAdd …)`, `OfNat.ofNat`, `BEq` via `instBEqOfDecidableEq`).
   - `if` passa por `ite` e `dite`.
   - `by decide` vira `of_decide_eq_true` sobre a instância `Decidable`, que é uma estrutura como no Lean 4.37.
3. **Kernel** (`kernel.rs`). É o que confere tudo:
   - Teoria de tipos dependentes com universos e indutivos, com recursores e `casesOn`.
   - Projeções, redução `whnf` e igualdade definicional com unfolding preguiçoso.
   - Eta e irrelevância de provas.
   - Literais `Nat` com aritmética de precisão arbitrária (`nat.rs`), acelerados como no kernel do Lean.
   - O prelúdio (`prelude.rs`) é escrito na linguagem do kernel e checado a cada execução.
   - Caminho rápido para igualdades entre termos fechados, como as de `decide` (`machine.rs`). É uma máquina
     call-by-need com ambientes e pilha explícita, como a redução preguiçosa do Coq, que o Lean não tem. Ela só
     afirma "iguais" quando os dois lados reduzem ao mesmo dado, e "diferentes" quando reduzem a literais ou
     construtores diferentes de um tipo fora de `Prop`. No resto, quem decide é o kernel.
4. **Backend C** (`codegen.rs`, `runtime/lll.h`). Segue o compilador do Lean:
   - IR em forma A-normal; `&&`/`||` não avaliam o segundo lado sem precisar.
   - Termos fechados do nível de cima de cada função são calculados uma vez só.
   - Inferência de parâmetros emprestados.
   - Contagem de referências com reset/reuse de células.
   - Chamadas de cauda viram laços.
   - Nat pequeno sem caixa, GMP para os grandes.
   - O `lllc` usa o mesmo clang, o mesmo sysroot e as mesmas flags do `leanc` quando o toolchain do Lean está instalado.
5. **Interpretador** (`interp.rs`), para o `lll run`.

## O subconjunto

- `def` com parâmetros e equações (`| p, q => e`).
- `theorem nome : a = b := by decide +kernel | by decide | by rfl | rfl`.
- Os tipos `Nat`, `Bool`, `List T` e `IO Unit`.
- `if`, `match`, e `do` com `IO.println (toString e)`.

## Diferenças que restam em relação ao Lean

Elas não mudam o trabalho feito no exemplo, mas existem:

- **Recursão:** só a estrutural (`brecOn`). Não há recursão bem fundada; o exemplo usa combustível onde precisaria dela.
- **`Nat.le`:** é definido como `Nat.ble n m = true`. No Lean é um indutivo; o `decide` dá no mesmo `Nat.ble`.
- **IO:** `String`, `IO`, `IO.println` e `toString` são axiomas no kernel. O `do` vira `IO.seq`, e não há a mônada `EStateM`.
- **Sem auxiliares do Lean:** não são geradas as definições auxiliares de `match` (`match_1`), as equações (`eq_1`…) nem `sizeOf`.
- **Padrões:** literais até 64 nos padrões.
- **Saída e memória:** o binário escreve direto com `write`; o Lean usa streams de `IO`. O runtime não tem threads nem objetos compartilhados entre threads (o Lean tem contagem atômica para eles).

## Compilar

Precisa de Linux x86-64 e de um `rattle` compilado em `../rattle` (veja o README do Rattle).

```sh
bazel build //:lll               # com provas e O3 (o build de verdade)
scripts/build-unproved.sh -O3    # rápido, sem provas, para desenvolver (precisa de RATTLE_LIB)
```

## Testes

```sh
tests/run.sh CAMINHO_ABSOLUTO_DO_LLL
```

Os testes cobrem:

- O prelúdio e os arquivos em `tests/core/ok` precisam passar; os de `tests/core/neg` (termos mal tipados) precisam ser recusados pelo kernel.
- `tests/Example.lean` e `tests/big.lean` precisam ser checados, provas inclusive; cada arquivo em `tests/neg/` precisa ser recusado.
- Para `Example.lean`, `big.lean` e `tests/c/*.lean`, o binário nativo precisa imprimir o mesmo que `lll run`. Ele é compilado com o runtime em modo de depuração (`-DLLL_DEBUG`), que acusa blocos de memória vazados.

`LLL_TEST_CFLAGS="-fsanitize=address,undefined"` liga também os sanitizers.
