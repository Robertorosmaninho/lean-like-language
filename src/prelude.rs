// O prelúdio do lll, na sintaxe core (ver kparse.rs). Segue as definições do prelúdio do Lean 4 sempre que o
// subconjunto permite; as diferenças estão marcadas com "Lean:". Tudo aqui passa pelo kernel a cada execução.

pub const PRELUDE: &str = "
inductive PUnit.{u} : Sort u where
  | unit : PUnit.{u}

def Unit : Type := PUnit.{1}

inductive PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v) where
  | mk : α → β → PProd.{u, v} α β

def PProd.fst.{u, v} : (α : Sort u) → (β : Sort v) → PProd.{u, v} α β → α :=
  fun (α : Sort u) (β : Sort v) (p : PProd.{u, v} α β) =>
    PProd.casesOn.{u, u, v} α β (fun (x : PProd.{u, v} α β) => α) p (fun (a : α) (b : β) => a)

def PProd.snd.{u, v} : (α : Sort u) → (β : Sort v) → PProd.{u, v} α β → β :=
  fun (α : Sort u) (β : Sort v) (p : PProd.{u, v} α β) =>
    PProd.casesOn.{v, u, v} α β (fun (x : PProd.{u, v} α β) => β) p (fun (a : α) (b : β) => b)

inductive True : Prop where
  | intro : True

inductive False : Prop where

def False.elim.{u} : (C : Sort u) → False → C :=
  fun (C : Sort u) (h : False) => False.rec.{u} (fun (x : False) => C) h

def Not : Prop → Prop := fun (a : Prop) => a → False

inductive Eq.{u} (α : Sort u) (a : α) : α → Prop where
  | refl : Eq.{u} α a a

inductive Bool : Type where
  | false : Bool
  | true : Bool

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

inductive List.{u} (α : Type u) : Type u where
  | nil : List.{u} α
  | cons : α → List.{u} α → List.{u} α

inductive Decidable (p : Prop) : Type where
  | isFalse : (p → False) → Decidable p
  | isTrue : p → Decidable p

-- Bool

def Bool.not : Bool → Bool :=
  fun (b : Bool) => Bool.casesOn.{1} (fun (x : Bool) => Bool) b Bool.true Bool.false

def and : Bool → Bool → Bool :=
  fun (x y : Bool) => Bool.casesOn.{1} (fun (z : Bool) => Bool) x Bool.false y

def or : Bool → Bool → Bool :=
  fun (x y : Bool) => Bool.casesOn.{1} (fun (z : Bool) => Bool) x y Bool.true

theorem Bool.false_ne_true : Eq.{1} Bool Bool.false Bool.true → False :=
  fun (h : Eq.{1} Bool Bool.false Bool.true) =>
    Eq.rec.{0, 1} Bool Bool.false
      (fun (b : Bool) (e : Eq.{1} Bool Bool.false b) => Bool.casesOn.{1} (fun (x : Bool) => Prop) b True False)
      True.intro Bool.true h

theorem Bool.true_ne_false : Eq.{1} Bool Bool.true Bool.false → False :=
  fun (h : Eq.{1} Bool Bool.true Bool.false) =>
    Eq.rec.{0, 1} Bool Bool.true
      (fun (b : Bool) (e : Eq.{1} Bool Bool.true b) => Bool.casesOn.{1} (fun (x : Bool) => Prop) b False True)
      True.intro Bool.false h

-- Lean: instDecidableEqBool = Bool.decEq, por casamento nos dois argumentos.
def instDecidableEqBool : (a b : Bool) → Decidable (Eq.{1} Bool a b) :=
  fun (a : Bool) =>
    Bool.casesOn.{1} (fun (x : Bool) => (b : Bool) → Decidable (Eq.{1} Bool x b)) a
      (fun (b : Bool) => Bool.casesOn.{1} (fun (y : Bool) => Decidable (Eq.{1} Bool Bool.false y)) b
        (Decidable.isTrue (Eq.{1} Bool Bool.false Bool.false) (Eq.refl.{1} Bool Bool.false))
        (Decidable.isFalse (Eq.{1} Bool Bool.false Bool.true) Bool.false_ne_true))
      (fun (b : Bool) => Bool.casesOn.{1} (fun (y : Bool) => Decidable (Eq.{1} Bool Bool.true y)) b
        (Decidable.isFalse (Eq.{1} Bool Bool.true Bool.false) Bool.true_ne_false)
        (Decidable.isTrue (Eq.{1} Bool Bool.true Bool.true) (Eq.refl.{1} Bool Bool.true)))

def Decidable.decide : (p : Prop) → Decidable p → Bool :=
  fun (p : Prop) (h : Decidable p) =>
    Decidable.casesOn.{1} p (fun (x : Decidable p) => Bool) h (fun (n : p → False) => Bool.false) (fun (y : p) => Bool.true)

def ite.{u} : (α : Sort u) → (c : Prop) → Decidable c → α → α → α :=
  fun (α : Sort u) (c : Prop) (h : Decidable c) (t e : α) =>
    Decidable.casesOn.{u} c (fun (x : Decidable c) => α) h (fun (n : c → False) => e) (fun (y : c) => t)

theorem of_decide_eq_true : (p : Prop) → (h : Decidable p) → Eq.{1} Bool (Decidable.decide p h) Bool.true → p :=
  fun (p : Prop) (h : Decidable p) =>
    Decidable.casesOn.{0} p (fun (d : Decidable p) => Eq.{1} Bool (Decidable.decide p d) Bool.true → p) h
      (fun (n : p → False) (e : Eq.{1} Bool Bool.false Bool.true) => False.elim.{0} p (Bool.false_ne_true e))
      (fun (y : p) (e : Eq.{1} Bool Bool.true Bool.true) => y)

-- Nat: as operações são aceleradas pelo kernel em literais (como o GMP no Lean); as definições valem para o resto.

def Nat.pred : Nat → Nat :=
  fun (n : Nat) => Nat.casesOn.{1} (fun (x : Nat) => Nat) n Nat.zero (fun (k : Nat) => k)

def Nat.add : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) n (fun (k ih : Nat) => Nat.succ ih) m

def Nat.sub : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) n (fun (k ih : Nat) => Nat.pred ih) m

def Nat.mul : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) Nat.zero (fun (k ih : Nat) => Nat.add ih n) m

def Nat.beq : Nat → Nat → Bool :=
  fun (n : Nat) =>
    Nat.rec.{1} (fun (x : Nat) => Nat → Bool)
      (fun (m : Nat) => Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.true (fun (k : Nat) => Bool.false))
      (fun (k : Nat) (ih : Nat → Bool) (m : Nat) =>
        Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.false (fun (j : Nat) => ih j))
      n

def Nat.ble : Nat → Nat → Bool :=
  fun (n : Nat) =>
    Nat.rec.{1} (fun (x : Nat) => Nat → Bool)
      (fun (m : Nat) => Bool.true)
      (fun (k : Nat) (ih : Nat → Bool) (m : Nat) =>
        Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.false (fun (j : Nat) => ih j))
      n

-- Lean: div e mod são por recursão bem fundada; aqui, por recursão estrutural com combustível x + 1.
def Nat.div : Nat → Nat → Nat :=
  fun (x y : Nat) =>
    Nat.rec.{1} (fun (f : Nat) => Nat → Nat)
      (fun (a : Nat) => Nat.zero)
      (fun (f : Nat) (ih : Nat → Nat) (a : Nat) =>
        Bool.casesOn.{1} (fun (b : Bool) => Nat) (and (Nat.ble y a) (Bool.not (Nat.beq y Nat.zero)))
          Nat.zero (Nat.succ (ih (Nat.sub a y))))
      (Nat.succ x) x

def Nat.mod : Nat → Nat → Nat :=
  fun (x y : Nat) =>
    Nat.rec.{1} (fun (f : Nat) => Nat → Nat)
      (fun (a : Nat) => a)
      (fun (f : Nat) (ih : Nat → Nat) (a : Nat) =>
        Bool.casesOn.{1} (fun (b : Bool) => Nat) (and (Nat.ble y a) (Bool.not (Nat.beq y Nat.zero)))
          a (ih (Nat.sub a y)))
      (Nat.succ x) x

theorem Nat.succ_congr : (a b : Nat) → Eq.{1} Nat a b → Eq.{1} Nat (Nat.succ a) (Nat.succ b) :=
  fun (a b : Nat) (h : Eq.{1} Nat a b) =>
    Eq.rec.{0, 1} Nat a (fun (x : Nat) (e : Eq.{1} Nat a x) => Eq.{1} Nat (Nat.succ a) (Nat.succ x))
      (Eq.refl.{1} Nat (Nat.succ a)) b h

theorem Nat.succ_inj : (a b : Nat) → Eq.{1} Nat (Nat.succ a) (Nat.succ b) → Eq.{1} Nat a b :=
  fun (a b : Nat) (h : Eq.{1} Nat (Nat.succ a) (Nat.succ b)) =>
    Eq.rec.{0, 1} Nat (Nat.succ a) (fun (x : Nat) (e : Eq.{1} Nat (Nat.succ a) x) => Eq.{1} Nat a (Nat.pred x))
      (Eq.refl.{1} Nat a) (Nat.succ b) h

theorem Nat.zero_ne_succ : (a : Nat) → Eq.{1} Nat Nat.zero (Nat.succ a) → False :=
  fun (a : Nat) (h : Eq.{1} Nat Nat.zero (Nat.succ a)) =>
    Eq.rec.{0, 1} Nat Nat.zero
      (fun (x : Nat) (e : Eq.{1} Nat Nat.zero x) => Nat.casesOn.{1} (fun (y : Nat) => Prop) x True (fun (k : Nat) => False))
      True.intro (Nat.succ a) h

theorem Nat.succ_ne_zero : (a : Nat) → Eq.{1} Nat (Nat.succ a) Nat.zero → False :=
  fun (a : Nat) (h : Eq.{1} Nat (Nat.succ a) Nat.zero) =>
    Eq.rec.{0, 1} Nat (Nat.succ a)
      (fun (x : Nat) (e : Eq.{1} Nat (Nat.succ a) x) => Nat.casesOn.{1} (fun (y : Nat) => Prop) x False (fun (k : Nat) => True))
      True.intro Nat.zero h

theorem Nat.eq_of_beq_eq_true : (n m : Nat) → Eq.{1} Bool (Nat.beq n m) Bool.true → Eq.{1} Nat n m :=
  fun (n : Nat) =>
    Nat.rec.{0} (fun (x : Nat) => (m : Nat) → Eq.{1} Bool (Nat.beq x m) Bool.true → Eq.{1} Nat x m)
      (fun (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq Nat.zero y) Bool.true → Eq.{1} Nat Nat.zero y) m
          (fun (h : Eq.{1} Bool Bool.true Bool.true) => Eq.refl.{1} Nat Nat.zero)
          (fun (j : Nat) (h : Eq.{1} Bool Bool.false Bool.true) =>
            False.elim.{0} (Eq.{1} Nat Nat.zero (Nat.succ j)) (Bool.false_ne_true h)))
      (fun (k : Nat) (ih : (m : Nat) → Eq.{1} Bool (Nat.beq k m) Bool.true → Eq.{1} Nat k m) (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq (Nat.succ k) y) Bool.true → Eq.{1} Nat (Nat.succ k) y) m
          (fun (h : Eq.{1} Bool Bool.false Bool.true) =>
            False.elim.{0} (Eq.{1} Nat (Nat.succ k) Nat.zero) (Bool.false_ne_true h))
          (fun (j : Nat) (h : Eq.{1} Bool (Nat.beq k j) Bool.true) => Nat.succ_congr k j (ih j h)))
      n

theorem Nat.ne_of_beq_eq_false : (n m : Nat) → Eq.{1} Bool (Nat.beq n m) Bool.false → Eq.{1} Nat n m → False :=
  fun (n : Nat) =>
    Nat.rec.{0} (fun (x : Nat) => (m : Nat) → Eq.{1} Bool (Nat.beq x m) Bool.false → Eq.{1} Nat x m → False)
      (fun (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq Nat.zero y) Bool.false → Eq.{1} Nat Nat.zero y → False) m
          (fun (h : Eq.{1} Bool Bool.true Bool.false) (e : Eq.{1} Nat Nat.zero Nat.zero) => Bool.true_ne_false h)
          (fun (j : Nat) (h : Eq.{1} Bool Bool.false Bool.false) (e : Eq.{1} Nat Nat.zero (Nat.succ j)) =>
            Nat.zero_ne_succ j e))
      (fun (k : Nat) (ih : (m : Nat) → Eq.{1} Bool (Nat.beq k m) Bool.false → Eq.{1} Nat k m → False) (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq (Nat.succ k) y) Bool.false → Eq.{1} Nat (Nat.succ k) y → False) m
          (fun (h : Eq.{1} Bool Bool.false Bool.false) (e : Eq.{1} Nat (Nat.succ k) Nat.zero) => Nat.succ_ne_zero k e)
          (fun (j : Nat) (h : Eq.{1} Bool (Nat.beq k j) Bool.false) (e : Eq.{1} Nat (Nat.succ k) (Nat.succ j)) =>
            ih j h (Nat.succ_inj k j e)))
      n

-- Lean: Nat.decEq, com `match h : Nat.beq n m`.
def Nat.decEq : (n m : Nat) → Decidable (Eq.{1} Nat n m) :=
  fun (n m : Nat) =>
    Bool.casesOn.{1} (fun (b : Bool) => Eq.{1} Bool (Nat.beq n m) b → Decidable (Eq.{1} Nat n m)) (Nat.beq n m)
      (fun (h : Eq.{1} Bool (Nat.beq n m) Bool.false) =>
        Decidable.isFalse (Eq.{1} Nat n m) (Nat.ne_of_beq_eq_false n m h))
      (fun (h : Eq.{1} Bool (Nat.beq n m) Bool.true) =>
        Decidable.isTrue (Eq.{1} Nat n m) (Nat.eq_of_beq_eq_true n m h))
      (Eq.refl.{1} Bool (Nat.beq n m))

-- Lean: Nat.le é um indutivo e Nat.decLe usa Nat.ble com dois lemas; aqui Nat.le é a própria igualdade booleana.
def Nat.le : Nat → Nat → Prop := fun (n m : Nat) => Eq.{1} Bool (Nat.ble n m) Bool.true

def Nat.decLe : (n m : Nat) → Decidable (Nat.le n m) :=
  fun (n m : Nat) => instDecidableEqBool (Nat.ble n m) Bool.true

def Nat.lt : Nat → Nat → Prop := fun (n m : Nat) => Nat.le (Nat.succ n) m

def Nat.decLt : (n m : Nat) → Decidable (Nat.lt n m) :=
  fun (n m : Nat) => Nat.decLe (Nat.succ n) m

-- Recursão estrutural: below e brecOn, como os que o Lean gera para cada indutivo.

def Nat.below.{u} : (motive : Nat → Sort u) → Nat → Sort (max 1 u) :=
  fun (motive : Nat → Sort u) (t : Nat) =>
    Nat.rec.{(max 1 u)+1} (fun (x : Nat) => Sort (max 1 u)) PUnit.{max 1 u}
      (fun (n : Nat) (ih : Sort (max 1 u)) => PProd.{u, max 1 u} (motive n) ih) t

def Nat.brecOn.{u} : (motive : Nat → Sort u) → (t : Nat) → ((n : Nat) → Nat.below.{u} motive n → motive n) → motive t :=
  fun (motive : Nat → Sort u) (t : Nat) (F : (n : Nat) → Nat.below.{u} motive n → motive n) =>
    PProd.fst.{u, max 1 u} (motive t) (Nat.below.{u} motive t)
      (Nat.rec.{max 1 u} (fun (n : Nat) => PProd.{u, max 1 u} (motive n) (Nat.below.{u} motive n))
        (PProd.mk.{u, max 1 u} (motive Nat.zero) (Nat.below.{u} motive Nat.zero)
          (F Nat.zero PUnit.unit.{max 1 u}) PUnit.unit.{max 1 u})
        (fun (n : Nat) (ih : PProd.{u, max 1 u} (motive n) (Nat.below.{u} motive n)) =>
          PProd.mk.{u, max 1 u} (motive (Nat.succ n)) (Nat.below.{u} motive (Nat.succ n)) (F (Nat.succ n) ih) ih)
        t)

def List.below.{u, v} : (α : Type v) → (motive : List.{v} α → Sort u) → List.{v} α → Sort (max 1 u) :=
  fun (α : Type v) (motive : List.{v} α → Sort u) (t : List.{v} α) =>
    List.rec.{(max 1 u)+1, v} α (fun (x : List.{v} α) => Sort (max 1 u)) PUnit.{max 1 u}
      (fun (h : α) (tl : List.{v} α) (ih : Sort (max 1 u)) => PProd.{u, max 1 u} (motive tl) ih) t

def List.brecOn.{u, v} : (α : Type v) → (motive : List.{v} α → Sort u) → (t : List.{v} α) →
    ((l : List.{v} α) → List.below.{u, v} α motive l → motive l) → motive t :=
  fun (α : Type v) (motive : List.{v} α → Sort u) (t : List.{v} α)
      (F : (l : List.{v} α) → List.below.{u, v} α motive l → motive l) =>
    PProd.fst.{u, max 1 u} (motive t) (List.below.{u, v} α motive t)
      (List.rec.{max 1 u, v} α (fun (l : List.{v} α) => PProd.{u, max 1 u} (motive l) (List.below.{u, v} α motive l))
        (PProd.mk.{u, max 1 u} (motive (List.nil.{v} α)) (List.below.{u, v} α motive (List.nil.{v} α))
          (F (List.nil.{v} α) PUnit.unit.{max 1 u}) PUnit.unit.{max 1 u})
        (fun (h : α) (tl : List.{v} α) (ih : PProd.{u, max 1 u} (motive tl) (List.below.{u, v} α motive tl)) =>
          PProd.mk.{u, max 1 u} (motive (List.cons.{v} α h tl)) (List.below.{u, v} α motive (List.cons.{v} α h tl))
            (F (List.cons.{v} α h tl) ih) ih)
        t)

-- Entrada e saída. Lean: String, IO e toString são definições de verdade; aqui são primitivas opacas, porque o
-- kernel só checa o tipo de `main` e nunca as avalia.
axiom String : Type
axiom IO : Type → Type
axiom IO.println : String → IO Unit
axiom IO.seq : IO Unit → IO Unit → IO Unit
axiom Nat.repr : Nat → String
axiom Bool.toString : Bool → String
";
