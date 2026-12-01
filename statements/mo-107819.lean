import Mathlib

/-!
# Kaplansky's theorem and Axiom of choice

Source: Ali Reza, https://mathoverflow.net/questions/107819/kaplanskys-theorem-and-axiom-of-choice
The module theorem is from Irving Kaplansky, *Projective Modules* (1958), Theorem 1.

We state the disjunctive positive reading of the question: over ZF the module
theorem is equivalent to Choice, or ZF plus the Boolean prime ideal theorem
proves the module theorem. The disjunction is between two entailments, not
inside a single entailment; negating it would say that neither alternative
holds. First-order entailment expresses provability by completeness. Lean's
metatheoretic choice is not an axiom of the object theory.
-/

namespace OMA.S_mo_107819

open FirstOrder

inductive MemSymbol : ℕ → Type where
  | mem : MemSymbol 2

def L : Language := ⟨fun _ => Empty, MemSymbol⟩

/-! Formula builders for Mathlib's first-order membership language. -/

namespace SetFormula

abbrev Var := ℕ
abbrev Form := (depth : ℕ) → Option (L.BoundedFormula Empty depth)

/-- Variables are absolute binder levels, starting at zero. -/
def term (x d : ℕ) : Option (L.Term (Empty ⊕ Fin d)) :=
  if h : x < d then some (.var (.inr ⟨x, h⟩)) else none

def mem (x y : Var) : Form := fun d => do
  let a ← term x d
  let b ← term y d
  return .rel MemSymbol.mem ![a, b]

def eq (x y : Var) : Form := fun d => do
  let a ← term x d
  let b ← term y d
  return .equal a b

def all (p : Var → Form) : Form := fun d => (p d (d + 1)).map .all
def ex (p : Var → Form) : Form := fun d => (p d (d + 1)).map (·.ex)
def neg (p : Form) : Form := fun d => (p d).map (·.not)

def imp (p q : Form) : Form := fun d => do
  let a ← p d
  let b ← q d
  return a.imp b

def both (p q : Form) : Form := fun d => do
  let a ← p d
  let b ← q d
  return a ⊓ b

def either (p q : Form) : Form := fun d => do
  let a ← p d
  let b ← q d
  return a ⊔ b

def iff (p q : Form) : Form := fun d => do
  let a ← p d
  let b ← q d
  return a.iff b

def conj (ps : List Form) : Form :=
  ps.foldr both (fun _ => some Language.BoundedFormula.falsum.not)

def allIn (s : Var) (p : Var → Form) : Form := all fun x => imp (mem x s) (p x)
def exIn (s : Var) (p : Var → Form) : Form := ex fun x => both (mem x s) (p x)

/-- Close the initial context of parameters. The fallback handles ill-scoped
inputs to this auxiliary builder; the sentences below use only in-scope levels. -/
def close (n : ℕ) (p : Form) : L.Sentence :=
  ((p n).getD .falsum).alls

/-- Substitute the indicated context levels for *all* free variables of a schema formula.
Mathlib's relabeling preserves the internally bound variables of the formula. -/
def use {n : ℕ} (p : L.Formula (Fin n)) (args : Fin n → Var) : Form := fun d =>
  if h : ∀ i, args i < d then
    some (Language.BoundedFormula.relabel (fun i => Sum.inr ⟨args i, h i⟩) p)
  else none

def subset (a b : Var) : Form := allIn a fun x => mem x b
def empty (a : Var) : Form := all fun x => neg (mem x a)
def nonemptySet (a : Var) : Form := ex fun x => mem x a

def unorderedPair (p a b : Var) : Form :=
  all fun x => iff (mem x p) (either (eq x a) (eq x b))

/-- Kuratowski pair, used also for the graphs of functions. -/
def orderedPair (p a b : Var) : Form :=
  ex fun s => ex fun t =>
    conj [unorderedPair s a a, unorderedPair t a b, unorderedPair p s t]

def successor (s x : Var) : Form :=
  all fun a => iff (mem a s) (either (mem a x) (eq a x))

def inductiveSet (a : Var) : Form :=
  both (exIn a empty) (allIn a fun x => exIn a fun s => successor s x)

def omegaSet (w : Var) : Form :=
  both (inductiveSet w) (all fun a => imp (inductiveSet a) (subset w a))

def edge (f x y : Var) : Form := exIn f fun p => orderedPair p x y

def functionOn (f a : Var) : Form :=
  both (allIn f fun p => exIn a fun x => ex fun y => orderedPair p x y)
    (allIn a fun x => ex fun y =>
      both (edge f x y) (all fun z => imp (edge f x z) (eq z y)))

def mapsTo (f a b : Var) : Form :=
  both (functionOn f a) (allIn a fun x => exIn b fun y => edge f x y)

def injects (f a b : Var) : Form :=
  both (mapsTo f a b) (allIn a fun x => allIn a fun y => allIn b fun z =>
    imp (both (edge f x z) (edge f y z)) (eq x y))

def product (p a b : Var) : Form :=
  all fun q => iff (mem q p) (exIn a fun x => exIn b fun y => orderedPair q x y)

def binaryOp (f a b c : Var) : Form :=
  ex fun p => both (product p a b) (mapsTo f p c)

def edge₂ (f x y z : Var) : Form :=
  ex fun p => both (orderedPair p x y) (edge f p z)

/-! All axioms of pure first-order ZF, including unbounded schemas. -/

def extensionalityBody : Form := all fun a => all fun b =>
  imp (all fun x => iff (mem x a) (mem x b)) (eq a b)

def extensionality : L.Sentence := close 0 extensionalityBody

def emptySetBody : Form := ex empty

def emptySet : L.Sentence := close 0 emptySetBody

def pairingBody : Form := all fun a => all fun b =>
  ex fun p => unorderedPair p a b

def pairing : L.Sentence := close 0 pairingBody

def unionBody : Form := all fun a => ex fun u =>
  all fun x => iff (mem x u) (exIn a fun b => mem x b)

def union : L.Sentence := close 0 unionBody

def powerSetBody : Form := all fun a => ex fun p =>
  all fun b => iff (mem b p) (subset b a)

def powerSet : L.Sentence := close 0 powerSetBody

def infinityBody : Form := ex inductiveSet

def infinity : L.Sentence := close 0 infinityBody

def foundationBody : Form := all fun a =>
  imp (nonemptySet a) (exIn a fun x => allIn a fun y => neg (mem y x))

def foundation : L.Sentence := close 0 foundationBody

def separationBody {n : ℕ} (p : L.Formula (Fin (n + 1))) : Form :=
  all fun a => ex fun b => all fun x =>
    iff (mem x b) (both (mem x a) (use p (Fin.snoc Fin.val x)))

def separation {n : ℕ} (p : L.Formula (Fin (n + 1))) : L.Sentence :=
  close n (separationBody p)

def replacementBody {n : ℕ} (p : L.Formula (Fin (n + 2))) : Form :=
  let rel := fun x y => use p (Fin.snoc (Fin.snoc Fin.val x) y)
  all fun a =>
    imp (allIn a fun x => ex fun y =>
        both (rel x y) (all fun z => imp (rel x z) (eq z y)))
      (ex fun b => all fun y => iff (mem y b) (exIn a fun x => rel x y))

def replacement {n : ℕ} (p : L.Formula (Fin (n + 2))) : L.Sentence :=
  close n (replacementBody p)

inductive IsZFAxiom : L.Sentence → Prop where
  | ext : IsZFAxiom extensionality
  | empty : IsZFAxiom emptySet
  | pair : IsZFAxiom pairing
  | union : IsZFAxiom SetFormula.union
  | power : IsZFAxiom powerSet
  | inf : IsZFAxiom infinity
  | foundation : IsZFAxiom SetFormula.foundation
  | sep {n : ℕ} (p : L.Formula (Fin (n + 1))) : IsZFAxiom (separation p)
  | repl {n : ℕ} (p : L.Formula (Fin (n + 2))) : IsZFAxiom (replacement p)

def ZF : L.Theory := {p | IsZFAxiom p}

/-- Every set of nonempty sets has a choice function. -/
def ACBody : Form := all fun a =>
  imp (allIn a nonemptySet) (ex fun f =>
    both (functionOn f a) (allIn a fun x => exIn x fun y => edge f x y))

def AC : L.Sentence := close 0 ACBody

end SetFormula

open SetFormula

/-! The fields below are variable levels for internal sets and operations,
not Lean types or externally chosen functions. -/

abbrev Expr := Var → Form

def value (x : Var) : Expr := fun y => SetFormula.eq y x

/-- Composition of operations coded by their internal function graphs. -/
def apply₂ (f : Var) (a b : Expr) : Expr := fun z =>
  ex fun x => ex fun y => conj [a x, b y, edge₂ f x y z]

def same (a b : Expr) : Form := ex fun x => both (a x) (b x)

def liesIn (a : Expr) (s : Var) : Form := exIn s a

structure AddData where
  carrier : Var
  addGraph : Var
  zero : Var

def AddData.add (G : AddData) : Expr → Expr → Expr := apply₂ G.addGraph

def AddData.isAbGroup (G : AddData) : Form :=
  conj [mem G.zero G.carrier, binaryOp G.addGraph G.carrier G.carrier G.carrier,
    allIn G.carrier fun x =>
      both (same (G.add (value G.zero) (value x)) (value x))
        (exIn G.carrier fun y => G.add (value x) (value y) G.zero),
    allIn G.carrier fun x => allIn G.carrier fun y =>
      same (G.add (value x) (value y)) (G.add (value y) (value x)),
    allIn G.carrier fun x => allIn G.carrier fun y => allIn G.carrier fun z =>
      same (G.add (G.add (value x) (value y)) (value z))
        (G.add (value x) (G.add (value y) (value z)))]

structure RingData extends AddData where
  mulGraph : Var
  one : Var

def RingData.mul (R : RingData) : Expr → Expr → Expr := apply₂ R.mulGraph

def RingData.isRing (R : RingData) : Form :=
  conj [R.toAddData.isAbGroup, mem R.one R.carrier,
    binaryOp R.mulGraph R.carrier R.carrier R.carrier,
    allIn R.carrier fun x =>
      both (same (R.mul (value R.one) (value x)) (value x))
        (same (R.mul (value x) (value R.one)) (value x)),
    allIn R.carrier fun x => allIn R.carrier fun y => allIn R.carrier fun z =>
      conj [same (R.mul (R.mul (value x) (value y)) (value z))
          (R.mul (value x) (R.mul (value y) (value z))),
        same (R.mul (value x) (R.add (value y) (value z)))
          (R.add (R.mul (value x) (value y)) (R.mul (value x) (value z))),
        same (R.mul (R.add (value x) (value y)) (value z))
          (R.add (R.mul (value x) (value z)) (R.mul (value y) (value z)))]
    ]

def allRings (p : RingData → Form) : Form :=
  all fun r => all fun add => all fun z => all fun mul => all fun one =>
    let R : RingData := ⟨⟨r, add, z⟩, mul, one⟩
    imp R.isRing (p R)

/-- BPI in the equivalent Boolean-ring presentation: a nonzero unital Boolean
ring has a proper prime ideal. This equivalence uses no Choice: in the usual
translation of Boolean algebras to rings, multiplication is meet and addition
is symmetric difference, and the two notions of prime ideal agree. -/
def BPIBody : Form := allRings fun R =>
  imp (both (neg (SetFormula.eq R.zero R.one))
      (allIn R.carrier fun x => R.mul (value x) (value x) x))
    (ex fun I => conj [subset I R.carrier, mem R.zero I, neg (mem R.one I),
      allIn I fun x => allIn I fun y => liesIn (R.add (value x) (value y)) I,
      allIn R.carrier fun r => allIn I fun x => liesIn (R.mul (value r) (value x)) I,
      allIn R.carrier fun x => allIn R.carrier fun y =>
        imp (liesIn (R.mul (value x) (value y)) I) (either (mem x I) (mem y I))])

def BPI : L.Sentence := close 0 BPIBody

structure ModuleData extends AddData where
  smulGraph : Var

def ModuleData.smul (M : ModuleData) : Expr → Expr → Expr := apply₂ M.smulGraph

def ModuleData.isModule (M : ModuleData) (R : RingData) : Form :=
  conj [M.toAddData.isAbGroup, binaryOp M.smulGraph R.carrier M.carrier M.carrier,
    allIn M.carrier fun x => M.smul (value R.one) (value x) x,
    allIn R.carrier fun r => allIn R.carrier fun s => allIn M.carrier fun x =>
      both (same (M.smul (R.mul (value r) (value s)) (value x))
          (M.smul (value r) (M.smul (value s) (value x))))
        (same (M.smul (R.add (value r) (value s)) (value x))
          (M.add (M.smul (value r) (value x)) (M.smul (value s) (value x)))),
    allIn R.carrier fun r => allIn M.carrier fun x => allIn M.carrier fun y =>
      same (M.smul (value r) (M.add (value x) (value y)))
        (M.add (M.smul (value r) (value x)) (M.smul (value r) (value y)))]

def allModules (R : RingData) (p : ModuleData → Form) : Form :=
  all fun m => all fun add => all fun z => all fun smul =>
    let M : ModuleData := ⟨⟨m, add, z⟩, smul⟩
    imp (M.isModule R) (p M)

def ModuleData.submodule (M : ModuleData) (R : RingData) (S : Var) : Form :=
  conj [subset S M.carrier, mem M.zero S,
    allIn S fun x => allIn S fun y => liesIn (M.add (value x) (value y)) S,
    allIn R.carrier fun r => allIn S fun x => liesIn (M.smul (value r) (value x)) S]

/-- Every submodule of `S` containing the indicated generators is all of `S`. -/
def ModuleData.spans (M : ModuleData) (R : RingData) (S : Var)
    (gens : Var → Form) : Form :=
  all fun T => imp
    (conj [M.submodule R T, subset T S, all fun x => imp (gens x) (mem x T)])
    (subset S T)

/-- There is a generating subset of `S` admitting an injection into the internal
`ω`. In particular finite and empty generating sets are allowed. -/
def ModuleData.countablyGenerated (M : ModuleData) (R : RingData) (w S : Var) : Form :=
  ex fun G => conj [subset G S, ex fun f => injects f G w,
    M.spans R S (fun x => mem x G)]

def ModuleData.trivialIntersection (M : ModuleData) (S T : Var) : Form :=
  allIn S fun x => imp (mem x T) (SetFormula.eq x M.zero)

/-- The ambient module is the direct sum of its submodules `S` and `T`. -/
def ModuleData.splits (M : ModuleData) (R : RingData) (S T : Var) : Form :=
  conj [M.submodule R S, M.submodule R T, M.trivialIntersection S T,
    allIn M.carrier fun x => exIn S fun s => exIn T fun t => edge₂ M.addGraph s t x]

/-- An arbitrary set of countably generated submodules of `S` whose union
spans `S`. For independence, each summand intersects the span of all the
others trivially. Equivalently, it intersects *some* submodule containing
all the others trivially (take the span for the converse). Passing from an
indexed internal sum to the set of its submodules just discards indices of
repeated zero summands. The empty family is allowed. -/
def ModuleData.decomposes (M : ModuleData) (R : RingData) (w S : Var) : Form :=
  ex fun D =>
    conj [allIn D fun P =>
        conj [M.submodule R P, subset P S, M.countablyGenerated R w P,
          ex fun T => conj [M.submodule R T, subset T S, M.trivialIntersection P T,
            allIn D fun Q => imp (neg (SetFormula.eq P Q)) (subset Q T)]
        ],
      M.spans R S (fun x => exIn D fun P => mem x P)]

/-- The full direct-summand theorem, for all unital rings and left modules.
The hypothesis is pointwise countable generation of each summand, not a
simultaneously chosen family of generating sequences. -/
def KaplanskyBody : Form := all fun w => imp (omegaSet w) <|
  allRings fun R => allModules R fun M =>
    imp (M.decomposes R w M.carrier) (all fun S => all fun T =>
      imp (M.splits R S T) (M.decomposes R w S))

def Kaplansky : L.Sentence := close 0 KaplanskyBody

theorem main :
    (ZF ⊨ᵇ Kaplansky.iff AC) ∨ (insert BPI ZF ⊨ᵇ Kaplansky) := by
  sorry

end OMA.S_mo_107819
