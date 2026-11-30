import Mathlib

/-!
# Sets of reals amenable to each $L[x]$

Source: Trevor Wilson, MathOverflow, “Sets of reals amenable to each L[x]”.
https://mathoverflow.net/questions/102505/sets-of-reals-amenable-to-each-lx
Credit: @rantech-za

We use the set-theoretic convention that reals are subsets of `ZFSet.omega`.
A cone is an upper cone for Turing reducibility on the characteristic functions
of these reals.
-/

namespace OMA.S_mo_102505

universe u

/-- Membership, with an additional unary predicate in the relativized language. -/
inductive RelSymbol : Bool → ℕ → Type
  | mem {relative : Bool} : RelSymbol relative 2
  | predicate : RelSymbol true 1

def setLanguage (relative : Bool) : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := RelSymbol relative

/-- Quantifiers range over `M`. In the relativized language the predicate is
interpreted as membership in `x` restricted to `M`. -/
abbrev setStructure (relative : Bool) (M : Set ZFSet.{u}) (x : ZFSet.{u}) :
    (setLanguage relative).Structure M where
  funMap f := Empty.elim f
  RelMap R := match R with
    | .mem => fun v => (v 0).val ∈ (v 1).val
    | .predicate => fun v => (v 0).val ∈ x

/-- The definable subsets of a set, allowing parameters from that set and the
unary predicate for the relativizing real. -/
def defOver (x s : ZFSet.{u}) : ZFSet.{u} :=
  let M : Set ZFSet.{u} := {y | y ∈ s}
  letI := setStructure true M x
  (ZFSet.powerset s).sep fun a =>
    (Set.univ : Set M).Definable₁ (setLanguage true) {y | y.val ∈ a}

/-- The stages of the constructible hierarchy relative to the predicate for `x`. -/
noncomputable def constructibleStage (x : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ s => defOver x s)
    (fun o _ earlier => ZFSet.iUnion fun β : Set.Iio o => earlier β.val β.property)

/-- Membership in the class $L[x]$. -/
def constructible (x a : ZFSet.{u}) : Prop :=
  ∃ α : Ordinal.{u}, a ∈ constructibleStage x α

/-- The trace $A \cap L[x]$, represented as a set rather than a class. -/
def trace (A x : ZFSet.{u}) : ZFSet.{u} :=
  A.sep (constructible x)

/-- Definability in the pure membership structure of $L[x]$, using ordinal
parameters and the real parameter `z`. A defining formula uses only finitely
many parameters even though the allowed parameter set includes all ordinals. -/
def ordinalDefinableFrom (x z a : ZFSet.{u}) : Prop :=
  let M : Set ZFSet.{u} := {y | constructible x y}
  letI := setStructure false M ∅
  ∃ ha : a ∈ M, z ∈ M ∧
    ({p : M | p.val = z ∨ p.val.IsOrdinal} : Set M).Definable₁
      (setLanguage false) ({⟨a, ha⟩} : Set M)

/-- The characteristic function of a real coded as a subset of `ω`. -/
noncomputable def characteristic (x : ZFSet.{u}) (n : ℕ) : ℕ :=
  open Classical in
  if ZFSet.mk (PSet.ofNat n) ∈ x then 1 else 0

/-- Wilson's question: does amenability to every $L[x]$ imply ordinal
definability of the trace from a single real parameter on a cone? -/
theorem main :
    ∀ A : ZFSet.{u}, A ⊆ ZFSet.powerset ZFSet.omega →
      (∀ x : ZFSet.{u}, x ⊆ ZFSet.omega → constructible x (trace A x)) →
      ∃ z b : ZFSet.{u}, z ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega ∧
        ∀ x : ZFSet.{u}, x ⊆ ZFSet.omega →
          TuringReducible (fun n => Part.some (characteristic b n))
            (fun n => Part.some (characteristic x n)) →
          ordinalDefinableFrom x z (trace A x) := by
  sorry

end OMA.S_mo_102505
