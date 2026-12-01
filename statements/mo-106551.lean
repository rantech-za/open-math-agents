import Mathlib

/-!
# Is this fragment of arithmetic on $p^{-infty} \mathbb Z$ decidable?

Source: Marty, [MathOverflow question 106551](https://mathoverflow.net/questions/106551).

We read the integer-domain function as a partial function on the ambient group
and represent it by its binary graph. This is the ordinary first-order relational
presentation of a partial function: a defined function value is expressed by the
graph with a variable for that value. No value is assigned to a noninteger argument.
-/

namespace OMA.S_mo_106551

open FirstOrder

/-- The rationals expressible as an integer divided by a nonnegative power of `p`. -/
def Carrier (p : ℕ) :=
  {q : ℚ // ∃ (k : ℕ) (z : ℤ), q = (z : ℚ) / (p : ℚ) ^ k}

inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2

inductive Rel : ℕ → Type
  | greater : Rel 2
  | integer : Rel 1
  | powerGraph : Rel 2

/-- Equality is logical equality, not a separate relation symbol. -/
def lang : Language := ⟨Func, Rel⟩

instance : Encodable (Σ k, lang.Functions k) :=
  Encodable.ofLeftInjection
    (fun s => match s with
      | ⟨_, .zero⟩ => (0 : ℕ)
      | ⟨_, .one⟩ => 1
      | ⟨_, .add⟩ => 2)
    (fun n => match n with
      | 0 => some ⟨0, Func.zero⟩
      | 1 => some ⟨0, Func.one⟩
      | 2 => some ⟨2, Func.add⟩
      | _ => none)
    (fun ⟨_, s⟩ => by cases s <;> rfl)

instance : Encodable (Σ k, lang.Relations k) :=
  Encodable.ofLeftInjection
    (fun s => match s with
      | ⟨_, .greater⟩ => (0 : ℕ)
      | ⟨_, .integer⟩ => 1
      | ⟨_, .powerGraph⟩ => 2)
    (fun n => match n with
      | 0 => some ⟨2, Rel.greater⟩
      | 1 => some ⟨1, Rel.integer⟩
      | 2 => some ⟨2, Rel.powerGraph⟩
      | _ => none)
    (fun ⟨_, s⟩ => by cases s <;> rfl)

/-- Interpret the source language on the rational localization at the powers of `p`. -/
abbrev arithmetic (p : ℕ) (hp : p.Prime) : lang.Structure (Carrier p) where
  funMap
    | Func.zero => fun _ => ⟨0, ⟨0, 0, by simp⟩⟩
    | Func.one => fun _ => ⟨1, ⟨0, 1, by simp⟩⟩
    | Func.add => fun v => ⟨(v 0).1 + (v 1).1, by
        obtain ⟨k, a, ha⟩ := (v 0).2
        obtain ⟨l, b, hb⟩ := (v 1).2
        refine ⟨k + l, a * (p : ℤ) ^ l + b * (p : ℤ) ^ k, ?_⟩
        have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [ha, hb, pow_add]
        push_cast
        field_simp⟩
  RelMap
    | Rel.greater => fun v => (v 0).1 > (v 1).1
    | Rel.integer => fun v => ∃ z : ℤ, (v 0).1 = (z : ℚ)
    | Rel.powerGraph => fun v =>
        ∃ z : ℤ, (v 0).1 = (z : ℚ) ∧ (v 1).1 = (p : ℚ) ^ z

def theory (p : ℕ) (hp : p.Prime) : lang.Theory :=
  letI := arithmetic p hp
  lang.completeTheory (Carrier p)

/-- Gödel numbering using Mathlib's first-order syntax encoding. -/
def sentenceCode (φ : lang.Sentence) : ℕ :=
  Encodable.encode φ.listEncode

/-- The positive answer to Marty's question, for each fixed prime. -/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime), ∃ decideTruth : ℕ → Bool, Computable decideTruth ∧
      ∀ φ : lang.Sentence, decideTruth (sentenceCode φ) = true ↔ φ ∈ theory p hp := by
  sorry

end OMA.S_mo_106551
