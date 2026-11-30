import Mathlib

/-!
# Strange normal subgroups of profinite groups

Source: Colin Reid, https://mathoverflow.net/questions/106312/strange-normal-subgroups-of-profinite-groups
Credit: @rantech-za

We state the existence asked for in the question. Direct indecomposability rules out a
topological direct product of two nontrivial factors. Here the condition is also equivalent
to abstract direct indecomposability: each open subgroup has trivial center by the abelian
normal subgroup condition, and in a centerless group any two abstract direct factors are
each other's centralizers, hence closed. The abelian normal subgroup condition excludes only
nontrivial subgroups; it does not require the abelian subgroup to be closed.
-/

namespace OMA.S_mo_106312

/-- Two closed normal subgroups giving an internal direct product cannot both be nontrivial. -/
def IsDirectlyIndecomposable (U : Type*) [Group U] [TopologicalSpace U] : Prop :=
  ∀ A B : Subgroup U, A.Normal → B.Normal →
    IsClosed (A : Set U) → IsClosed (B : Set U) → IsCompl A B → A = ⊥ ∨ B = ⊥

theorem main :
    ∃ (G : ProfiniteGrp) (N : Subgroup G),
      Infinite G ∧ N.Normal ∧ Dense (N : Set G) ∧
      (∀ K : Subgroup G, K.Normal → IsClosed (K : Set G) → K ≤ N → K = ⊥) ∧
      (∀ U : OpenSubgroup G, IsDirectlyIndecomposable U ∧
        ∀ A : Subgroup U, A.Normal → IsMulCommutative A → A = ⊥) := by
  sorry

end OMA.S_mo_106312
