import Mathlib

/-!
# Adjunction between Pro and Ind Completions

Source: https://mathoverflow.net/questions/102967/adjunction-between-pro-and-ind-completions
Author of the question: Rob Myers
Credit: @rantech-za

This states the negative answer to the first question, about faithfulness and preservation
of epimorphisms and monomorphisms. The remaining questions ask for other preservation
properties and references, not for specific propositions.

We use the usual small filtered/cofiltered interpretation of directed colimits and inverse
limits. The two isomorphism hypotheses express restriction along the canonical embeddings.
Together with the respective preservation hypotheses they characterize the extensions up to
natural isomorphism.

For the negative answer, take a small skeleton of countable sets. The pro-object given by
the inclusions of the tails of ℕ has ordinary limit ∅. Yoneda preserves this limit, so its
image under U is the ind-object represented by ∅. The two constant maps from the tail
system to the constant two-element pro-object are distinct: they differ at every stage,
and equality of maps to a constant object would require equality at some later stage.
Under U they become the same map from the representable ∅ to the representable two-element set.
-/

namespace OMA.S_mo_102967

open CategoryTheory CategoryTheory.Limits

universe u

/-- The pro-completion of a small category, dual to the ind-completion of its opposite. -/
abbrev ProCompletion (C : Type u) [SmallCategory C] := (Ind Cᵒᵖ)ᵒᵖ

/-- The embedding as constant pro-objects. -/
noncomputable def proYoneda (C : Type u) [SmallCategory C] : C ⥤ ProCompletion C :=
  (Ind.yoneda (C := Cᵒᵖ)).rightOp

theorem main :
    ¬ (∀ (C : Type u) [SmallCategory C] [HasFiniteLimits C] [HasFiniteColimits C]
        (F : Ind C ⥤ ProCompletion C) (U : ProCompletion C ⥤ Ind C),
        Nonempty (F ⊣ U) →
        Nonempty (Ind.yoneda ⋙ F ≅ proYoneda C) →
        Nonempty (proYoneda C ⋙ U ≅ Ind.yoneda) →
        PreservesFilteredColimitsOfSize.{u, u} F →
        PreservesCofilteredLimitsOfSize.{u, u} U →
        (F.Faithful ∧ F.PreservesEpimorphisms ∧ F.PreservesMonomorphisms) ∧
        (U.Faithful ∧ U.PreservesEpimorphisms ∧ U.PreservesMonomorphisms)) := by
  sorry

end OMA.S_mo_102967
