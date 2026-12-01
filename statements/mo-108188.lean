import Mathlib

/-!
# Tensorial decomposition of B(H)

Source: TrzyTrypy, https://mathoverflow.net/questions/108188/tensorial-decomposition-of-bh
Credit: @rantech-za

For an arbitrary infinite-dimensional complex Hilbert space, this states the
existence question with the two norm choices allowed by the post: the Banach-space
projective norm, or a reasonable crossnorm that is an algebra norm. The factors
need not be unital or have involutions. The isomorphism need not be isometric.

We specify the isomorphism on the norm-dense algebraic tensor product: a
multiplicative complex-linear embedding with two-sided norm bounds and dense
range extends to an isomorphism from the norm completion onto the operator
algebra. Density here is in operator norm, not the weak operator topology.
-/

namespace OMA.S_mo_108188

open scoped TensorProduct

universe u

/-- A two-element family for Mathlib's projective seminorm. -/
abbrev Factors (A B : Type u) : Unit ⊕ Unit → Type u
  | .inl _ => A
  | .inr _ => B

instance (A B : Type u) [NormedAddCommGroup A] [NormedAddCommGroup B] :
    ∀ i, NormedAddCommGroup (Factors A B i)
  | .inl _ => inferInstanceAs (NormedAddCommGroup A)
  | .inr _ => inferInstanceAs (NormedAddCommGroup B)

instance (A B : Type u) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℂ A] [NormedSpace ℂ B] :
    ∀ i, NormedSpace ℂ (Factors A B i)
  | .inl _ => inferInstanceAs (NormedSpace ℂ A)
  | .inr _ => inferInstanceAs (NormedSpace ℂ B)

/-- Transport Mathlib's two-factor projective seminorm to the binary algebraic
tensor product. Over the complex numbers this is a norm. -/
noncomputable def projectiveNorm (A B : Type u)
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℂ A] [NormedSpace ℂ B] : Seminorm ℂ (A ⊗[ℂ] B) :=
  PiTensorProduct.projectiveSeminorm.comp
    ((PiTensorProduct.tmulEquivDep ℂ (Factors A B)).toLinearMap ∘ₗ
      TensorProduct.map
        (PiTensorProduct.subsingletonEquiv
          (R := ℂ) (s := fun i : Unit => Factors A B (.inl i)) ()).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv
          (R := ℂ) (s := fun i : Unit => Factors A B (.inr i)) ()).symm.toLinearMap)

/-- A crossnorm is reasonable if the elementary tensors of continuous linear
functionals also satisfy the dual crossnorm bound. -/
def IsReasonableCrossnorm {A B : Type u}
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℂ A] [NormedSpace ℂ B] (α : Seminorm ℂ (A ⊗[ℂ] B)) : Prop :=
  (∀ a b, α (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖) ∧
  (∀ (f : A →L[ℂ] ℂ) (g : B →L[ℂ] ℂ) (z : A ⊗[ℂ] B),
    ‖(TensorProduct.lid ℂ ℂ) (TensorProduct.map f.toLinearMap g.toLinearMap z)‖ ≤
      ‖f‖ * ‖g‖ * α z)

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H →
    ∃ (A B : Type u)
      (_ : NonUnitalNormedRing A) (_ : NormedSpace ℂ A) (_ : CompleteSpace A)
      (_ : IsScalarTower ℂ A A) (_ : SMulCommClass ℂ A A)
      (_ : NonUnitalNormedRing B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B)
      (_ : IsScalarTower ℂ B B) (_ : SMulCommClass ℂ B B),
      ¬ FiniteDimensional ℂ A ∧ ¬ FiniteDimensional ℂ B ∧
      ∃ (α : Seminorm ℂ (A ⊗[ℂ] B)),
        (α = projectiveNorm A B ∨
          (IsReasonableCrossnorm α ∧ ∀ x y, α (x * y) ≤ α x * α y)) ∧
        ∃ (f : (A ⊗[ℂ] B) →ₙₐ[ℂ] (H →L[ℂ] H)),
          Function.Injective f ∧ DenseRange f ∧
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            ∀ z, c * α z ≤ ‖f z‖ ∧ ‖f z‖ ≤ C * α z := by
  sorry

end OMA.S_mo_108188
