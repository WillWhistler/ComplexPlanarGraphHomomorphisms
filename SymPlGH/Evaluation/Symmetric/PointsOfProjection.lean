module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import SymPlGH.Algebra.SuperStar.StarCorner

/-!
# Scalars of the unit and adjoints of linear combinations of points

In a `ℂ`-linear monoidal category whose unit has a nonzero identity, a scalar of the unit is determined by its action
on the identity (`smul_one_unit_inj`); a monoidal dagger conjugates the scalars of the unit (`adjoint_smul_one`) and
the coefficients of a linear combination of points (`adjoint_sum_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- Scalars of the unit are determined when its identity is nonzero. -/
theorem smul_one_unit_inj (h1 : 𝟙 (𝟙_ Q) ≠ 0) {c c' : ℂ} (h : c • 𝟙 (𝟙_ Q) = c' • 𝟙 (𝟙_ Q)) : c = c' := by
  have h' : (c - c') • 𝟙 (𝟙_ Q) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with hc | hc
  · exact sub_eq_zero.mp hc
  · exact absurd hc h1

variable (d : MonoidalDagger Q)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The adjoint of `c` times the identity is `star c` times the identity. -/
theorem adjoint_smul_one (c : ℂ) :
    d.adjoint (X := 𝟙_ Q) (Y := 𝟙_ Q) (c • 𝟙 (𝟙_ Q)) = (starRingEnd ℂ c) • 𝟙 (𝟙_ Q) := by
  rw [(d.adjoint (X := 𝟙_ Q) (Y := 𝟙_ Q)).map_smulₛₗ c (𝟙 (𝟙_ Q)), d.adjoint_id]

variable {V : Q}

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The adjoint of a combination of points is the conjugate combination of the adjoints. -/
theorem adjoint_sum_smul {m : ℕ} (a : Fin m → ℂ) (w : Fin m → (𝟙_ Q ⟶ V)) :
    d.adjoint (∑ l, a l • w l) = ∑ l, (starRingEnd ℂ (a l)) • d.adjoint (w l) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => LinearMap.map_smulₛₗ _ _ _

end SymPlGH.Evaluation.Symmetric
