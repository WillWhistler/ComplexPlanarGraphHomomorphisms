module

public import SymPlGH.Literature.CompactOpeningKaroubiCurl
public import SymPlGH.Literature.CompactOpeningOrthogonalSum
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-! # Normalization of an odd curl on an invertible object -/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A scalar self-exchange contributes its scalar times the loop. -/
theorem selfExchangeCurl_scalar_loop {X D : C} (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    {z r : ℂ} (exchange : (β_ X X).hom = z • 𝟙 (X ⊗ X)) (loop : cup ≫ cap = r • 𝟙 (𝟙_ C)) :
    selfExchangeCurl cup cap = (z * r) • 𝟙 X := by
  simp only [selfExchangeCurl, exchange, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, loop, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id, smul_smul]

/-- For an invertible object with involutive self-exchange, an odd curl with a nonnegative
loop has loop one and fermionic self-exchange. -/
theorem selfExchange_normalized_of_odd_curl {X D : C} (unit : ScalarSimple (𝟙_ C))
    (inverse : TensorInverse X) (symmetric : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 (X ⊗ X))
    (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (loop : ∃ r : ℝ, 0 ≤ r ∧ cup ≫ cap = (r : ℂ) • 𝟙 (𝟙_ C))
    (odd : selfExchangeCurl cup cap = -𝟙 X) :
    cup ≫ cap = 𝟙 (𝟙_ C) ∧ (β_ X X).hom = -𝟙 (X ⊗ X) := by
  let simple := InvertibleLabel.scalarSimple_of_tensorInverse inverse unit
  let simpleTensor := InvertibleLabel.scalarSimple_of_tensorInverse (inverse.tensor inverse) unit
  obtain ⟨z, hz⟩ := simpleTensor.scalar (β_ X X).hom
  obtain ⟨r, hr, readLoop⟩ := loop
  have sq : z * z = 1 := smul_left_injective ℂ simpleTensor.id_ne_zero (by
    simpa only [hz, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, one_smul] using symmetric)
  have signs : z = 1 ∨ z = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two, mul_one] using sq)
  have prod : z * (r : ℂ) = -1 := smul_left_injective ℂ simple.id_ne_zero (by
    change (z * (r : ℂ)) • 𝟙 X = (-1 : ℂ) • 𝟙 X
    rw [← selfExchangeCurl_scalar_loop cup cap hz readLoop, odd, neg_smul, one_smul])
  have zNeg : z = -1 := signs.resolve_left fun eq => by
    have real := congrArg Complex.re prod
    rw [eq, one_mul, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at real
    linarith
  have rOne : r = 1 := by
    rw [zNeg, neg_one_mul] at prod
    have real := congrArg Complex.re prod
    simpa only [Complex.neg_re, Complex.ofReal_re, Complex.one_re, neg_inj] using real
  exact ⟨by rw [readLoop, rOne, Complex.ofReal_one, one_smul], by rw [hz, zNeg, neg_smul, one_smul]⟩

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjointSquare_nonnegative_scalar {d : ComplexDagger C} {A X : C}
    (h : ScalarSimple A) (τ : d.RowState A) (f : A ⟶ X) :
    ∃ r : ℝ, 0 ≤ r ∧ f ≫ d.adjoint f = (r : ℂ) • 𝟙 A := by
  by_cases live : f = 0
  · exact ⟨0, le_rfl, by rw [live, Limits.zero_comp, Complex.ofReal_zero, zero_smul]⟩
  · obtain ⟨r, hr, read⟩ := h.square_eq_positive_scalar τ f live
    exact ⟨r, hr.le, read⟩

section Corners

/-- The monoidal structure on `Karoubi C`. -/
local instance karoubiNormalizedCurlMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The braiding on `Karoubi C`. -/
local instance karoubiNormalizedCurlBraided : BraidedCategory (Karoubi C) := IdempotentCompletion.braided
/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance karoubiNormalizedCurlLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance karoubiNormalizedCurlMonoidalPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance karoubiNormalizedCurlMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The compressed cup and its compressed adjoint cap on self-adjoint corners have a
nonnegative scalar loop, read by the original faithful positive row at the unit. -/
theorem selfExchangeCorner_loop_nonnegative (d : MonoidalDagger C)
    (unit : ScalarSimple (𝟙_ C)) (τ : d.toComplexDagger.RowState (𝟙_ C)) (X D : Karoubi C)
    (selfX : d.adjoint X.p = X.p) (selfD : d.adjoint D.p = D.p) (cup : 𝟙_ C ⟶ D.X ⊗ X.X) :
    ∃ r : ℝ, 0 ≤ r ∧ selfExchangeCupCorner X D cup ≫ selfExchangeCapCorner X D (d.adjoint cup) =
      (r : ℂ) • 𝟙 (𝟙_ (Karoubi C)) := by
  let v := cup ≫ (D.p ⊗ₘ X.p)
  obtain ⟨r, hr, read⟩ := adjointSquare_nonnegative_scalar unit τ v
  refine ⟨r, hr, Karoubi.hom_ext _ _ ?_⟩
  change v ≫ ((D.p ⊗ₘ X.p) ≫ d.adjoint cup) = (r : ℂ) • 𝟙 (𝟙_ C)
  rw [show (D.p ⊗ₘ X.p) ≫ d.adjoint cup = d.adjoint v by
    dsimp only [v]
    rw [d.adjoint_comp, ComplexDagger.DaggerKaroubi.adjoint_tensor, selfX, selfD]]
  exact read

end Corners

end SymPlGH.CompactOpening
