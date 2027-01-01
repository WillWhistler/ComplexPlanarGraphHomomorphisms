module

public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsLiftsCrossSingle

/-!
# Section 15.11, Lemma 15.49 ((10e)): the Yang–Baxter relation of the passages of lifts

For lifts `X^♮`, `Y^♮` of objects of grade zero and a realisation `ρ_Y`, `ν_Y` of the second, the anchor rule
(15.anchor) for the lift of `X` and the passage of the lift of `Y` through a string `T`, read through the
realisation, `f = ν⁻¹ ε (1 ⊗ ρ) R_{Y,T} (ρ^* ⊗ 1) ε^*` from `𝒩 ⊗ T_Y T` to `𝒩 ⊗ T T_Y`, expanded by (L1) and
compressed by `ρ_Y`, gives (15.liftyb):
`(R_{Y,T} ⊗ 1)(1 ⊗ R_{X,T})(c_{X,Y} ⊗ 1) = (1 ⊗ c_{X,Y})(R_{X,T} ⊗ 1)(1 ⊗ R_{Y,T})` on `X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 (𝒩 ⊗ T)`.

* `realisedPassage`: the map `f`.
* `realisedPassage_mul`: `f ε (ρ ⊗ 1) = ε (1 ⊗ ρ) R_{Y,T}`.
* `liftCross_yb_of_anchor`: the relation, from (L1), (L4) and the anchor rule for `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

theorem kron_kron_one_mul_one_kron (c : Matrix (B × A) (A × B) ℂ) (X : Matrix S S ℂ) (Yl : Matrix B B ℂ)
    (Yl' : Matrix A A ℂ) (h : c * (Yl' ⊗ₖ (1 : Matrix B B ℂ)) = (Yl ⊗ₖ (1 : Matrix A A ℂ)) * c) :
    ((X ⊗ₖ Yl) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm (Equiv.prodAssoc S B A).symm *
        ((1 : Matrix S S ℂ) ⊗ₖ c) =
      ((1 : Matrix S S ℂ) ⊗ₖ c) *
        ((X ⊗ₖ Yl') ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc S A B).symm := by
  rw [kronecker_assoc', kronecker_assoc', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, h]

end Generic

section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin N → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passage of a lift through `T`, read through a realisation of another lift**:
`f = ν⁻¹ ε_{T,T_Y} (1 ⊗ ρ) R_{Y,T} (ρ^* ⊗ 1) ε_{T_Y,T}^*`, from `𝒩 ⊗ T_Y T` to `𝒩 ⊗ T T_Y`. -/
def realisedPassage (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {Ty : List Bool}
    (ρ : Matrix (G × strType q Ty) Y.Λ.L ℂ) (ν : ℝ) (T : List Bool) :
    Matrix (G × strType q (T ++ Ty)) (G × strType q (Ty ++ T)) ℂ :=
  ((ν : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort T Ty *
    (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
      (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
    (strConcat (shoreKindCharts M) sort Ty T)ᴴ)

end General

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The range of the passage of a lift is the product over `𝒩` of its target: `B R = R`. -/
theorem balance_mul_liftR (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l * Y.R T = Y.R T := by
  rw [← (Y.isPass T).2.1, Matrix.mul_assoc, (Y.isPass T).1, liftR_mul_balance]

/-- **The realised passage on the realisation**: `f ε (ρ ⊗ 1) = ε (1 ⊗ ρ) R_{Y,T}`. -/
theorem realisedPassage_mul (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y n ρ ν) (T : List Bool) :
    realisedPassage Y ρ ν T * (strConcat (shoreKindCharts M) sort (realPow n) T *
        (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) =
      strConcat (shoreKindCharts M) sort T (realPow n) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  have hc : ∀ g, ρᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) (Pi.single g 1) * ρ =
      (ν : ℂ) • Y.Λ.bim.r (Pi.single g 1) := by
    intro g
    rw [(realisation_comm hρ _).2.2.2, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one]
  have hB := balanceWith_compress_left (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
    Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) ρ (ν : ℂ) hc
  unfold realisedPassage
  rw [Matrix.smul_mul]
  calc ((ν : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort T (realPow n) *
        (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
          (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ *
        (strConcat (shoreKindCharts M) sort (realPow n) T * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))))
      = ((ν : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort T (realPow n) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
          ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            ((strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ * strConcat (shoreKindCharts M) sort (realPow n) T) *
            (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [strConcat_adjoint_mul_succ, hB, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν', one_smul,
          Matrix.mul_assoc _ (Y.R T), liftR_mul_balance]

/-- **The passage of a lift through `T` beside a second lift lands in the product over `𝒩`**:
`(1 ⊗ B_{X,Y}) (R_{X,T} ⊗ 1)(1 ⊗ R_{Y,T}) = (R_{X,T} ⊗ 1)(1 ⊗ R_{Y,T})`. -/
theorem balance_mul_pass_pair (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (T : List Bool) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l).submatrix
        (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L) (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L) *
        ((Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T)) =
      (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) := by
  obtain ⟨-, -, -, hRr, -⟩ := Y₁.isPass T
  have hc : (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y₂.Λ.bim.l) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l).submatrix
        (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L) (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L) *
        (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm := by
    unfold balanceWith
    rw [sum_smul_kronecker_right, sum_smul_kronecker_right, submatrix_sum_smul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kron_one_submatrix_mul_kron _ _ _ _ (hRr _)]
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, balance_mul_liftR]

set_option maxHeartbeats 1600000 in
/-- **The anchor side of the passage of `T` beside the realised lift**:
`R_{X, T T_Y} (1 ⊗ ε (1 ⊗ ρ)) (1 ⊗ R_{Y,T}) = (ε (1 ⊗ ρ) ⊗ 1)(1 ⊗ c_{X,Y})(R_{X,T} ⊗ 1)(1 ⊗ R_{Y,T})`. -/
theorem anchor_side_left (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y₁)
    (hL4 : rule_L4 Y₁) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y₂ n ρ ν) (T : List Bool) :
    Y₁.R (T ++ realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort T (realPow n) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ))) *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) =
      ((strConcat (shoreKindCharts M) sort T (realPow n) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftCross Y₁ Y₂ n ρ ν) *
        (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm
          (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) := by
  obtain ⟨-, -, -, h4⟩ := liftCross_laws Y₁ Y₂ hL4 n ρ ν hρ
  rw [show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) =
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T (realPow n)) *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, liftR_concat Y₁ hL1 T (realPow n)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Y₁.R T ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)).submatrix _ _), kron_sub_mul_one_kron,
    Matrix.one_kronecker_one, Matrix.mul_one,
    show Y₁.R T ⊗ₖ ρ = ((1 : Matrix ((G × strType q T) × Y₁.Λ.L) ((G × strType q T) × Y₁.Λ.L) ℂ) * Y₁.R T) ⊗ₖ ρ by rw [Matrix.one_mul], kron_mul_sub_eq,
    ← Matrix.one_kronecker_one (m := (G × strType q T)) (n := Y₁.Λ.L)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y₁.R (realPow n)).submatrix _ _), one_kron_sub_mul_kron,
    ← balance_mul_pass_pair Y₁ Y₂ T, ← Matrix.mul_assoc (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ _).submatrix _ _),
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h4,
    show (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y₂ n ρ ν) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ))) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftCross Y₁ Y₂ n ρ ν) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← mul_submatrix_id_right]
  simp only [← Matrix.mul_assoc]
  rw [kron_one_sub_mul_kron_kron]
  rw [show (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm
      (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm =
      ((Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm).submatrix
        (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm id from rfl, mul_submatrix_equiv_left, Equiv.symm_symm]
  simp only [mul_submatrix_id_right]

set_option maxHeartbeats 1600000 in
/-- **The other side of the anchor rule**: read through `ε (ρ ⊗ 1)` on `X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 (𝒩 ⊗ T)`, the passage
of the lift of `X` through `T_Y T`, followed by `f`, is `(ε (1 ⊗ ρ) R_{Y,T} ⊗ 1)(1 ⊗ R_{X,T})(c_{X,Y} ⊗ 1)`. -/
theorem anchor_side_right (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y₁)
    (hL4 : rule_L4 Y₁) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y₂ n ρ ν) (T : List Bool) :
    (realisedPassage Y₂ ρ ν T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n ++ T) *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort (realPow n) T * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort))) =
      ((strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y₂.R T) ⊗ₖ
          (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T)) *
        (liftCross Y₁ Y₂ n ρ ν ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort))) := by
  obtain ⟨hcc, -, -, h4⟩ := liftCross_laws Y₁ Y₂ hL4 n ρ ν hρ
  have hcb : liftCross Y₁ Y₂ n ρ ν * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l = liftCross Y₁ Y₂ n ρ ν :=
    mul_balance_of_gram _ _ hcc (balanceWith_idem Y₁.Λ.bim.isRightActionOf Y₂.Λ.bim.isLeftActionOf)
  have hL3 : (liftCross Y₁ Y₂ n ρ ν ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
      (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
        (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm =
      (liftCross Y₁ Y₂ n ρ ν ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hcb]
  -- the right-hand side
  rw [show ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T)) =
      (((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix id (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T))).submatrix
        (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L) id from rfl, mul_submatrix_equiv_left]
  conv_rhs => rw [← Matrix.mul_assoc _ ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix _ _),
    Matrix.mul_assoc _ _ ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix _ _), hL3]
  -- the left-hand side
  rw [show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort (realPow n) T * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) =
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort (realPow n) T) *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  rw [Matrix.mul_assoc _ (Y₁.R (realPow n ++ T)), ← Matrix.mul_assoc (Y₁.R (realPow n ++ T)),
    liftR_concat Y₁ hL1 (realPow n) T]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Y₁.R (realPow n) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix _ _), kron_sub_mul_one_kron]
  have hD : ∀ (W : Matrix (Y₁.Λ.L × (Y₂.Λ.L × (G × strType q T))) (Y₁.Λ.L × (Y₂.Λ.L × (G × strType q T))) ℂ),
      ((Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ)) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm * W) =
      ((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        ((liftCross Y₁ Y₂ n ρ ν ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm * W) := by
    intro W
    rw [← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h4,
      kron_mul_sub_eq, Matrix.mul_assoc]
  have hM : ∀ {Z : Type} [Fintype Z] (W : Matrix ((Y₂.Λ.L × Y₁.Λ.L) × (G × strType q T)) Z ℂ),
      ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ Y₁.R T).submatrix id (Equiv.prodAssoc (G × strType q (realPow n)) Y₁.Λ.L (G × strType q T)) *
        (((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * W) =
      (ρ ⊗ₖ ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ))) *
        (((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix id (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T)) * W) := by
    intro Z _ W
    rw [← Matrix.mul_assoc, one_kron_sub_mul_kron, Matrix.one_kronecker_one, Matrix.mul_one,
      show ρ ⊗ₖ Y₁.R T = ρ ⊗ₖ ((1 : Matrix ((G × strType q T) × Y₁.Λ.L) ((G × strType q T) × Y₁.Λ.L) ℂ) * Y₁.R T) by rw [Matrix.one_mul],
      kron_mul_one_kron_sub, Matrix.one_kronecker_one, Matrix.mul_assoc]
  have hE : ∀ {Z : Type} [Fintype Z] (W : Matrix (Y₂.Λ.L × ((G × strType q T) × Y₁.Λ.L)) Z ℂ),
      (strConcat (shoreKindCharts M) sort (realPow n) T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc (G × strType q (realPow n)) (G × strType q T) Y₁.Λ.L).symm *
        ((ρ ⊗ₖ ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ))) * W) =
      ((strConcat (shoreKindCharts M) sort (realPow n) T * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) ⊗ₖ
          (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L).symm * W := by
    intro Z _ W
    rw [← Matrix.mul_assoc, kron_one_sub_mul_kron_kron]
  have hF : ∀ {Z : Type} [Fintype Z] (W : Matrix (Y₂.Λ.L × ((G × strType q T) × Y₁.Λ.L)) Z ℂ),
      (realisedPassage Y₂ ρ ν T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
        (((strConcat (shoreKindCharts M) sort (realPow n) T * (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) ⊗ₖ
          (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L).symm * W) =
      ((strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y₂.R T) ⊗ₖ
          (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L).symm * W := by
    intro Z _ W
    rw [← Matrix.mul_assoc, kron_one_mul_submatrix, realisedPassage_mul Y₂ hρ T]
  rw [hD, hM, hE, hF, Matrix.mul_assoc (strConcat (shoreKindCharts M) sort T (realPow n))]


set_option maxHeartbeats 1600000 in
/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation (15.liftyb), from the rules of the first lift**: if the
passages of the lift of `X` are made letter by letter (L1), have the projection rule (L4), and respect the passage
of the lift of `Y` through every string `T`, read through the realisation (the anchor rule (15.anchor) for
`realisedPassage`), then `(R_{Y,T} ⊗ 1)(1 ⊗ R_{X,T})(c_{X,Y} ⊗ 1) = (1 ⊗ c_{X,Y})(R_{X,T} ⊗ 1)(1 ⊗ R_{Y,T})`
on `X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 (𝒩 ⊗ T)`. -/
theorem liftCross_yb_of_anchor (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y₁)
    (hL4 : rule_L4 Y₁) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y₂ n ρ ν) (T : List Bool)
    (hanc : anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ ρ ν T)) :
    (Y₂.R T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm id *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T)) *
        (liftCross Y₁ Y₂ n ρ ν ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort))) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftCross Y₁ Y₂ n ρ ν) *
        (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort))) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  set c := liftCross Y₁ Y₂ n ρ ν with hcdef
  obtain ⟨-, -, hact, -⟩ := liftCross_laws Y₁ Y₂ hL4 n ρ ν hρ
  set Φ := ((strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) ⊗ₖ
    (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix id (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm with hΦ
  set dom := (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix
      (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm *
    ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort)) with hdom
  set Lt := (Y₂.R T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm id *
    ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc Y₂.Λ.L (G × strType q T) Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (G × strType q T)) *
    (c ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (G × strType q T)).symm with hLt
  set Rt := ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ c) *
    (Y₁.R T ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L (G × strType q T) Y₂.Λ.L).symm *
    ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) with hRt
  -- the two sides, read through `Φ`
  have hΦL : Φ * (Y₂.R T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm id =
      (strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y₂.R T) ⊗ₖ
        (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) := by
    rw [hΦ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.submatrix_id_id]
  have key : Φ * Rt * dom = Φ * Lt * dom := by
    have hl := anchor_side_left Y₁ hL1 hL4 Y₂ hρ T
    have hr := anchor_side_right Y₁ hL1 hL4 Y₂ hρ T
    have hm := realisedPassage_mul Y₂ hρ T
    calc Φ * Rt * dom
        = Y₁.R (T ++ realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort T (realPow n) *
            ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ))) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R T) * dom := by
          rw [hl, hRt, hΦ, ← hcdef]; simp only [Matrix.mul_assoc]
      _ = Y₁.R (T ++ realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ realisedPassage Y₂ ρ ν T) *
            ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort (realPow n) T *
              (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))) * dom := by
          congr 1
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, hm]
      _ = (realisedPassage Y₂ ρ ν T ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n ++ T) *
            ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort (realPow n) T *
              (ρ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))) * dom := by
          rw [hanc]
      _ = _ := by
          rw [hr, ← hΦL, hLt, ← hcdef, hdom]; simp only [Matrix.mul_assoc]
  -- the cancellation
  have hgram : Φᴴ * Φ = (ν : ℂ) • ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
      Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm
        (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm) := by
    have hc : ∀ g, ρᴴ * adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort (Pi.single g 1) * ρ =
        (ν : ℂ) • Y₂.Λ.bim.l (Pi.single g 1) := by
      intro g
      rw [(realisation_comm hρ _).2.1, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one]
    have hB := balanceWith_compress_right (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
      (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) Y₂.Λ.bim.l ρ (ν : ℂ) hc
    rw [hΦ, Matrix.conjTranspose_submatrix, submatrix_id_mul_left, mul_submatrix_id_right, Matrix.submatrix_submatrix,
      conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, conjTranspose_mul,
      conjTranspose_kronecker, conjTranspose_one,
      show ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * (strConcat (shoreKindCharts M) sort T (realPow n))ᴴ *
          (strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ)) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) * ((strConcat (shoreKindCharts M) sort T (realPow n))ᴴ *
          strConcat (shoreKindCharts M) sort T (realPow n)) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) by
        simp only [Matrix.mul_assoc],
      strConcat_adjoint_mul_succ, hB, Matrix.smul_kronecker, Matrix.submatrix_smul]
    rfl
  have hPL : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y₂.Λ.bim.l ⊗ₖ
      (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm * Lt = Lt := by
    rw [hLt]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, balance_mul_liftR]
  have hPR : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y₂.Λ.bim.l ⊗ₖ
      (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm * Rt = Rt := by
    have hcomm : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y₂.Λ.bim.l ⊗ₖ
        (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm (Equiv.prodAssoc (G × strType q T) Y₂.Λ.L Y₁.Λ.L).symm *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ c) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ c) *
          (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y₁.Λ.bim.l ⊗ₖ
            (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc (G × strType q T) Y₁.Λ.L Y₂.Λ.L).symm := by
      unfold balanceWith
      rw [sum_smul_kronecker_left, sum_smul_kronecker_left, submatrix_sum_smul, submatrix_sum_smul, Matrix.sum_mul,
        Matrix.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, kron_kron_one_mul_one_kron c _ _ _ (hact _).1]
    rw [hRt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ c),
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, balance_mul_liftR]
  have e := congrArg (fun Z => Φᴴ * Z) key
  simp only [← Matrix.mul_assoc] at e
  rw [hgram, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul] at e
  have e' := smul_right_injective _ hν' e
  simp only [Matrix.mul_assoc] at e'
  rw [← Matrix.mul_assoc _ Rt, hPR, ← Matrix.mul_assoc _ Lt, hPL] at e'
  exact e'.symm

end Shores

section Statements

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation, from the rules of the first lift**: (L1), (L4), and the
anchor rule for the passage of the second lift through every string, read through its realisation. -/
theorem liftCross_yb_of_rules {X : GradeZeroRange M d sort pc FP} {X' : GradeZeroRange M d sort pc' FP'}
    (Y₁ : Lifted X) (Y₂ : Lifted X') (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (hpc : IsPlace M sort pc) (hL1 : rule_L1 Y₁) (hL4 : rule_L4 Y₁)
    (hanc : ∀ T : List Bool, anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ ρ ν T)) :
    liftCross_yb_statement Y₁ Y₂ n ρ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  intro hreal T
  exact liftCross_yb_of_anchor Y₁ hL1 hL4 Y₂ hreal.1 T (hanc T)

end Statements

end SymPlGH.Paper.Section15Steps
