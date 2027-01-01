module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueLetters
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueActions
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the gluing map and the fine tests

The two sides exchanged (Lemma 15.39): the fine tests of the source of the gluing map of mirror strings, made of the
actions `legColAction` of the fine classes of columns on the last and the first letters, commute with the cuts by the
place `p = γ_𝔩(e_{rsup})` and with the entries of the passages, so the gluing map commutes with the tests.

* `returning_test_commColumn`, `legColAction_blockCommColumn`, `firstRowInd_blockCommColumn`,
  `firstRowInd_hermColumn`, `gluing_testsColumn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

section Diag

variable {q : ℕ} (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The contraction reads a diagonal test at the coordinates it picks**: `θ diag(g) = diag(g ∘ d) θ`. -/
theorem thetaContract_diagColumn (g : (strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁) → ℂ) :
    thetaContract (q := q) S₀ b b' S₁ * Matrix.diagonal g =
      Matrix.diagonal (fun y => g (glueEmbColumn S₀ b b' S₁ y)) * thetaContract (q := q) S₀ b b' S₁ := by
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, thetaContract_eq_embColumn]
  split_ifs with h
  · rw [h]; ring
  · ring

end Diag

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The cut of a string returning to the placeC commutes with a test commuting with the passages.** -/
theorem returning_test_commColumn (T : List Bool) (A : Matrix (strType q T) (strType q T) ℂ) (hAh : Aᴴ = A)
    (hA : BlockCommAll ((mirrorKindCharts M).strCarrier T) false A) :
    returning (mirrorKindCharts M) (listL k) pR T * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ A) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ A) * returning (mirrorKindCharts M) (listL k) pR T := by
  have hR := adjRight_comm_testColumn M k ((mirrorKindCharts M).strCarrier T) A hAh hA pR
  have hL : adjLeft (Y := strType q T) (OF) (listL k) pR * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ A) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ A) * adjLeft (Y := strType q T) (OF) (listL k) pR := by
    rw [adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

theorem legColAction_blockCommColumn (b : Bool) (φ : pair.leftSupport) :
    BlockCommAll ((mirrorKindCharts M).legCarrier b) false (legColAction (charts := charts) φ) := by
  intro a c
  cases b
  · exact legColAction_comm_Rv M a c φ
  · exact legColAction_comm_R1 M a c φ

theorem firstRowInd_blockCommColumn (b : Bool) (T : List Bool) (φ : pair.leftSupport) :
    BlockCommAll ((mirrorKindCharts M).strCarrier (b :: T)) false (firstRowIndColumn (charts := charts) b T φ) := by
  rw [firstRowInd_eqColumn]
  exact (legColAction_blockCommColumn M b φ).tensor (BlockCommAll.one _ false)

theorem firstRowInd_hermColumn (b : Bool) (T : List Bool) (φ : pair.leftSupport) :
    (firstRowIndColumn (charts := charts) b T φ)ᴴ = firstRowIndColumn (charts := charts) b T φ :=
  diag_ind_hermColumn _

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "TT" => strType q ((S₀ ++ [b]) ++ (b' :: S₁))

/-- **`Θ` carries the product of two diagonal tests on `S` and `S'` to the product test on `S S'`.** -/
theorem gluing_testsColumn (fX : XX → ℂ) (fY : YY → ℂ)
    (hXh : (Matrix.diagonal fX)ᴴ = Matrix.diagonal fX) (hYh : (Matrix.diagonal fY)ᴴ = Matrix.diagonal fY)
    (hXc : BlockCommAll ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) false (Matrix.diagonal fX))
    (hYc : BlockCommAll ((mirrorKindCharts M).strCarrier (b' :: S₁)) false (Matrix.diagonal fY))
    (hTh : (Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)ᴴ =
      Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)
    (hTc : BlockCommAll ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) false
      (Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)) :
    gluingC M k r S₀ b b' S₁ *
        ((((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ Matrix.diagonal fX) ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (1 : Matrix JJ JJ ℂ))) ⊗ₖ
          ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ Matrix.diagonal fY)) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
        fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2) * gluingC M k r S₀ b b' S₁ := by
  set TX := Matrix.diagonal fX with hTX
  set TY := Matrix.diagonal fY with hTY
  set Tt := Matrix.diagonal fun y : TT => fX (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 *
    fY (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2 with hTt
  set Bsrc := (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ TX) ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (1 : Matrix JJ JJ ℂ))) ⊗ₖ
    ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ TY) with hBsrc
  set Bmid := (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ ((TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ TY) with hBmid
  -- the cuts of the source
  have hP : glueSourceCutColumn M k r S₀ b b' S₁ * Bsrc = Bsrc * glueSourceCutColumn M k r S₀ b b' S₁ := by
    rw [glueSourceCutColumn, hBsrc, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      returning_test_commColumn M k r _ TX hXh hXc, returning_test_commColumn M k r _ TY hYh hYc, Matrix.one_kronecker_one,
      Matrix.mul_one, Matrix.one_mul]
  -- the concatenations
  have hXJh : (TX ⊗ₖ (1 : Matrix JJ JJ ℂ))ᴴ = TX ⊗ₖ (1 : Matrix JJ JJ ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, hXh]
  have hXJc : BlockCommAll (glueCarrierXJColumn M S₀ b) false (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) :=
    hXc.tensor (BlockCommAll.one _ false)
  have h1 := listConcat_slideColumn M k ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) TX (1 : Matrix JJ JJ ℂ) hXh hXc
  have h2 := listConcat_slideColumn M k (glueCarrierXJColumn M S₀ b) (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) TY hXJh hXJc
  have hC : Bmid * glueConcatColumn M k S₀ b b' S₁ = glueConcatColumn M k S₀ b b' S₁ * Bsrc := by
    rw [glueConcatColumn, hBmid, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mul_kronecker_mul, h1, Matrix.mul_one,
      Matrix.mul_assoc, hBsrc, ← mul_kronecker_mul, Matrix.one_mul]
  -- the contraction
  have hD : glueDColumn M k S₀ b b' S₁ * Bmid = ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ Tt) * glueDColumn M k S₀ b b' S₁ := by
    have e : (TX ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ TY =
        Matrix.diagonal fun x : (XX × JJ) × YY => fX x.1.1 * 1 * fY x.2 := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
    rw [glueDColumn, hBmid, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, e, thetaContract_diagColumn, hTt]
    simp only [glueEmbColumn, mul_one]
  have hR := returning_test_commColumn M k r ((S₀ ++ [b]) ++ (b' :: S₁)) Tt hTh hTc
  rw [gluing_eq_piecesColumn]
  calc returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueDColumn M k S₀ b b' S₁ *
        (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) * Bsrc
      = returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * (glueDColumn M k S₀ b b' S₁ *
          ((glueConcatColumn M k S₀ b b' S₁ * Bsrc) * glueSourceCutColumn M k r S₀ b b' S₁)) := by
        simp only [Matrix.mul_assoc]; rw [hP]
    _ = returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *
          ((glueDColumn M k S₀ b b' S₁ * Bmid) * (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁)) := by
        rw [← hC]; simp only [Matrix.mul_assoc]
    _ = (returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *
          ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ Tt)) * glueDColumn M k S₀ b b' S₁ *
          (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) := by
        rw [hD]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]; simp only [Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
