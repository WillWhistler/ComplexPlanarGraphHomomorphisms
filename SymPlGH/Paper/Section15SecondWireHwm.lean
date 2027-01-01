module

public import SymPlGH.Paper.Section15SecondWireMul
public import SymPlGH.Paper.Section15SecondWireBundleWNatural
public import SymPlGH.Paper.Section15PassingNatAtConj

/-!
# Lemma 15.68 for `J′`: the place maps are compatible with the lift of the product

For a bundle with a product, the adjoint place map carries the lift of the product to the product:
`w_X^* m^♮ = m w_{X X}^*` (`bundleProduct_placeMap_adj`), from the naturality of the cut passage through the leg `Vᵛ`
(`bundleCutPass_mul_natural`) and the compatibility of the place maps with the lifts of maps (`lift_placeMap`).

Paper: Lemma 15.68; Lemma 15.43, (L2), (L3).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (Bp : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]

set_option quotPrecheck false in
set_option hygiene false in
local notation "QW" => returning (shoreKindCharts M) bundleSort pc [false]

/-- The cut passage of the object of a bundle through `Vᵛ` is unitary on the cut, and lives on it. -/
theorem bundleCutPass_false_facts (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) hpc) :
    (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false])ᴴ *
        bundleCutPass M xfer roots conj keep positive d hpc B₀ [false] = (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ QW ∧
      bundleCutPass M xfer roots conj keep positive d hpc B₀ [false] *
        (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false])ᴴ = QW ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ∧
      bundleCutPass M xfer roots conj keep positive d hpc B₀ [false] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ QW) =
        bundleCutPass M xfer roots conj keep positive d hpc B₀ [false] := by
  have hk := B₀.X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false])
  obtain ⟨h1, h2⟩ := cutComp_unitary_at B₀.X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false]) hk
  refine ⟨h1, h2, ?_⟩
  simp only [bundleCutPass, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    (returning_place_facts hpc [false]).1]

include lxfer in
/-- **The adjoint place map carries the lift of the product to the product** (Lemma 15.68 for `J′`):
`w_X^* m^♮ = m w_{X X}^*`. -/
theorem bundleProduct_placeMap_adj :
    HMul.hMul (α := Matrix Bp.B.X.Xo Bp.B.base.Λ.L ℂ) (β := Matrix Bp.B.base.Λ.L (Bp.B.juxt Bp.B).base.Λ.L ℂ)
      (γ := Matrix Bp.B.X.Xo (Bp.B.juxt Bp.B).base.Λ.L ℂ)
      (placeCutV Bp.B.base (bundlePlaceW M xfer roots conj keep positive d hpc Bp.B))ᴴ Bp.ml =
    HMul.hMul (α := Matrix Bp.B.X.Xo (Bp.B.X.Xo × Bp.B.X.Xo) ℂ)
      (β := Matrix (Bp.B.X.Xo × Bp.B.X.Xo) (Bp.B.juxt Bp.B).base.Λ.L ℂ)
      (γ := Matrix Bp.B.X.Xo (Bp.B.juxt Bp.B).base.Λ.L ℂ) Bp.m
      (placeCutV (Bp.B.juxt Bp.B).base (bundlePlaceW M xfer roots conj keep positive d hpc (Bp.B.juxt Bp.B)))ᴴ := by
  have hQ := returning_false_ne_zero M xfer roots conj keep positive hpc
  obtain ⟨-, hrB⟩ := bundlePlaceW_placeCut_lr M xfer roots conj keep positive d hpc lxfer Bp.B
  obtain ⟨-, hrBB⟩ := bundlePlaceW_placeCut_lr M xfer roots conj keep positive d hpc lxfer (Bp.B.juxt Bp.B)
  obtain ⟨hB1, hB2, hB3⟩ := bundleCutPass_false_facts M xfer roots conj keep positive d hpc Bp.B
  obtain ⟨hBB1, hBB2, hBB3⟩ := bundleCutPass_false_facts M xfer roots conj keep positive d hpc (Bp.B.juxt Bp.B)
  have hN := bundleCutPass_mul_natural M xfer roots conj keep positive d hpc Bp
  have hNa := congrArg Matrix.conjTranspose hN
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hNa
  set cB := bundleCutPass M xfer roots conj keep positive d hpc Bp.B [false] with hcB
  set cBB := bundleCutPass M xfer roots conj keep positive d hpc (Bp.B.juxt Bp.B) [false] with hcBB
  have hnat : cBB * ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Bp.m)ᴴ) * cB := by
    have e1 : ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Bp.B.X.Xo Bp.B.X.Xo ℂ) ⊗ₖ QW) =
        ((1 : Matrix (Bp.B.X.Xo × Bp.B.X.Xo) (Bp.B.X.Xo × Bp.B.X.Xo) ℂ) ⊗ₖ QW) * ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
    have e2 : (QW ⊗ₖ (1 : Matrix Bp.B.X.Xo Bp.B.X.Xo ℂ)) * cB = cB := by
      rw [← hB2, Matrix.mul_assoc, hB1, hB3]
    calc cBB * ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ))
        = cBB * ((1 : Matrix (Bp.B.X.Xo × Bp.B.X.Xo) (Bp.B.X.Xo × Bp.B.X.Xo) ℂ) ⊗ₖ QW) *
            ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by rw [hBB3]
      _ = cBB * ((Bp.m)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (cBᴴ * cB) := by
          rw [hB1, Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc]
      _ = cBB * cBBᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Bp.m)ᴴ) * cB := by
          rw [Matrix.mul_assoc cBB, ← Matrix.mul_assoc _ cBᴴ, hNa]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Bp.m)ᴴ) * cB := by
          rw [hBB2, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            show QW ⊗ₖ (Bp.m)ᴴ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Bp.m)ᴴ) * (QW ⊗ₖ (1 : Matrix Bp.B.X.Xo Bp.B.X.Xo ℂ)) by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
            Matrix.mul_assoc, e2]
  have h := lift_placeMap hpc hQ (isLiftOf_adjoint hpc Bp.hml)
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc (Bp.B.juxt Bp.B))
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc Bp.B) hnat hrBB hrB
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h'
  exact h'

end SymPlGH.Paper.Section15Steps
