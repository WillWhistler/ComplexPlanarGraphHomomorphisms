module

public import SymPlGH.Paper.Section15PiecesChartSummandAtPlace
public import SymPlGH.Paper.Section15PiecesChartCountsAtCells

/-!
# Two numbered summands at one place: the cut pair lies in the balanced part (Lemma 15.72, Step 8)

When, under `e`, the two numbered summands lie in the lift at one place `c = (l, r)` of the coarse numbering
(`Θ′_c` fixes both), the cut pair `Q = (𝔭_j L_e)^{after} ((L_e ⊗ 1) 𝔭_i ⊗ 1)` is fixed on the right by
`(Θ′_c ⊗ 1) (Θ′_c)^{after}`, the product over `𝒩` of the two lifts at `c`. The product over `𝒩` of two lifts at one
place lies wholly in the part where the labels are equal: `π_= ∘ (Θ′_c ⊗_𝒩 Θ′_c) = Θ′_c ⊗_𝒩 Θ′_c`. Hence the balance
`1 ⊗ U U^*` acts on the cut pair as `1`.

* `zeroAlgPairCut_eq_cut_after`: `Q = ((L_e ⊗ 1) 𝔭_i ⊗ 1) (𝔭_j L_e)^{after}`;
* `zeroAlgPairCut_mul_thetaPair`: `Q (Θ′_c ⊗ 1) (Θ′_c)^{after} = Q` for two summands at the place `c`;
* `zeroAlgPairCut_contained_of_place`: **the cut pair of two summands at one place lies in the balanced part**.

Paper: Lemma 15.72 (Step 8: the product over `𝒩` of two lifts at one place lies wholly in the part where the labels
are equal; the product over `𝒩` of the two numbered summands, cut by `e`, lies there); Lemma 15.67; (15.bundlesum).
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

open Matrix
open scoped Kronecker

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Th" => zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fc" => zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1600000 in
/-- **The cut pair is the first cut summand, then the second cut summand carried past it**:
`Q = ((L_e ⊗ 1) 𝔭_i ⊗ 1) (𝔭_j L_e)^{after}`. -/
theorem zeroAlgPairCut_eq_cut_after {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) :
    zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
      HMul.hMul (Fc e i ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) (Fc e j)) := by
  have hFiL : Fc e i * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e = Fc e i := by
    unfold zeroAlgFirstCut
    rw [Matrix.mul_assoc, ← zeroAlgLeft_summand_comm, ← Matrix.mul_assoc, ← zeroAlgLeft_mul, hc.2.1]
  have hk : (Fc e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      Fc e i ⊗ₖ (1 : Matrix HA HA ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hFiL]
  have hJ : zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j *
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e = Fc e j := by
    unfold zeroAlgFirstCut
    rw [zeroAlgLeft_summand_comm]
  have hQ : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
      HMul.hMul (Fc e i ⊗ₖ (1 : Matrix HA HA ℂ)) (zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j) := rfl
  rw [hQ]
  conv_lhs => rw [← hk]
  rw [Matrix.mul_assoc, zeroAlgLeft_comm_after M xfer roots conj keep positive d lxfer hpc R he j]
  unfold zeroAlgAfter
  rw [← afterBundle_zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R he, ← afterBundle_mul, hJ]

set_option maxHeartbeats 1600000 in
/-- **On the right, the product over `𝒩` of the two lifts at the place `c` fixes the cut pair of two summands at
`c`**: `Q (Θ′_c ⊗ 1) (Θ′_c)^{after} = Q`. -/
theorem zeroAlgPairCut_mul_thetaPair {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (O : OuterOpening (shoreFamily M)) (i j : Cs.X centreSortJ) (l r : Fin (O.n + 2))
    (hi : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r)
    (hj : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r) :
    HMul.hMul (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)
        (HMul.hMul (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) (Th O l r))) =
      zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hΘh : (Th O l r)ᴴ = Th O l r := (h1 l r).2.1
  have hright : ∀ m : Cs.X centreSortJ, CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e m l r →
      Fc e m * Th O l r = Fc e m := fun m hm => by
    have h := congrArg Matrix.conjTranspose hm
    rwa [Matrix.conjTranspose_mul, zeroAlgFirstCut_herm M xfer roots conj keep positive d lxfer hpc R hc m,
      hΘh] at h
  have hQΘ : HMul.hMul (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j)
      (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ)) = zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
    rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc he i j, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hright i hi]
  rw [← Matrix.mul_assoc, hQΘ, zeroAlgPairCut_eq_cut_after M xfer roots conj keep positive d lxfer hpc R hc he i j,
    Matrix.mul_assoc, ← afterBundle_mul, hright j hj]

set_option maxHeartbeats 1600000 in
/-- **The cut pair of two summands at one place lies in the balanced part** (the print, Step 8: the product over `𝒩`
of two lifts at one place lies wholly in the part where the labels are equal, so the product over `𝒩` of the two
numbered summands, cut by `e`, lies there). Given, at every place `c = (l, r)`, that the product over `𝒩` of the two
lifts at `c`, `(Θ′_c)^{after} (Θ′_c ⊗ 1)` read on `𝒩 ⊗ (𝔄̲ ⊗ 𝔄̲)`, lies in the range of the balance `1 ⊗ U U^*`
(`π_= ∘ (Θ′_c ⊗_𝒩 Θ′_c) = Θ′_c ⊗_𝒩 Θ′_c`), two summands at one place `c` have their cut pair fixed by the balance.
This is `hin` of `chartDomainProj_proj_of_contained`. -/
theorem zeroAlgPairCut_contained_of_place {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    {O : OuterOpening (shoreFamily M)}
    (hsame : ∀ l r : Fin (O.n + 2), O.sort l = false → O.sort r = true →
      WU * (WU)ᴴ *
          (HMul.hMul (afterBundle R (BA) (Th O l r)) (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix
            (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) =
        (HMul.hMul (afterBundle R (BA) (Th O l r)) (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix
          (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc))
    (i j : Cs.X centreSortJ) (l r : Fin (O.n + 2)) (hl : O.sort l = false) (hr : O.sort r = true)
    (hi : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r)
    (hj : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r) :
    ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j := by
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hΘh : (Th O l r)ᴴ = Th O l r := (h1 l r).2.1
  have hTh : (HMul.hMul (afterBundle R (BA) (Th O l r)) (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ)))ᴴ =
      HMul.hMul (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ)) (afterBundle R (BA) (Th O l r)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hΘh,
      afterBundle_conjTranspose, hΘh]
  have hπ : (WU * (WU)ᴴ)ᴴ = WU * (WU)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hs := congrArg Matrix.conjTranspose (hsame l r hl hr)
  rw [Matrix.conjTranspose_mul, hπ, Matrix.conjTranspose_submatrix, hTh] at hs
  have hQT := zeroAlgPairCut_mul_thetaPair M xfer roots conj keep positive d lxfer hpc R hc he O i j l r hi hj
  unfold ChartPairBalanced
  conv_lhs => rw [← hQT]
  rw [← Matrix.submatrix_mul_equiv _ _ _ (zeroAlgPairSplit M xfer roots conj keep positive d hpc) _,
    Matrix.mul_assoc, hs, Matrix.submatrix_mul_equiv, hQT]

end Bundle

end SymPlGH.Paper.Section15Steps
