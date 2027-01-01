module

public import SymPlGH.Paper.Section15PiecesChartDomainLaws
public import SymPlGH.Evaluation.Odd.Positions.Ranks

/-!
# The domain of the chart is the range of an orthogonal projection, given the balance (Lemma 15.72, Step 8)

The domain `𝖠` of the chart is the range of `W^* Q W`, `Q` the two numbered summands cut by `e` on
`(𝒩 ⊗ 𝔄̲) ⊗ 𝔄̲` (an orthogonal projection, `zeroAlgPairCut_idem_herm`) and `W = 1 ⊗ U` the identification of the
bundle of `𝔄 ⊗ 𝔄` with `𝔄̲ ⊗_𝒪 𝔄̲` (`W^* W = 1`, `W W^* = 1 ⊗ balance`). When `Q` commutes with the balance, `W^* Q W`
is an orthogonal projection and the dimension of `𝖠` is its trace, `tr (Q (1 ⊗ balance))`.

* `compress_proj_of_comm`: the compression of an orthogonal projection by an isometry whose range projection it
  commutes with.
* `chartDomainProj_proj`, `chartDomain_finrank_eq_trace`.

Paper: Lemma 15.72 (Step 8, the product of the two actions).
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

/-- **The compression of an orthogonal projection by an isometry** `W` is an orthogonal projection when the
projection commutes with the range projection `W W^*` of `W`; its trace is `tr (Q W W^*)`. -/
theorem compress_proj_of_comm {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (W : Matrix X Y ℂ) (hW : Wᴴ * W = 1) (Q : Matrix X X ℂ) (hQQ : Q * Q = Q) (hQh : Qᴴ = Q)
    (hc : Q * (W * Wᴴ) = (W * Wᴴ) * Q) :
    (Wᴴ * Q * W) * (Wᴴ * Q * W) = Wᴴ * Q * W ∧ (Wᴴ * Q * W)ᴴ = Wᴴ * Q * W ∧
      Matrix.trace (Wᴴ * Q * W) = Matrix.trace (Q * (W * Wᴴ)) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (Wᴴ * Q * W) * (Wᴴ * Q * W) = Wᴴ * (Q * (W * Wᴴ)) * Q * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * Wᴴ) * (Q * Q) * W := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * Q * W := by
        rw [hQQ, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose, hQh,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

section ChartDomainProj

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


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PB" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "QS" => (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
  (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)

theorem zeroAlgU_iso : (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ * zeroAlgU M xfer roots conj keep positive d hpc
    = 1 :=
  (zeroAlgU_spec M xfer roots conj keep positive d hpc).1

theorem one_kron_zeroAlgU_iso : (WU)ᴴ * WU = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    zeroAlgU_iso, Matrix.one_kronecker_one]

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
  (i j : Cs.X centreSortJ)

include hc he in
theorem zeroAlgPairCut_split_idem_herm : QS * QS = QS ∧ (QS)ᴴ = QS := by
  obtain ⟨h1, h2⟩ := zeroAlgPairCut_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j
  refine ⟨?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h1]
  · rw [Matrix.conjTranspose_submatrix, h2]

include hc he in
/-- **The domain projection of the chart is an orthogonal projection**, when the two numbered summands cut by `e`
commute with the balance over `𝒪` of the bundle of `𝔄 ⊗ 𝔄`. -/
theorem chartDomainProj_proj (hbal : QS * (WU * (WU)ᴴ) = (WU * (WU)ᴴ) * QS) :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *
        chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j ∧
    (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)ᴴ =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j := by
  obtain ⟨h1, h2⟩ := zeroAlgPairCut_split_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j
  obtain ⟨p1, p2, -⟩ := compress_proj_of_comm _ (one_kron_zeroAlgU_iso M xfer roots conj keep positive d hpc) _ h1 h2 hbal
  exact ⟨p1, p2⟩

include hc he in
/-- **The dimension of the domain of the chart is the trace of its projection**, `tr (Q (1 ⊗ balance))`. -/
theorem chartDomain_finrank_eq_trace (hbal : QS * (WU * (WU)ᴴ) = (WU * (WU)ᴴ) * QS) :
    (Module.finrank ℂ (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) : ℂ) =
      Matrix.trace (QS * (WU * (WU)ᴴ)) := by
  obtain ⟨h1, h2⟩ := zeroAlgPairCut_split_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j
  obtain ⟨p1, -, p3⟩ := compress_proj_of_comm _ (one_kron_zeroAlgU_iso M xfer roots conj keep positive d hpc) _ h1 h2 hbal
  rw [← p3]
  exact SymPlGH.Evaluation.Odd.Positions.finrank_range_eq_trace p1

end ChartDomainProj

end SymPlGH.Paper.Section15Steps
