module

public import SymPlGH.Paper.Section15PiecesT3_1572InsProduct
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15PiecesChartLeft

/-!
# Lemma 15.76. Left linearity of the chart at a central cut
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lk " n:max z:max => leftMulR (frobRegAlg R) z ⊗ₖ
  (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CH" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

/-- A central cut preserves the left linearity of the uncut chart. -/
theorem chart_append_left (A : List (Cs.X pieceSort)) {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e)
    (z : Fin k → ℂ) (v : LL k (zw A.length) → ℂ) :
    CH e A (Lf (zw A.length) z *ᵥ v) = (Lk A.length z) * CH e A v := by
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R
    (stringCarrier M xfer roots conj keep positive d lxfer hpc A.length))
  have hU := frobRefPass_unit R (stringCarrier M xfer roots conj keep positive d lxfer hpc A.length)
  have hUC : UC A.length (Lf (zw A.length) z *ᵥ v) = (Lk A.length z) * UC A.length v :=
    liftChart_left (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ z v
  have hc : (Lk A.length z) * (Lk A.length e) = (Lk A.length e) * (Lk A.length z) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) he]
  rw [chart_eq_cut_uncut_pieces, chart_eq_cut_uncut_pieces, hUC,
    ← Matrix.mul_assoc, ← hc]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
