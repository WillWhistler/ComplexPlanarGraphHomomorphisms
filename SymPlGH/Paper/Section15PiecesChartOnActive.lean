module

public import SymPlGH.Paper.Section15PiecesChartOnScalar
public import SymPlGH.Paper.Section15PiecesChartDomainSum

/-!
# Active summands of a nonzero cut
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable (x : Cs.X pieceSort)
set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "P₀" => doubledPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => liftChart (frobRegAlg R) P₀ (chartSlices M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chₑ" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  {O : OuterOpening (shoreFamily M)}
  (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)

variable (i j : Cs.X centreSortJ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "ch" => pieceChartOn M xfer roots conj keep positive d lxfer hpc R e G₀ D₀

include hc hC in
/-- Some pair of numbered summands acts nontrivially as soon as the cut is nonzero.
This does not require the choice of a unit in any particular pair. -/
theorem pieceChartDomain_active
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ ≠ 0) :
    ∃ i j : Cs.X centreSortJ, ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      Chₑ e G₀ a ≠ 0 := by
  have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
  obtain ⟨u, -, hu⟩ := pieceChartN_unit_exists M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
  let v := chartPure (frobRegAlg R).unit u
  let P := chartDomainProj M xfer roots conj keep positive d lxfer hpc R e
  have hp : ∑ i, ∑ j, P i j = L₀ e :=
    chartDomainProj_sum_pairs M xfer roots conj keep positive d lxfer hpc R e
  have hs : Ch ((∑ i, ∑ j, P i j) *ᵥ v) = leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ := by
    rw [hp, ← pieceChartN_eq_whole_left M xfer roots conj keep positive d lxfer hpc R x hc he]
    exact hu
  by_contra! hz
  apply hne
  rw [← hs]
  simp only [Matrix.sum_mulVec, map_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hm : (P i j *ᵥ v) ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j := ⟨v, rfl⟩
  exact (pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he i j
    ⟨_, hm⟩).symm.trans (hz i j _ hm)
end SymPlGH.Paper.Section15Steps

