module

public import SymPlGH.Paper.Section15PiecesChartOnCount
public import SymPlGH.Paper.Section15Lemma1572ClauseTwoPrinted

/-!
# The chart range on a nonzero cut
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

local notation "CA" => cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e G₀
local notation "CP" => R.carrierPass V₀

include hc hC in
/-- The first three chart conclusions of 15.72(ii) and the matching right
cut on any active pair with scalar Gram form and the stated dimension. -/
theorem pieceChartN_bijOn_of_active {sp' sp : Fin k → ℂ} {r₀ : ℂ}
    (hsp : G₀ * numRight M xfer roots conj keep positive d lxfer hpc R sp = G₀)
    (hL : Codes.ptrR G₀ = r₀ • leftMulR (frobRegAlg R) sp')
    (hRw : Codes.ptrL (CP * G₀ * (CP)ᴴ) = r₀ • leftMulR (frobRegAlg R) sp)
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hd : (Module.finrank ℂ D₀ : ℂ) = r₀ ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e))
    (hs : ∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a))
    (ha : ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) :
    (∀ a ∈ D₀, Chₑ e G₀ a ∈ CA) ∧
    Set.InjOn (Chₑ e G₀) D₀ ∧
    (∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T) ∧
    ∃ r, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R r ∧
      rightCut M xfer roots conj keep positive d lxfer hpc R r G₀ =
        leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ := by
  have hi := pieceChartOn_inj_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC i j hs ha
  have hr' := pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x
  have hv := pieceChartN_mem_cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R hc x hr'
  obtain ⟨hcut, hon⟩ := cutPiece_chart_onto M xfer roots conj keep positive d lxfer hpc R
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
    (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x) hr'
    hsp hL hRw hc hle ch hi hd (fun a => hv a)
  refine ⟨fun a _ => hv a, ?_, ?_, hcut⟩
  · intro a ha b hb hab
    exact congrArg Subtype.val (hi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  · intro T hT
    obtain ⟨a,ha⟩ := hon T hT
    exact ⟨a, a.property, ha⟩
end SymPlGH.Paper.Section15Steps

