module

public import SymPlGH.Paper.Section15PiecesChartCutInput
public import SymPlGH.Paper.Section15PiecesChartDomainLeft
public import SymPlGH.Paper.Section15PiecesChartGramTrace

/-!
# Restriction of the whole Gram to the printed chart domain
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
  (he : L₀ e = liftRight M xfer roots conj keep positive d lxfer hpc R Z₀ e)

variable (i j : Cs.X centreSortJ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "ch" => pieceChartOn M xfer roots conj keep positive d lxfer hpc R e G₀ D₀

include hc he in
/-- On the printed chart domain the end cut is automatic. -/
theorem pieceChartOn_eq_whole (a : D₀) : ch a = Ch a := by
  change Chₑ e G₀ a = Ch a
  rw [pieceChartN_eq_whole_left M xfer roots conj keep positive d lxfer hpc R x hc he]
  have h : L₀ e *ᵥ a.val = a.val :=
    chartDomain_left M xfer roots conj keep positive d lxfer hpc R hc i j a a.property
  rw [h]

include hc he in
/-- The Gram form on the printed chart domain is the restriction of the whole Gram. -/
theorem pieceChartOn_gram (a b : D₀) :
    ((ch a)ᴴ * ch b).trace = star a.val ⬝ᵥ Gr *ᵥ b.val := by
  rw [pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he,
    pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he,
    ← pieceChartWhole_gram M xfer roots conj keep positive d lxfer hpc R x, chart_gram_trace]

include hc he in
/-- Injectivity for the onto argument requires only that the Gram fix this domain. -/
theorem pieceChartOn_inj_of_fix (hfix : ∀ a ∈ D₀, Gr *ᵥ a = a) : Function.Injective ch := by
  have hi := chart_inj_on_gram Ch D₀ Gr (pieceChartWhole_gram M xfer roots conj keep positive d lxfer hpc R x) hfix
  intro a b hab
  rw [pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he,
    pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he] at hab
  exact hi hab
end SymPlGH.Paper.Section15Steps

