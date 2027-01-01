module

public import SymPlGH.Paper.Section15PiecesChartStringOnto
public import SymPlGH.Paper.Section15PiecesChartStringSupported
public import SymPlGH.Paper.Section15PiecesChartStringUnitProof
public import SymPlGH.Paper.Section15PiecesChartStringRun
public import SymPlGH.Paper.Section15PiecesChartStringAgreement
public import SymPlGH.Paper.Section15PiecesChartStringLaws

/-!
# Lemma 15.75 · The string chart and its full image at a numbered cut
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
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


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1600000 in
/-- Lemma 15.75 (T2e) at the printed family. For every running string from the root,
the chart preserves the product, unit and adjoint and its image is exactly the right
commutant supported on the cut. -/
theorem stringChartIso_of_setting_printed (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) :
    StringChartIso M xfer roots conj keep positive d lxfer hpc R e (L'.map Prod.fst) := by
  have hready := chart_string_ready M xfer roots conj keep positive d lxfer hpc hper R O L h L' hL'
  obtain ⟨_, _, _, _, _, _, hcut, _⟩ := h
  obtain ⟨hc,he⟩ := chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O hcut
  obtain ⟨μ,hB,hμ⟩ := pieceStringChart_mul_printed M xfer roots conj keep positive d lxfer hpc R hc he
  obtain ⟨u,hu,hη⟩ := pieceStringChart_unit_printed M xfer roots conj keep positive d lxfer hpc R e
  obtain ⟨Sw,hs⟩ := pieceStringChart_star_printed M xfer roots conj keep positive d lxfer hpc R hc he
  refine ⟨⟨μ,hB,hμ _⟩, ⟨u,hu,hη _⟩, ⟨Sw _, hs _⟩, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨v,rfl⟩
    exact chart_string_supported M xfer roots conj keep positive d lxfer hpc R hc he _ v
  · exact fun hX => chart_range_onto M xfer roots conj keep positive d lxfer hpc R _ hc
      hready X hX.1 hX.2.1 hX.2.2

end SymPlGH.Paper.Section15Steps

