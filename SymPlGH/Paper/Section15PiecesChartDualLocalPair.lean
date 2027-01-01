module

public import SymPlGH.Paper.Section15PiecesChartPairSignedPhysical
public import SymPlGH.Paper.Section15PiecesChartSignedPairBuild
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeIdeal
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeFinal
public import SymPlGH.Paper.Section15PiecesChartGramActivePlaces

/-!
# The dimension, Gram and signed reading at any active cut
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

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) 

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R




set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bal" => ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sig" => ChartGramSigned M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option maxHeartbeats 900000 in
/-- The balance and the two graded summands at a specified active pair.
The cut need not be minimal, and its signed coordinates may be arbitrary. -/
theorem chart_dual_local_pair (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (hr : 0 < r) (cF : FineCut d) (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
    (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0)
    (K : CutSignedCoords (Kc e)) :
    Bal e i j ∧ ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e K i j (r : ℂ) := by
  have hw := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  have hp := cutSummand_common_place M xfer roots conj keep positive d lxfer hpc hper R O hc
    (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC) hw K hΘ
    (zeroAlgThetaCutIdeal_holds M xfer roots conj keep positive d lxfer hpc R O hc.2.1 hc.1 hw) cF hr hg (G := GG x) i j ha
  have hb := pairBalanced_of_place M xfer roots conj keep positive d lxfer hpc R hc hC i j hp
  exact ⟨hb, chartPairSigned_of_numbered M xfer roots conj keep positive d lxfer hpc hper R x i j O hc hC K hr
    (cutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R hc hC K i j hr cF hg hb)⟩

set_option maxHeartbeats 1000000 in
/-- The domain dimension, Gram scalar and projection identities at a cut of
Lemma 15.71 precede the reading of the trace in the signed algebra. -/
theorem chart_dual_local_facts (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (hr : 0 < r) (cF : FineCut d) (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
    (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0)
    (K : CutSignedCoords (Kc e)) :
    (Module.finrank ℂ (Dom e i j) : ℂ) = (r : ℂ) ^ 2 * Matrix.trace (LA e) ∧
    (∃ c : ℂ, ∀ a ∈ Dom e i j, star a ⬝ᵥ pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x *ᵥ a = c * (star a ⬝ᵥ a)) ∧
    (Pm e i j * Pm e i j = Pm e i j ∧ (Pm e i j)ᴴ = Pm e i j) ∧ Bal e i j := by
  obtain ⟨hb, B, B', J, hB, hB', hj, hiso, hp, hl', hr', hcard⟩ :=
    chart_dual_local_pair M xfer roots conj keep positive d lxfer hpc hper R O hr cF hg hΘ x hc hC i j ha K
  obtain ⟨hi, hh, -⟩ := chartDomainProj_proj_of_contained M xfer roots conj keep positive d lxfer hpc R hc
    (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC) i j hb
  have hQ := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  exact ⟨chartDomain_dim_of_signed M xfer roots conj keep positive d lxfer hpc hper R (e := e) i j K hi hQ J hj hiso hcard,
    pieceChartGram₀_diag_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc i j K hB hB' hi hh hQ J hj hiso hp hl' hr',
    ⟨hi, hh⟩, hb⟩

set_option maxHeartbeats 900000 in
/-- At the same cut the two piece counts give the signed reading by
identifying the physical Gram on the entire domain. -/
theorem chart_dual_local_reading (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (hr : 0 < r) (cF : FineCut d) (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
    (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0)
    (K : CutSignedCoords (Kc e))
    (hle : regAlgProd (frobRegAlg R) e (LE (GG x)) = e)
    (hR : Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x))) :
    CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨hd, hs, hp, hb⟩ := chart_dual_local_facts M xfer roots conj keep positive d lxfer hpc hper R O hr cF hg hΘ x hc hC i j ha K
  obtain ⟨-, -, hon, -⟩ := pieceChartN_bijOn_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC i j
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1 hR hL hle hd hs ha
  obtain ⟨γ, -, hgr⟩ := chart_step_single_of_comm M xfer roots conj keep positive d lxfer hpc R x hc hC i j hp hs ha hon
    (chart_summand_gram_physical M xfer roots conj keep positive d lxfer hpc R x e i j)
  exact cutPieceSignedReading_of_printed M xfer roots conj keep positive d lxfer hpc hper R hc hC K x i j hr cF hg hb hle hR hgr

end SymPlGH.Paper.Section15Steps

