module

public import SymPlGH.Paper.Section15PiecesChartDualPairGram
public import SymPlGH.Paper.Section15PiecesChartPairSignedPhysical
public import SymPlGH.Paper.Section15PiecesLiftLetterClosures
public import SymPlGH.Paper.Section15PiecesChartSignedPairBuild

/-!
# Signed readings at all active pairs from a common place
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

set_option maxHeartbeats 1200000 in
/-- The Gram and signed reading inputs of (T2e) follow from common places.
Only one signed coordinate system is needed for the Gram. Once known, its
identity is physical and gives the reading in every coordinate system. -/
theorem chart_dual_from_places (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (hr : 0 < r) (cF : FineCut d) (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hR : ∀ x, Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x)))
    (hpl : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CU O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
        ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
          CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r ∧ CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r) :
    ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O ∧
    (∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CU O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (Kc e), CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x e i j r) := by
  have hb : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CU O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) → Bal e i j := by
    intro x e he hne i j ha
    exact pairBalanced_of_place M xfer roots conj keep positive d lxfer hpc R ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1 i j (hpl x e he hne i j ha)
  have hs : Sig O (r : ℂ) := by
    apply chartGramSigned_of_pairCores M xfer roots conj keep positive d lxfer hpc hper R O hr
    intro x e he hne
    have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
    let ω : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed M xfer roots conj keep positive d lxfer hpc hper R
      ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O he.1⟩ O he he.2.2.2.2.1
    exact ⟨ω, fun i j ha => ⟨cutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R hc he.1 ω i j hr cF hg (hb x e he hne i j ha)⟩⟩
  refine ⟨chart_dual_active_letters M xfer roots conj keep positive d lxfer hpc hper R O hR hL hb hs, ?_⟩
  intro x e he hne i j ha ω
  obtain ⟨_, _, _, hgr⟩ := chart_dual_pair_gram M xfer roots conj keep positive d lxfer hpc hper R O hR hL hb hs x e he hne i j ha
  exact cutPieceSignedReading_of_printed M xfer roots conj keep positive d lxfer hpc hper R ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1 ω x i j hr cF hg
    (hb x e he hne i j ha) he.2.2.2.1 (hR x) hgr

end SymPlGH.Paper.Section15Steps

