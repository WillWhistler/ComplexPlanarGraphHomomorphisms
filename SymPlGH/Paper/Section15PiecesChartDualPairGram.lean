module

public import SymPlGH.Paper.Section15PiecesChartGramActivePlaces
public import SymPlGH.Paper.Section15PiecesChartGramLetters

/-!
# The one-letter Gram at any balanced active pair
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

set_option maxHeartbeats 1100000 in
/-- Every active pair has the same domain and Gram laws needed for the
one-letter reading. Only balance on the active pairs is used. -/
theorem chart_dual_pair_gram (O : OuterOpening (shoreFamily M)) {r : ℂ}
    (hR : ∀ x, Codes.ptrR (GG x) = r • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = r • LA (RE (GG x)))
    (hbal : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CU O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) → Bal e i j)
    (hsig : Sig O r)
    (x : Cs.X pieceSort) (e : Fin k → ℂ) (he : CU O (LE (GG x)) e) (hne : LC e (GG x) ≠ 0)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) :
    (Pm e i j * Pm e i j = Pm e i j ∧ (Pm e i j)ᴴ = Pm e i j) ∧
    ∃ c : ℂ, c ≠ 0 ∧ chartClosedGram (Bl) (LC e (GG x)) = c • Pm e i j := by
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hpass := zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc he.1
  obtain ⟨hi, hh, -⟩ := chartDomainProj_proj_of_contained M xfer roots conj keep positive d lxfer hpc R hc hpass i j (hbal x e he hne i j ha)
  obtain ⟨ω, hsigned⟩ := hsig x e he hne
  obtain ⟨B, B', J, hB, hB', hj, hiso, hp, hl', hr', hcard⟩ := hsigned i j ha
  have hQ := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hd := chartDomain_dim_of_signed M xfer roots conj keep positive d lxfer hpc hper R (e := e) i j ω hi hQ J hj hiso hcard
  have hs := pieceChartGram₀_diag_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc i j ω hB hB' hi hh hQ J hj hiso hp hl' hr'
  obtain ⟨-, -, hon, -⟩ := pieceChartN_bijOn_of_active M xfer roots conj keep positive d lxfer hpc R x hc he.1
    i j (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1 (hR x) (hL x) he.2.2.2.1 hd hs ha
  exact ⟨⟨hi, hh⟩, chart_step_single_of_comm M xfer roots conj keep positive d lxfer hpc R x hc he.1 i j
    ⟨hi, hh⟩ hs ha hon (chart_gram_comm M xfer roots conj keep positive d lxfer hpc R O x e he hne i j ha ⟨hi, hh⟩)⟩

theorem chart_dual_active_letters (O : OuterOpening (shoreFamily M)) {r : ℂ}
    (hR : ∀ x, Codes.ptrR (GG x) = r • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = r • LA (RE (GG x)))
    (hbal : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CU O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) → Bal e i j)
    (hsig : Sig O r) : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O := by
  intro x e he hne
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  obtain ⟨i,j,ha⟩ := pieceChartDomain_active M xfer roots conj keep positive d lxfer hpc R x hc he.1 hne
  exact ⟨i,j,chart_dual_pair_gram M xfer roots conj keep positive d lxfer hpc hper R O hR hL hbal hsig x e he hne i j ha⟩

end SymPlGH.Paper.Section15Steps

