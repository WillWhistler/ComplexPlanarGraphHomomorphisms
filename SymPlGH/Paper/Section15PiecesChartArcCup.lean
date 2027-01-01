module

public import SymPlGH.Paper.Section15PiecesChartArcRead
public import SymPlGH.Paper.Section15PiecesChartArcReal
public import SymPlGH.Paper.Section15PiecesChartArcProj
public import SymPlGH.Paper.Section15PiecesChartRegularStar
public import SymPlGH.Paper.Section15PiecesT3_1572ArcLift

/-!
# Lemma 15.76. The cup case of the induction on labelled arcs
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
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IdW" => fun n => (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GLe" => fun e xs => (LA e ⊗ₖ (IdW) (List.length xs)) * Ps xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "chT" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Under" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

variable (O : OuterOpening (shoreFamily M)) {r : ℂ} (hr₀ : r ≠ 0)
    (htr : ∀ x, Codes.ptrR (Pr x) = r • LA (LE (Pr x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)

set_option maxHeartbeats 1800000


set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

include hr₀ htr hletter honto in
/-- A commuting realisable projection has a vector along every chain of cuts. -/
theorem chart_arc_map (hA2 : ∀ (xs : List (Cs.X pieceSort))
      {X : Matrix (Fin k × (Tn) xs.length) (Fin k × (Tn) xs.length) ℂ},
      StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R xs.length X →
      StringLiftPassed M xfer roots conj keep positive d lxfer hpc R xs.length X →
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
        (stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs)))
    (xs : List (Cs.X pieceSort)) {kk e f : Fin k → ℂ} (he : Under O kk e)
    (hw : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f)
    {X : Matrix (Fin k × (Tn) xs.length) (Fin k × (Tn) xs.length) ℂ}
    (hX : StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R xs.length X) :
    ∃ g ∈ (Ke e).maps [] (Zw xs.length),
      chT e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R g) = (GLe) e xs * X * Ps xs := by
  have hU := (PL₀).choose_spec.choose_spec.1
  have hml := (PL₀).choose_spec.choose_spec.2
  have hfl := (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec
  obtain ⟨Sw, hSw⟩ := chart_regular_star M xfer roots conj keep positive d lxfer hpc hU hml hfl
  have hpass := stringLiftPassed_holds M xfer roots conj keep positive d lxfer hpc hper R O
    ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ _ hX
  exact chart_arc_read M xfer roots conj keep positive d lxfer hpc hper R hU hml hfl Sw hSw O hr₀ htr hletter honto
    xs he hw hX.2.2.1 hX.2.2.2 (hA2 xs hX hpass)

include hr₀ htr hletter honto in
/-- Apply the projection rule just to the ordinary doubled cup, then remove
its normalisation. The arc induction handles all further cuts. -/
theorem chart_arc_cup (hA2 : ∀ (xs : List (Cs.X pieceSort))
      {X : Matrix (Fin k × (Tn) xs.length) (Fin k × (Tn) xs.length) ℂ},
      StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R xs.length X →
      StringLiftPassed M xfer roots conj keep positive d lxfer hpc R xs.length X →
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
        (stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs))) :
    ArcVecCup M xfer roots conj keep positive d lxfer hpc hper R O := by
  intro x y kk e f he hw
  obtain ⟨c, hc, hproj⟩ := chart_arc_proj M xfer roots conj keep positive d lxfer hpc hper R (chart_arc_real M xfer roots conj keep positive d lxfer hpc hper R)
  obtain ⟨g, hg, hread⟩ := chart_arc_map M xfer roots conj keep positive d lxfer hpc hper R O hr₀ htr hletter honto hA2 [x, y] he hw hproj
  refine ⟨c⁻¹ • g, Submodule.smul_mem _ _ hg, ?_⟩
  have hs : mapUnitVec M xfer roots conj keep positive d lxfer hpc R (c⁻¹ • g) = c⁻¹ • mapUnitVec M xfer roots conj keep positive d lxfer hpc R g := by
    unfold mapUnitVec
    rw [Matrix.smul_mulVec]
  rw [hs, ← pieceStringChartLinear_apply, map_smul, pieceStringChartLinear_apply, hread,
    Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hc]

end SymPlGH.Paper.Section15Steps

