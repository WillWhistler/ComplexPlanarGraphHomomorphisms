module

public import SymPlGH.Paper.Section15PiecesChartArcPieces
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Holds
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorLift
public import SymPlGH.Paper.Section15PiecesLiftGenerators
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15PiecesChartArcBendPass
public import SymPlGH.Paper.Section15PiecesChartArcBendHom
public import SymPlGH.Paper.Section15PiecesChartArcBendWire
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorMain
public import SymPlGH.Paper.Section15PiecesT3_1572NestedCup
public import SymPlGH.Paper.Section15PiecesChartArcRead
public import SymPlGH.Paper.Section15PiecesChartDualPathFacts
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs

/-!
# Lemma 15.75 (T2e): every operator of the kind has a vector

* `chart_arc_a2_op`: for a map of the lifts `X` on the string (realisable, commuting with the two actions, passed by
  the lifts), the half-closed chart Gram of `T X T` is a map of the lifts;
* `kindHasVector_of_path`: **every operator of the kind on `eT` is the chart of a vector at `e`** fixed by the domain
  projection of a path (`KindHasVector`): the value at `e` of a map of the lifts from the unit into the product of the
  factors.

Paper: Lemma 15.75 (T2e), *two spaces*.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

local notation "Yn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => stringActArray M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "σY" Z:max n:max => (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ

set_option quotPrecheck false in
set_option hygiene false in
local notation "σW" Z:max n:max => wordZCross M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n) Z

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (hper : 2 < period)
include conj keep positive in

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

/-- **The half-closed chart Gram of a map of the lifts on a string is a map of the lifts** (Lemma 15.75 (T2e),
*two spaces*): for `X` realisable, commuting with the two actions and passed by the lifts, and a cup of the string,
the half-closed chart Gram of `T X T` is a map of the lifts, `T` the piece string. -/
theorem chart_arc_a2_op (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    (Cd : StringCupData M xfer roots conj keep positive d lxfer hpc xs.length)
    {X : Matrix (Fin k × (Yn) xs.length) (Fin k × (Yn) xs.length) ℂ}
    (hX : StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R xs.length X) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs)) := by
  have hP := chart_arc_piece_proj M xfer roots conj keep positive d lxfer hpc hper R xs
  have hp := stringLiftPassed_holds M xfer roots conj keep positive d lxfer hpc hper R O
    ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ _ hP
  refine isWordLiftMap_stringHalfGram_of_cup M xfer roots conj keep positive d lxfer hpc R hper Cd ?_ ?_ ?_
  · exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hP.1 hX.1) hP.1
  · intro z
    rw [← Matrix.mul_assoc _ _ (Ps xs), ← Matrix.mul_assoc _ _ X, hP.2.2.1 z,
      Matrix.mul_assoc (Ps xs) _ X, hX.2.1 z, ← Matrix.mul_assoc (Ps xs) X,
      Matrix.mul_assoc (Ps xs * X) _ (Ps xs), hP.2.2.1 z, ← Matrix.mul_assoc]
  · intro Z
    have p := lPassed_of_stringLiftPassed M xfer roots conj keep positive d lxfer hpc R hp Z
    have x := lPassed_of_stringLiftPassed M xfer roots conj keep positive d lxfer hpc R hX.2.2.2 Z
    exact p.mul M xfer roots conj keep positive d lxfer hpc R (x.mul M xfer roots conj keep positive d lxfer hpc R p)

set_option maxHeartbeats 1600000 in
/-- **Every operator of the kind has a vector** (Lemma 15.75 (T2e), *two spaces*): at a cut `e` under `kk` with a
word chain along `xs` and a path `p` of chosen pairs, with the closures `r L` of the pieces, the active letters and
the charts onto, every operator of the kind on `eT` is the chart of a map of the calculus at `e` from the unit, fixed
by the domain projection of `p`. -/
theorem kindHasVector_of_path (O : OuterOpening (shoreFamily M)) {r : ℂ} (hr₀ : r ≠ 0)
    (htr : ∀ x, Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (xs : List (Cs.X pieceSort)) {kk e f : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O kk e)
    (hw : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f)
    {p : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ}
    (hp : ChartClosePath M xfer roots conj keep positive d lxfer hpc R O xs e f p) :
    KindHasVector M xfer roots conj keep positive d lxfer hpc hper R e xs p := by
  have hU := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1
  have hml := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2
  have hfl := (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec
  obtain ⟨Sw, hSw⟩ := chart_regular_star M xfer roots conj keep positive d lxfer hpc hU hml hfl
  obtain ⟨hPi, hPch⟩ := chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O xs he hr₀ htr hp
  obtain ⟨hc, -⟩ := chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he
  have hPm := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 xs.length p
  -- the charts of the maps from the unit form a subspace containing the cuts of the maps of the lifts
  have hgen : ∀ K₀ ∈ Submodule.span ℂ {X | StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R xs.length X},
      ∃ g ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zeroWord M xfer roots conj keep positive d hpc xs.length),
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R g) =
          (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Yn) xs.length) ((Yn) xs.length) ℂ)) * Ps xs * K₀ * Ps xs := by
    intro K₀ hK₀
    induction hK₀ using Submodule.span_induction with
    | mem X hX =>
      exact chart_arc_read M xfer roots conj keep positive d lxfer hpc hper R hU hml hfl Sw hSw O hr₀ htr hletter honto
        xs he hw hX.2.1 hX.2.2.1
        (chart_arc_a2_op M xfer roots conj keep positive d lxfer hpc R hper O xs
          (stringCupData M xfer roots conj keep positive d lxfer hpc xs.length) hX)
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [Matrix.mul_zero, Matrix.zero_mul, ← pieceStringChartLinear_apply]
      unfold mapUnitVec
      rw [Matrix.zero_mulVec, map_zero]
    | add X Y _ _ hX hY =>
      obtain ⟨g, hg, hgX⟩ := hX
      obtain ⟨g', hg', hgY⟩ := hY
      refine ⟨g + g', Submodule.add_mem _ hg hg', ?_⟩
      have hmu : mapUnitVec M xfer roots conj keep positive d lxfer hpc R (g + g') =
          mapUnitVec M xfer roots conj keep positive d lxfer hpc R g + mapUnitVec M xfer roots conj keep positive d lxfer hpc R g' := by
        unfold mapUnitVec; rw [Matrix.add_mulVec]
      rw [hmu, ← pieceStringChartLinear_apply, map_add, pieceStringChartLinear_apply, pieceStringChartLinear_apply,
        hgX, hgY, Matrix.mul_add, Matrix.add_mul]
    | smul a X _ hX =>
      obtain ⟨g, hg, hgX⟩ := hX
      refine ⟨a • g, Submodule.smul_mem _ _ hg, ?_⟩
      have hmu : mapUnitVec M xfer roots conj keep positive d lxfer hpc R (a • g) =
          a • mapUnitVec M xfer roots conj keep positive d lxfer hpc R g := by
        unfold mapUnitVec; rw [Matrix.smul_mulVec]
      rw [hmu, ← pieceStringChartLinear_apply, map_smul, pieceStringChartLinear_apply, hgX, Matrix.mul_smul,
        Matrix.smul_mul]
  intro K ⟨K₀, hK₀, hK⟩
  obtain ⟨g, hg, hgK⟩ := hgen K₀ hK₀
  refine ⟨stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length p * g,
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hg hPm, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hPi]
  · have hmu : mapUnitVec M xfer roots conj keep positive d lxfer hpc R
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length p * g) =
        stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length p *ᵥ
          mapUnitVec M xfer roots conj keep positive d lxfer hpc R g := by
      unfold mapUnitVec; rw [Matrix.mulVec_mulVec]
    rw [hmu, hPch, hgK, hK]

end SymPlGH.Paper.Section15Steps
