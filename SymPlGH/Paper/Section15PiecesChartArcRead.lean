module

public import SymPlGH.Paper.Section15PiecesChartArcIso
public import SymPlGH.Paper.Section15PiecesChartArcSelection
public import SymPlGH.Paper.Section15PiecesT3_1572ConvSetting

/-!
# Lemma 15.76. Reading a commuting operator along a chain of cuts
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

variable {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => (ml * Uᴴ)
variable
    (Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ)
    (hSw : ∀ n, (∀ w, (Sl n w)ᴴ = ∑ j, Sw n j w • Sl n j) ∧
      (∀ w, (placeSlice (MW μ₀ n) w)ᴴ = ∑ j, Sw n j w • placeSlice (MW μ₀ n) j))


variable (O : OuterOpening (shoreFamily M)) {r : ℂ} (hr₀ : r ≠ 0)
    (htr : ∀ x, Codes.ptrR (Pr x) = r • LA (LE (Pr x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)

set_option maxHeartbeats 1800000

private theorem arc_trace_ne {Y : Type} [Fintype Y]
    (A B : Matrix Y Y ℂ) (hA : A * A = A) (hA' : Aᴴ = A) (hB : B * B = B) (hB' : Bᴴ = B)
    (hne : A * B ≠ 0) : Matrix.trace (A * B) ≠ 0 := by
  intro h
  apply hne
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul, hB', hA',
    Matrix.mul_assoc B A, Matrix.trace_mul_comm B, ← Matrix.mul_assoc A A B, hA, Matrix.mul_assoc, hB]
  exact h


include hU hml hfl hSw hr₀ htr hletter honto in
/-- The reading of a commuting lift operator along a chain of cuts. The zero
corner is automatic. In the other case the cut string has nonzero trace. -/
theorem chart_arc_read (xs : List (Cs.X pieceSort))
    {kk e f : Fin k → ℂ} (he : Under O kk e) (hw : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f)
    {X : Matrix (Fin k × (Tn) xs.length) (Fin k × (Tn) xs.length) ℂ}
    (hXl : ∀ z, (LA z ⊗ₖ (IdW) xs.length) * X = X * (LA z ⊗ₖ (IdW) xs.length))
    (hXr : ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z =
      numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z * X)
    (hG : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs))) :
    ∃ g ∈ (Ke e).maps [] (Zw xs.length),
      chT e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R g) =
        (GLe) e xs * X * Ps xs := by
  by_cases hz : (GLe) e xs = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hz, zero_mul, zero_mul, ← pieceStringChartLinear_apply]
    unfold mapUnitVec
    rw [Matrix.zero_mulVec, map_zero]
  obtain ⟨hc, heq⟩ := chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he
  have ht := arc_trace_ne _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc xs) (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs) (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs) hz
  obtain ⟨p, hch, hp⟩ := chart_arc_selection M xfer roots conj keep positive d lxfer hpc hper R O hr₀ htr hletter xs hw
  obtain ⟨a, ha, hg⟩ := chart_string_gram_chain M xfer roots conj keep positive d lxfer hpc hper R O xs p hch
  have hP := chart_string_domain_proj_at M xfer roots conj keep positive d lxfer hpc hper R hc xs.length p hp
  have hi := chart_arc_iso M xfer roots conj keep positive d lxfer hpc hper R O honto xs he hw
  have hread := chart_reading_phys M xfer roots conj keep positive d lxfer hpc R hU hml hfl hc heq xs p ha hg hP.1 hP.2 Sw hSw hi ht
  exact cutMap_of_stringProj M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 xs p _ _ _ hread hP hXl hXr hG

end SymPlGH.Paper.Section15Steps

