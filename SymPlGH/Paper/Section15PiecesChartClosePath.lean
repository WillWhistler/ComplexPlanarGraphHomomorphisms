module

public import SymPlGH.Paper.Section15PiecesChartGramAppend
public import SymPlGH.Paper.Section15PiecesChartClosePointTrace
public import SymPlGH.Paper.Section15PiecesChartClosePoint

/-!
# Active pairs along the reached cuts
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutUnder" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => chartGramChain M xfer roots conj keep positive d lxfer hpc R

local notation "Dm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)

local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)
local notation "DW" => strType q [false, true]

local notation "Sel" => ChartSelectedProjections M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
local notation "Un" => (frobRegAlg R).unit


set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GramH" => ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R

/-- Follow the cuts and record the actual active numbered pair at each step. -/
def ChartClosePath (O : OuterOpening (shoreFamily M)) :
    (xs : List (Cs.X pieceSort)) → (Fin k → ℂ) → (Fin k → ℂ) → (Fin xs.length → PA) → Prop
  | [], e, f, _ => f = e
  | x :: xs, e, f, p => ∃ g, Cp g ∧ regAlgProd (frobRegAlg R) g (RE (GG x)) = g ∧
    LC e (GG x) = RC g (GG x) ∧ CutUnder O (LE (GG x)) e ∧ CutUnder O Un g ∧
    LC e (GG x) ≠ 0 ∧
    (∃ a ∈ Dom e (p 0).1 (p 0).2, Ch e (GG x) a ≠ 0) ∧
    (Dm e (p 0).1 (p 0).2 * Dm e (p 0).1 (p 0).2 = Dm e (p 0).1 (p 0).2 ∧
      (Dm e (p 0).1 (p 0).2)ᴴ = Dm e (p 0).1 (p 0).2) ∧
    (∃ a : ℂ, a ≠ 0 ∧ chartClosedGram (Bsl) (LC e (GG x)) = a • Dm e (p 0).1 (p 0).2) ∧
    ChartClosePath O xs g f (fun t => p t.succ)

theorem chart_close_path_cut (O : OuterOpening (shoreFamily M))
    (x : Cs.X pieceSort) {e : Fin k → ℂ} (he : CutUnder O Un e)
    (hle : regAlgProd (frobRegAlg R) e (LE (GG x)) = e)
    {dd : ℂ} (hdd : dd ≠ 0) (htr : Codes.ptrR (GG x) = dd • LA (LE (GG x))) :
    CutUnder O (LE (GG x)) e ∧ Codes.ptrR (LC e (GG x)) = dd • LA e ∧ LC e (GG x) ≠ 0 := by
  have hcl : Codes.ptrR (LC e (GG x)) = dd • LA e := by
    unfold leftCut numLeft
    rw [codes_ptrR_kron_one_mul, htr, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hle]
  refine ⟨⟨he.1, he.2.1, he.2.2.1, hle, he.2.2.2.2⟩, hcl, ?_⟩
  intro hz
  have hzero : Codes.ptrR (0 : Matrix (Fin k × DW) (Fin k × DW) ℂ) = 0 := by
    ext
    simp [Codes.ptrR]
  rw [hz, hzero] at hcl
  have hu := congrArg (fun B => B *ᵥ Un) hcl
  rw [Matrix.zero_mulVec, Matrix.smul_mulVec, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)] at hu
  exact (smul_ne_zero hdd he.2.2.2.2.1) hu.symm


theorem chart_close_path_choose (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} {dd : ℂ} (hdd : dd ≠ 0)
    (htr : ∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x)))
    (hletter : GramH O) (hw : WC O xs e f) :
    ∃ p, PathG O xs e f p := by
  induction xs generalizing e with
  | nil => exact ⟨Fin.elim0, hw⟩
  | cons x xs ih =>
    rw [WordChain] at hw
    obtain ⟨g, hg, hsp, heq, hC, hle, he, hG, ht⟩ := hw
    obtain ⟨hcut, -, hne⟩ := chart_close_path_cut M xfer roots conj keep positive d lxfer hpc R
      O x he hle hdd (htr x)
    obtain ⟨i, j, hp, c, hn, hgram⟩ := hletter x e hcut hne
    obtain ⟨p, htail⟩ := ih ht
    refine ⟨Fin.cons (α := fun _ => PA) (i,j) p, ?_⟩
    rw [ChartClosePath]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine ⟨g, hg, hsp, heq, hcut, hG, hne, ⟨_, chart_close_point_mem
      M xfer roots conj keep positive d lxfer hpc R e i j, ?_⟩, hp, ⟨c, hn, hgram⟩, htail⟩
    have hc : Cp e := ⟨he.1.1, he.2.2.1, he.2.1⟩
    rw [chart_close_point_unit M xfer roots conj keep positive d lxfer hpc R O x hc hC i j hp.1 hgram]
    exact hne

theorem chart_close_path_append (O : OuterOpening (shoreFamily M)) (xs ys : List (Cs.X pieceSort))
    {e f g : Fin k → ℂ} {p : Fin xs.length → PA} {p' : Fin ys.length → PA}
    (hx : PathG O xs e f p) (hy : PathG O ys f g p') :
    PathG O (xs ++ ys) e g (chartAppendPairs xs ys p p') := by
  induction xs generalizing e with
  | nil =>
    change f = e at hx
    subst f
    exact hy
  | cons x xs ih =>
    rw [ChartClosePath] at hx
    obtain ⟨b, hb, hr, heq, hc, hg, hn, ha, hp, hgr, ht⟩ := hx
    simp only [List.cons_append, ChartClosePath, chartAppendPairs, Fin.cons_zero, Fin.cons_succ]
    exact ⟨b, hb, hr, heq, hc, hg, hn, ha, hp, hgr, ih ht⟩

end SymPlGH.Paper.Section15Steps

