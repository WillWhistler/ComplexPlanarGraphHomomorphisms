module

public import SymPlGH.Paper.Section15PiecesChartClosePath

/-!
# The Gram law of a path of numbered pairs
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

include hper in
/-- Both physical inputs are obtained by following the same chosen path. -/
theorem chart_close_path_gram (O : OuterOpening (shoreFamily M))
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} {p : Fin xs.length → PA}
    {dd : ℂ} (hdd : dd ≠ 0) (hR : ∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x)))
    (hp : PathG O xs e f p) : CT O xs e p ∧ Sel e p := by
  induction xs generalizing e with
  | nil => exact ⟨trivial, fun t => Fin.elim0 t⟩
  | cons x xs ih =>
    rw [ChartClosePath] at hp
    obtain ⟨g,hg,-,heq,he,hG,-,-,hP,hgr,ht⟩ := hp
    have hc : Cp e := ⟨he.1.1, he.2.2.1, he.2.1⟩
    obtain ⟨hy, hpy⟩ := ih ht
    have hle := he.2.2.2.1
    have hcl : Codes.ptrR (LC e (GG x)) = dd • LA e := by
      unfold leftCut numLeft
      rw [codes_ptrR_kron_one_mul, hR, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hle]
    constructor
    · rw [chartGramChain]
      exact ⟨hc, he.1, hgr, g, hg, heq, chart_word_transport M xfer roots conj keep positive d lxfer hpc R
        O x hc he.1 hg hG.1 heq xs.length (fun t => p t.succ), hy⟩
    · intro t
      cases t using Fin.cases with
      | zero => exact hP
      | succ t =>
        exact chart_fixed_reflect_pair M xfer roots conj keep positive d lxfer hpc hper R O x
          hc he.1 hg hG.1 heq (p t.succ).1 (p t.succ).2 hcl hdd (hpy t).1 (hpy t).2

end SymPlGH.Paper.Section15Steps

