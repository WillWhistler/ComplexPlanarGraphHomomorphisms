module

public import SymPlGH.Paper.Section15PiecesChartGramActive
public import SymPlGH.Paper.Section15PiecesChartFixedProj
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-!
# Extending active pair selections across a concatenation

The prefix has its own cut chain. A choice of pair at its first letter
works with any remaining string whose starting cut is the next cut.
Reflection brings all projection identities back through that letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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

/-- Orthogonality of the one-letter domain projections at the selected pairs. -/
abbrev ChartSelectedProjections {n : ℕ} (e : Fin k → ℂ) (p : Fin n → PA) : Prop :=
  ∀ t, Dm e (p t).1 (p t).2 * Dm e (p t).1 (p t).2 = Dm e (p t).1 (p t).2 ∧
    (Dm e (p t).1 (p t).2)ᴴ = Dm e (p t).1 (p t).2

local notation "Sel" => ChartSelectedProjections M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
local notation "Un" => (frobRegAlg R).unit

private theorem chart_gram_append_cut (O : OuterOpening (shoreFamily M))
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

include hper in
private theorem chart_gram_append_step (O : OuterOpening (shoreFamily M))
    (x : Cs.X pieceSort) {e g : Fin k → ℂ} (hc : Cp e) (he : CutUnder O Un e)
    (hg : Cp g) (hG : CutUnder O Un g) (hee : LC e (GG x) = RC g (GG x))
    {dd : ℂ} (hdd : dd ≠ 0) (hcl : Codes.ptrR (LC e (GG x)) = dd • LA e)
    (i j : Cs.X centreSortJ) (hij : Dm e i j * Dm e i j = Dm e i j ∧ (Dm e i j)ᴴ = Dm e i j)
    (hgram : ∃ a : ℂ, a ≠ 0 ∧ chartClosedGram (Bsl) (LC e (GG x)) = a • Dm e i j)
    (ys : List (Cs.X pieceSort)) (p : Fin ys.length → PA) (hy : CT O ys g p) (hp : Sel g p) :
    CT O (x :: ys) e (Fin.cons (α := fun _ => PA) (i,j) p) ∧
      Sel e (Fin.cons (α := fun _ => PA) (i,j) p) := by
  have ht := chart_word_transport M xfer roots conj keep positive d lxfer hpc R O x
    hc he.1 hg hG.1 hee _ p
  constructor
  · rw [chartGramChain]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨hc, he.1, hgram, g, hg, hee, ht, hy⟩
  · intro t
    cases t using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hij
    | succ t =>
      simp only [Fin.cons_succ]
      exact chart_fixed_reflect_pair M xfer roots conj keep positive d lxfer hpc hper R O x
        hc he.1 hg hG.1 hee (p t).1 (p t).2 hcl hdd (hp t).1 (hp t).2

include hper in
/-- Choose pairs on a given chain once, preserving the Gram and projection
laws under concatenation with any selection made at the final cut. -/
theorem chart_gram_append (O : OuterOpening (shoreFamily M))
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (hc : Cp e) {dd : ℂ} (hdd : dd ≠ 0)
    (htr : ∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (hch : WC O xs e f) :
    ∃ p : Fin xs.length → PA, CT O xs e p ∧ Sel e p ∧
      ∀ (ys : List (Cs.X pieceSort)) (p' : Fin ys.length → PA), CT O ys f p' → Sel f p' →
        CT O (xs ++ ys) e (chartAppendPairs xs ys p p') ∧
          Sel e (chartAppendPairs xs ys p p') := by
  induction xs generalizing e with
  | nil =>
    change f = e at hch
    subst f
    exact ⟨Fin.elim0, trivial, fun t => Fin.elim0 t, fun _ _ hy hp => ⟨hy, hp⟩⟩
  | cons x xs ih =>
    rw [WordChain] at hch
    obtain ⟨g, hg, -, hee, -, hle, he, hG, htail⟩ := hch
    obtain ⟨heL, hcl, hne⟩ := chart_gram_append_cut M xfer roots conj keep positive d lxfer hpc R
      O x he hle hdd (htr x)
    obtain ⟨i, j, hij, hgram⟩ := hletter x e heL hne
    have hstep := chart_gram_append_step M xfer roots conj keep positive d lxfer hpc hper R O x
      hc he hg hG hee hdd hcl i j hij hgram
    obtain ⟨p, hxs, hp, hmore⟩ := ih hg htail
    obtain ⟨hhead, hproj⟩ := hstep xs p hxs hp
    refine ⟨Fin.cons (α := fun _ => PA) (i,j) p, hhead, hproj, ?_⟩
    intro ys p' hy hp'
    obtain ⟨hy', hpy⟩ := hmore ys p' hy hp'
    simp only [chartAppendPairs, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    exact hstep (xs ++ ys) (chartAppendPairs xs ys p p') hy' hpy

end SymPlGH.Paper.Section15Steps
