module

public import SymPlGH.Paper.Section15PiecesChartStringGramChain
public import SymPlGH.Paper.Section15PiecesChartFixedTransport
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Choosing the domain labels along a running string

At each letter, the next numbered cut is given by Lemma 15.74. The initial
cut lies below the left end of that letter, so the one-letter Gram identity
applies. Transport identifies the projection of the rest of the string.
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
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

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

/-- A nonzero cut of a piece selects a pair of summands whose domain projection
is proportional to the closed Gram of the piece. -/
def ChartGramLetters (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
    ∃ i j : Cs.X centreSortJ, ∃ a : ℂ, a ≠ 0 ∧
      chartClosedGram (chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)) (LC e (GG x)) =
        a • chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j

private theorem chart_gram_cut_step (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (x : Cs.X pieceSort) {k₀ k₁ e : Fin k → ℂ} (hk₀ : MinR k₀) (hk₁ : MinR k₁)
    (hrun : LC k₀ (GG x) = RC k₁ (GG x)) (hne : RC k₁ (GG x) ≠ 0)
    (he : CutUnder O k₀ e) :
    CutUnder O (LE (GG x)) e ∧ LC e (GG x) ≠ 0 ∧
      ∃ e₁, CutUnder O k₁ e₁ ∧ LC e (GG x) = RC e₁ (GG x) := by
  have hL := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
  have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
  have hLr := leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  have hRr := rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  have hin {z : Fin k → ℂ} (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :=
    realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
  have hnext := (lemma_15_74_piece_printed_of M xfer roots conj keep positive d lxfer hpc hper R O x
    hL hR hLr hRr (hleft x) (hright x)
    (fun z z' hz hz' hzz hzs h => carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x
      hR (hin hRr) hz hz' hzz hzs h)
    (fun z z' hz hz' hzz hzs h => carry_left_printed M xfer roots conj keep positive d lxfer hpc R O x
      hL (hin hLr) hz hz' hzz hzs h)
    hk₀ hk₁ hrun hne).1
  obtain ⟨e₁, ⟨he₁, heq, hne₁⟩, -⟩ := hnext e he
  have hkL := minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper R
    hL hLr hk₀ (hrun.trans_ne hne)
  have laws := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have heL := CutAlgebra.isCCut_of_le laws ((hcut _ _).2 he) hkL
  exact ⟨(hcut _ _).1 heL, heq.trans_ne hne₁, e₁, he₁, heq⟩

private theorem chart_gram_selection_runs (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hletter : ChartGramLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e : Fin k → ℂ},
      MinR k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀
        (L.map fun p => (GG p.1, p.2)) →
      CutUnder O k₀ e → ∃ p : Fin (L.map Prod.fst).length → PA, CT O (L.map Prod.fst) e p
  | [], _, _, _, _, _ => ⟨Fin.elim0, trivial⟩
  | (x, k₁) :: L, k₀, e, hk₀, ⟨hrun, hne, hk₁, hL⟩, he => by
    obtain ⟨heL, henz, f, hf, hee⟩ := chart_gram_cut_step M xfer roots conj keep positive d lxfer hpc hper R
      O hleft hright x hk₀ hk₁ hrun hne he
    obtain ⟨i, j, a, ha, hgram⟩ := hletter x e heL henz
    obtain ⟨p, hp⟩ := chart_gram_selection_runs O hleft hright hletter L hk₁ hL hf
    have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
      ⟨he.1.1, he.2.2.1, he.2.1⟩
    have hfc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f :=
      ⟨hf.1.1, hf.2.2.1, hf.2.1⟩
    have ht := chart_word_transport M xfer roots conj keep positive d lxfer hpc R O x
      hc he.1 hfc hf.1 hee _ p
    change ∃ w : Fin (L.map Prod.fst).length.succ → PA, CT O (x :: L.map Prod.fst) e w
    refine ⟨Fin.cons (α := fun _ => PA) (i, j) p, ?_⟩
    rw [chartGramChain]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨hc, he.1, ⟨a, ha, hgram⟩, f, hfc, hee, ht, hp⟩

/-- Choose a pair of summands at each letter of a string running from the initial cut. -/
theorem chart_gram_selection (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀
      (L'.map fun p => (GG p.1, p.2)))
    (hletter : ChartGramLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∃ p : Fin (L'.map Prod.fst).length → PA, CT O (L'.map Prod.fst) e p := by
  obtain ⟨hleft, hright, -, -, hk₀, -, he, -⟩ := h
  exact chart_gram_selection_runs M xfer roots conj keep positive d lxfer hpc hper R O
    hleft hright hletter L' hk₀ hL' he

end SymPlGH.Paper.Section15Steps
