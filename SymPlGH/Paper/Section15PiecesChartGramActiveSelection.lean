module

public import SymPlGH.Paper.Section15PiecesChartGramActive
public import SymPlGH.Paper.Section15PiecesChartFixedProj
public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# Reflecting the projections of the active pairs to the starting cut

Each nonzero cut selects one orthogonal pair projection. At the next cut
the induction gives the projection identities for the rest of the string.
Closing the first cut piece gives the nonzero trace factor needed to
reflect those identities through it.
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

local notation "Dm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)

private theorem chart_gram_active_cut_step (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (x : Cs.X pieceSort) {k₀ k₁ e : Fin k → ℂ} (hk₀ : MinR k₀) (hk₁ : MinR k₁)
    (hrun : LC k₀ (GG x) = RC k₁ (GG x)) (hne : RC k₁ (GG x) ≠ 0)
    (he : CutUnder O k₀ e) {r : ℂ} (htr : Codes.ptrR (GG x) = r • LA (LE (GG x))) :
    CutUnder O (LE (GG x)) e ∧ LC e (GG x) ≠ 0 ∧
      Codes.ptrR (LC e (GG x)) = r • LA e ∧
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
  have hE := (hcut _ _).1 heL
  refine ⟨hE, heq.trans_ne hne₁, ?_, e₁, he₁, heq⟩
  unfold leftCut numLeft
  rw [codes_ptrR_kron_one_mul, htr, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hE.2.2.2.1]

private theorem chart_gram_active_selection_runs (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    {r : ℂ} (hr₀ : r ≠ 0) (htr : ∀ x, Codes.ptrR (GG x) = r • LA (LE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e : Fin k → ℂ},
      MinR k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀
        (L.map fun p => (GG p.1, p.2)) →
      CutUnder O k₀ e → ∃ p : Fin (L.map Prod.fst).length → PA, CT O (L.map Prod.fst) e p ∧
      ∀ t, Dm e (p t).1 (p t).2 * Dm e (p t).1 (p t).2 = Dm e (p t).1 (p t).2 ∧
        (Dm e (p t).1 (p t).2)ᴴ = Dm e (p t).1 (p t).2
  | [], _, _, _, _, _ => ⟨Fin.elim0, trivial, fun t => Fin.elim0 t⟩
  | (x, k₁) :: L, k₀, e, hk₀, ⟨hrun, hne, hk₁, hL⟩, he => by
    obtain ⟨heL, henz, hcl, f, hf, hee⟩ := chart_gram_active_cut_step M xfer roots conj keep positive d lxfer hpc hper R
      O hleft hright x hk₀ hk₁ hrun hne he (htr x)
    obtain ⟨i, j, hij, hg⟩ := hletter x e heL henz
    obtain ⟨p, hp, hpj⟩ := chart_gram_active_selection_runs O hleft hright hr₀ htr hletter L hk₁ hL hf
    have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
      ⟨he.1.1, he.2.2.1, he.2.1⟩
    have hfc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f :=
      ⟨hf.1.1, hf.2.2.1, hf.2.1⟩
    have ht := chart_word_transport M xfer roots conj keep positive d lxfer hpc R O x
      hc he.1 hfc hf.1 hee _ p
    refine ⟨Fin.cons (α := fun _ => PA) (i, j) p, ?_, ?_⟩
    · change CT O (x :: L.map Prod.fst) e (Fin.cons (α := fun _ => PA) (i, j) p)
      rw [chartGramChain]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact ⟨hc, he.1, hg, f, hfc, hee, ht, hp⟩
    · intro t
      change Fin (L.map Prod.fst).length.succ at t
      cases t using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hij
      | succ t =>
        simp only [Fin.cons_succ]
        exact chart_fixed_reflect_pair M xfer roots conj keep positive d lxfer hpc hper R O x
          hc he.1 hfc hf.1 hee (p t).1 (p t).2 hcl hr₀ (hpj t).1 (hpj t).2

/-- Along any run choose the active pairs with Gram identities at the successive
cuts and orthogonal projection identities at the original cut. -/
theorem chart_gram_active_selection (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀
      (L'.map fun p => (GG p.1, p.2)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∃ p : Fin (L'.map Prod.fst).length → PA, CT O (L'.map Prod.fst) e p ∧
      ∀ t, Dm e (p t).1 (p t).2 * Dm e (p t).1 (p t).2 = Dm e (p t).1 (p t).2 ∧
        (Dm e (p t).1 (p t).2)ᴴ = Dm e (p t).1 (p t).2 := by
  obtain ⟨hleft, hright, ⟨r, hr₀, htr⟩, -, hk₀, -, he, -⟩ := h
  exact chart_gram_active_selection_runs M xfer roots conj keep positive d lxfer hpc hper R O
    hleft hright hr₀ (fun x => (htr x).1) hletter L' hk₀ hL' he

end SymPlGH.Paper.Section15Steps
