module

public import SymPlGH.Paper.Section15PiecesChartStringReady

/-!
# Successive cuts for the range of a string chart

For every running list, choose the cut after its first piece by Lemma
15.74. Minimality places the two cuts below the end projections of that
piece. The resulting cut under the next minimal projection is the input
for the remaining list.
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

private theorem chart_string_ready_step (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (x : Cs.X pieceSort) {k₀ k₁ e : Fin k → ℂ} (hk₀ : MinR k₀) (hk₁ : MinR k₁)
    (hrun : leftCut M xfer roots conj keep positive d lxfer hpc R k₀ (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x))
    (hne : rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x) ≠ 0)
    (he : CutUnder O k₀ e) :
    (∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (GG x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG x) a = T) ∧
    ∃ e₁, CutUnder O k₁ e₁ ∧ OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁ := by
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
  have hkR := minimalRealisable_le_rightEnd M xfer roots conj keep positive d lxfer hpc hper R
    hR hRr hk₁ hne
  have laws := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have heL := CutAlgebra.isCCut_of_le laws ((hcut _ _).2 he) hkL
  have heR := CutAlgebra.isCCut_of_le laws ((hcut _ _).2 he₁) hkR
  exact ⟨hon x e ((hcut _ _).1 heL) (heq.trans_ne hne₁), e₁, he₁,
    ⟨he₁.1.1, he₁.2.2.1, he₁.2.1⟩, heR.2.1, heq⟩

private theorem chart_string_ready_runs (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e : Fin k → ℂ},
      MinR k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀
        (L.map fun p => (GG p.1, p.2)) →
      CutUnder O k₀ e → ChartStringReady M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) e
  | [], _, _, _, _, _ => trivial
  | (x, k₁) :: L, k₀, e, hk₀, ⟨hrun, hne, hk₁, hL⟩, he => by
    obtain ⟨ho, e₁, he₁, hletter⟩ := chart_string_ready_step M xfer roots conj keep positive d lxfer hpc hper R
      O hleft hright hon x hk₀ hk₁ hrun hne he
    exact ⟨ho, e₁, hletter, chart_string_ready_runs O hleft hright hon L hk₁ hL he₁⟩

/-- The setting of Lemma 15.75 provides the range inputs at every string
running from the given initial projection, independently of its endpoint. -/
theorem chart_string_ready (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) :
    ChartStringReady M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) e := by
  obtain ⟨hleft, hright, -, hon, hk₀, -, he, -⟩ := h
  exact chart_string_ready_runs M xfer roots conj keep positive d lxfer hpc hper R O
    hleft hright hon L' hk₀ hL' he

end SymPlGH.Paper.Section15Steps
