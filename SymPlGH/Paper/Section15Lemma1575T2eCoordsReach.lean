module

public import SymPlGH.Paper.Section15PiecesChartStringRun

/-!
# Lemma 15.75 (T2e): the cut reached along a run

* `stringReach_of_runs`: along a string running from a minimal realisable projection `k₀`, every numbered cut under
  `k₀` reaches a cut, letter by letter (Lemma 15.74 (T1)).

Paper: Lemma 15.74 (T1); Lemma 15.75 (T2e).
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

/-- **Lemma 15.74 (T1) along a run**: every numbered cut `e` under the minimal realisable projection `k₀` reaches, along
a string running from `k₀`, a numbered cut under the projection reached at its end. -/
theorem stringReach_of_runs (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e : Fin k → ℂ}, MinR k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR k₀ (L.map fun p => (GG p.1, p.2)) →
      CutUnder O k₀ e →
      ∃ f, (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc R O) e (L.map fun p => (GG p.1, p.2)) f
  | [], _, e, _, _, _ => ⟨e, rfl⟩
  | (x, k₁) :: L, k₀, e, hk₀, ⟨hrun, hne, hk₁, hL⟩, he => by
    have hL' := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
    have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
    have hLr := leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
    have hRr := rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x
    have hin {z : Fin k → ℂ} (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :=
      realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
        ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
    have hnext := (lemma_15_74_piece_printed_of M xfer roots conj keep positive d lxfer hpc hper R O x
      hL' hR hLr hRr (hleft x) (hright x)
      (fun z z' hz hz' hzz hzs h => carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x
        hR (hin hRr) hz hz' hzz hzs h)
      (fun z z' hz hz' hzz hzs h => carry_left_printed M xfer roots conj keep positive d lxfer hpc R O x
        hL' (hin hLr) hz hz' hzz hzs h)
      hk₀ hk₁ hrun hne).1
    obtain ⟨e₁, ⟨he₁, heq, hne₁⟩, -⟩ := hnext e he
    have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
    obtain ⟨f, hf⟩ := stringReach_of_runs O hleft hright L hk₁ hL he₁
    exact ⟨f, e₁, (hcut _ _).2 he₁, heq, hne₁, hf⟩

end SymPlGH.Paper.Section15Steps
