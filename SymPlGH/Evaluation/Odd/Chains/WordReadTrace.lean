module

public import SymPlGH.Evaluation.Odd.Chains.WordCoordReading
public import SymPlGH.Evaluation.Odd.Chains.PaddedFreeTrace
public import SymPlGH.Evaluation.Odd.Detectors.PadReadTrace

/-!
# The flat trace of a map of words read by free padding presentations (Lemma 15.16 and Section 15)

Lemma 15.16 and Section 15 (the pads are free).

For the coordinate reading of words in bimodules (`wordCoordReading`, maps read by their flat matrices) and padding
presentations whose two pads are free on the inner sides (ranks `a`, `b`), a map `φ` read as `Φ` has flat trace
`Tr Φ · N / (a b)`, `N` the dimension of the padded unit (`BimCat.trace_of_readsL₂_free`, stated without division).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Detectors MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {L : Type} {read : L → BimCat F}

/-- **The flat trace of a map of words read by free padding presentations**: `b a Tr(mat φ) = Tr Φ · N`. -/
theorem trace_of_readsL₂_free {M H X : ReadWords.Words read}
    (Pr : PaddingPresentations (wordCoordReading read) M H X) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (h : Detectors.PaddingPresentations.ReadsL₂ Pr Pr φ Φ) {a b : ℂ}
    (hM : ∀ x, ((SymPlGH.Decision.Spaces.Words.real read M).bim.right (op x)).trace = a * F.τ x)
    (hH : ∀ x, ((SymPlGH.Decision.Spaces.Words.real read H).bim.left x).trace = b * F.τ x) :
    b * (a * (mat φ.hom).trace) =
      (Coord.mat Φ).trace * (Fintype.card ((wordCoordReading read).obj ((M ⊗ 𝟙_ _) ⊗ H)).ι : ℂ) := by
  have e := PaddingPresentations.trace_padded_of_readsL₂ Pr h (𝟙_ _)
  have e2 := trace_padded_free (SymPlGH.Decision.Spaces.Words.real read M)
    (SymPlGH.Decision.Spaces.Words.real read H) φ.hom hM hH
  exact e2.symm.trans e

end SymPlGH.Evaluation.Odd.Chains.BimCat
