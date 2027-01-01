module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action in the middle of the pair read at the cell, on the coordinates of an opened word (Lemma 15.17)

Lemma 15.17 (the reading at a pair of outer points).

At the cell of a support pair (`RNatCell`), a map `θ : U ⟶ W` of words over the alphabet of the cell whose source is
the word of a code beside the pair `Wᵛ W` and whose target is the pair is read at every pair of outer points
(`pairReadAll`). With the coordinates of the base word of the source as those of an opened word `w` beside the pair
and the coordinates of the base word of the target as those of the pair, its slice at a coordinate `(t, x)` of the
opened word is the action of the coordinate in the middle of the pair at the point `t` (`RNatCell.midActRead`): the
input `Act` of the action of a comparison code on the pair (`openedPointAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.CBaseY

set_option hygiene false in
/-- **The action in the middle of the pair read at the cell, on the coordinates of an opened word**: the slice of the
reading at the pairs of outer points of a map from a word beside the pair to the pair, at a point `t` and a coordinate
`x` of the opened word `w`, through the identifications `eU`, `eW` of the coordinates of the base words. -/
def midActRead {w : List (Fin (Charged.dLetters period))} {U W : Detectors.Alpha.AWords (LObjY)} (θ : U ⟶ W)
    (eU : Fine.wordTy (YB) ((CBaseY) U) ≃
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) w × (Fin q × (Fin q × Unit)))
    (eW : Fine.wordTy (YB) ((CBaseY) W) ≃ Fin q × (Fin q × Unit)) :
    openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun x y' y => pairReadAll Y θ (x.1, eW.symm y') (x.1, eU.symm (x.2, y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
