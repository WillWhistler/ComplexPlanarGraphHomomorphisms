module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddle
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the coordinates of the word of two host letters on the pair (Lemma 15.17)

Lemma 15.17 (the action of Lemma 15.17 of the point lambda of the opened J; Lemma 15.17 puts
the c copy on the c summand of the middle), Lemma 15.17 (act in the middle).

The coordinates of the letters of charge `±1` of a word `l₀ l l₁` are those of the three parts (`keptCoord3`), and
those of `l₀ l₁` those of the two parts (`keptCoord2`). The reading of the action in the middle of the pair `jMid` at
the opened words, at a pin `p` of both openings, gives for every coordinate `v` of the word of two host letters an
action `G_v` on the coordinates `(y, z)` of the pair `W Wᵛ`, scaled by a field value `κ` (`jMidG`), with
algebraic entries (`jMidG_algebraic`);
`jMidGOn` reads it on the coordinates of any word equal to the letters of charge `±1` of the word of two host
letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator

section Coords

variable (q period : ℕ) [NeZero period]

/-- **The coordinates of the letters of charge `±1` of a word of two parts.** -/
def keptCoord2 (l₀ l₁ : List Bool) :
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (l₀ ++ l₁)) ≃
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₀) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₁) :=
  (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) (wireKept_append period l₀ l₁))).trans
    (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) _ _)

/-- **The coordinates of the letters of charge `±1` of a word of three parts.** -/
def keptCoord3 (l₀ l l₁ : List Bool) :
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (l₀ ++ l ++ l₁)) ≃
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₀) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₁) :=
  (keptCoord2 q period (l₀ ++ l) l₁).trans (Equiv.prodCongr (keptCoord2 q period l₀ l) (Equiv.refl _))

end Coords

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AlphY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
