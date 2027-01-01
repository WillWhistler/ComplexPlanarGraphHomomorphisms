module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmErased
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The symmetry of the crossings of the codes of a cell at the old data (Section 15)

Lemmas 15.16 and 15.17.

At the grade code and the code of the centre from the old naturality and two comparison codes, the frame readings of the
squares of the crossings with the ranges and the two-pair symmetry of every pair of the realized codes give the symmetry
of the crossings of the codes (`RNatCell.oldCodes_symm`); the frame readings come from the bridges of the codes to
anchored ranges of words of two lifts (`RNatCell.oldCodes_symm_of_bridges`).
At the grade code the realized code is the grade code on the word of its list, so its two-pair symmetry is
`gradeTwoPairSymm` (`RNatCell.oldGrade_twoPairSymm₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.XY

/-- **The symmetry of the crossings of the codes of a cell at the old data** (for Lemma 15.17), at a period above
`2`, for two comparison codes: from the frame readings of the squares of the crossings with the ranges and the two-pair
symmetry of every pair of the realized codes. -/
theorem oldCodes_symm (hper : 2 < period) (comp : Fin 2 → CellSortCode Y)
    (hrE : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (XY s).l) (XY t).range
      ((XY s).cutCab (WireTree.ofList (XY t).l)) ((XY s).cutCab (WireTree.ofList (XY t).l)))
    (hsym : ∀ s t, Y.TwoPairSymm₂ (XY s).proj (XY t).proj ((XY s).cutCab (WireTree.ofList (XY t).l))
      ((XY t).cutCab (WireTree.ofList (XY s).l))) :
    CrossSymmetric (Y.oldCodes hper comp) :=
  Y.cellCodes_symm_of_twoPairSymm₂ (Y.oldSortsLeft hper comp) (XY) hrE hsym

/-- **The symmetry of the crossings of the codes of a cell at the old data from the bridges of the codes**
(for Lemma 15.17): the bridges give the frame readings of the squares of the crossings with the ranges. -/
theorem oldCodes_symm_of_bridges (hper : 2 < period) (comp : Fin 2 → CellSortCode Y)
    (Bt : ∀ t, Y.CellSortBridge (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp t))
    (hsym : ∀ s t, Y.TwoPairSymm₂ (XY s).proj (XY t).proj ((XY s).cutCab (WireTree.ofList (XY t).l))
      ((XY t).cutCab (WireTree.ofList (XY s).l))) :
    CrossSymmetric (Y.oldCodes hper comp) :=
  Y.oldCodes_symm hper comp (fun s t => sortBridge_readings (Bt s) (Bt t) hper) hsym

end RNatCell

end SymPlGH.Evaluation.Odd.Record
