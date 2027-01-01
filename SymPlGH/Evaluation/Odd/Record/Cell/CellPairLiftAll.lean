module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossings of the lift words of all the codes of the cell (Lemma 15.17)

See Lemma 15.17.

The double crossings of the lift words of every pair of codes at the sorts of the cell (`pairLiftCore_cellSorts`)
from those among the grade code and the code of the centre, and the passage of the double crossings with the grade code
to the comparison codes in either place (Lemma 15.17: the comparison code is the grade code carried along the inverse
middle crossing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY Notation.UC Notation.WC

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)

/-- **The double crossings of the lift words of all the codes at the sorts of the cell** (Lemma 15.17): from those
among the grade code and the code of the centre, and the passage of the double crossings with the grade code, on
either side, to the comparison codes. -/
theorem pairLiftCore_cellSorts (L : ∀ t, Y.CellLiftData (Y.cellSorts Hg Hz comp t))
    (gg : Y.PairLiftCore (L .grade) (L .grade)) (gz : Y.PairLiftCore (L .grade) (L .centre))
    (zg : Y.PairLiftCore (L .centre) (L .grade)) (zz : Y.PairLiftCore (L .centre) (L .centre))
    (jl : ∀ j s, Y.PairLiftCore (L .grade) (L s) → Y.PairLiftCore (L (.comp j)) (L s))
    (jr : ∀ j t, Y.PairLiftCore (L t) (L .grade) → Y.PairLiftCore (L t) (L (.comp j))) :
    ∀ s t, Y.PairLiftCore (L s) (L t) := by
  have toGrade : ∀ s, Y.PairLiftCore (L s) (L .grade) := fun s =>
    match s with
    | .grade => gg
    | .centre => zg
    | .comp j => jl j .grade gg
  intro s t
  match t with
  | .grade => exact toGrade s
  | .centre =>
    match s with
    | .grade => exact gz
    | .centre => exact zz
    | .comp j => exact jl j .centre gz
  | .comp i => exact jr i s (toGrade s)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
