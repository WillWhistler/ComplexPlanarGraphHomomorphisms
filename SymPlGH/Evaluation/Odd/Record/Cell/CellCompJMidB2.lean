module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTieJ
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the middle crossing of the comparison code (Section 15)

Lemmas 15.16 and 15.17
(`J` is included in the pair of host letters by the inverse of the middle crossing).

The inverse middle crossing `(P_R P_R)(P_L P_L) → (P_R P_L)(P_R P_L)` (`jSquaresCrossAdj`) carries the unit of the
squares of the probes to the unscaled unit `ι ⊗ ι` of the comparison code; both states factor and `ι ⊗ ι` has a nonzero
Gram. So the lifts of the cell carry the slot-conjugate classes of its realization at the pair
(`conjLift_jSquaresCross`): every slot conjugate of the realized inverse middle crossing is natural for every lift of the
cell.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY

/-- **The inverse middle crossing** from the word of the squares of the probes to the word of two host letters, as a
map of words. -/
abbrev jSquaresCrossAdj : Y.gradeWord ⟶ Y.jWord := InducedCategory.homMk Y.jMidAdj

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
