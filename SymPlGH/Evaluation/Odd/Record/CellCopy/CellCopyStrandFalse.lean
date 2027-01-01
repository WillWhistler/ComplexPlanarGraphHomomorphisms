module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIdsPair
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandChain
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the strand of the lift `false` of the cell at the pair of the cell, through a letter of the wire
and through the empty word (Lemmas 15.17 and 15.16)

Lemma 15.17 (the transported `X^c`; at the pair of the cell it is `X`), Lemma 15.16 (the strand of a
lift passes a word as the cable of its passages through the letters).

At the pair of the cell the letters of all the shores at the slots of the cell are realized as the letters of the
cell, so the passage of the strand of the lift `false` of the cell through a letter of the wire, or through the empty
word, is carried to the passage of the strand of the cell:

* `carriedAt_pair₀_strandPass_false_wire`: through the letters `W` and `Wᵛ`;
* `carriedAt_pair₀_strandPass_false_nil`: through the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY

without_info_trees
set_option hygiene false in
local macro "UcY[" c:term ", " U:term "]" : term => `(copyWordAt Y $c $U)
without_info_trees
open scoped Notation.LiftsY

without_info_trees
open scoped Notation.URealY

without_info_trees
open scoped Notation.FixY

without_info_trees
open scoped Notation.HutY

without_info_trees
open scoped Notation.StrandY

without_info_trees
/-- The passage of the strand of the lift `false` of the cell through the letter `W` is carried to the pair of the
cell. -/
theorem carriedAt_pair₀_strandPass_false_wire_false :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireLetterWord Y false))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y false]) :=
  SymPlGH.Evaluation.Odd.Record.RNatCell.carriedAt_pair₀_strandWireChain_false_false Y

without_info_trees
/-- The passage of the strand of the lift `false` of the cell through the letter `Wᵛ` is carried to the pair of the
cell. -/
theorem carriedAt_pair₀_strandPass_false_wire_true :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireLetterWord Y true))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y true]) :=
  SymPlGH.Evaluation.Odd.Record.RNatCell.carriedAt_pair₀_strandWireChain_false_true Y

without_info_trees
/-- **The passage of the strand of the lift `false` of the cell through a letter of the wire is carried to the pair of
the cell.** -/
theorem carriedAt_pair₀_strandPass_false_wire (b : Bool) :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireLetterWord Y b))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireLetterWord Y b]) := by
  cases b
  · exact carriedAt_pair₀_strandPass_false_wire_false Y
  · exact carriedAt_pair₀_strandPass_false_wire_true Y

without_info_trees
/-- **The passage of the strand of the lift `false` of the cell through the empty word is carried to the pair of the
cell.** -/
theorem carriedAt_pair₀_strandPass_false_nil :
    CarriedAt Y (cellPair₀ Y) ((StrandY false).pass (wireListWord Y []))
      (copyStrandPassF Y false UcY[cellPair₀ Y, wireListWord Y []]) :=
  (carriedAt_pair₀_iff Y _ _).mpr (by kernel_refl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
