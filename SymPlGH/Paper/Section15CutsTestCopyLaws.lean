module

public import SymPlGH.Paper.Section15CutsTestCutStrandCarried
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrandLaws

/-!
# Section 15.12, clause (T0) at the cell: the laws of the strand of the test at the words of all the shores

Lemma 15.16, Lemma 15.17. The strand of the test of a side, carried to the pair of the cell, satisfies the laws used
by the rule of the copies of its single-strand cable (`StrandCopyLaws`): its passages through tensor products are
cables, depend only on the realization words on the ranges, pass the cut caps of the pins up to the cut, are cut by
the test on both sides, are carried to the pair of the cell through the words of the wire, and are natural for every
map whose realization the lift `P_DD` of the shore of the side passes, the rule holding at the idempotent multiples of
the actual maps of the words (`testCutStrand_copyLaws`).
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option maxHeartbeats 1600000 in
/-- **The laws of the strand of the test of a side at the words of all the shores** (Lemmas 15.16 and 15.17). -/
theorem testCutStrand_copyLaws (b : Bool) :
    StrandCopyLaws Y (Y.twoLetterWord b) (Y.testStrandPass b) (Y.copyTestWord b)
      (copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)) (Y.copyTestCut b) (Y.copyTestPass b) := by
  unfold StrandCopyLaws
  exact ⟨fun U U' => Y.copyTestPass_tensor b U U', fun w w' h hl => Y.copyTestPass_rangeIn b w w' h hl,
    fun cs => Y.copyTestPass_pinState b cs, fun U => Y.copyTestPass_cut b U, fun U => Y.copyTestPass_cutIn b U,
    fun l => by kernel_exact Y.testGV_of_carried b (wireListWord Y l) (Y.carriedAt_testPass b l),
    fun A => WordNatural (Y.copyTestLift b).wordPassage A, fun hB t idem => Y.copyTestRule b hB t idem,
      fun f hf => Y.copyTestPass_natural b f hf⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
