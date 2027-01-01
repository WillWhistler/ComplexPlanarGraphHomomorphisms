module

public import SymPlGH.Paper.Section15CutsTestCutStrand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand

/-!
# Section 15.12, clause (T0) at the cell: the test of a side as a cut strand of the cell

Lemma 15.16, clause (T0) of Theorem 15.20. The test of a side `b`, the total-zero pair `P_DD` on the square of the
probe of the side, is a cut strand of the cell (`testCutStrand`): the word is the square of the probe, the cut is
`P_DD`, the passages are the strand of the test through every word (`testStrandPass`), and the carried passages are
the strand of the total-zero lift of the shore of the side through every word of all the shores (`copyTestPass`).
Through the word of a list of letters of the wire the passage is the cable of the cut passages of the square of the
probe (`testCutStrand_pass_wireList`).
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

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.RY

/-- **The test of a side as a cut strand of the cell** (clause (T0)): the square of the probe of the side, cut by
`P_DD`, with the strand of the test through every word over the alphabet of the cell and the strand of the lift of
the shore of the side through every word of all the shores. -/
def testCutStrand (b : Bool) : CellCutStrand Y where
  obj := Y.twoLetterWord b
  cut := Y.twoLetterPartHom b
  cut_actual := Y.twoLetterPartHom_actual b
  cut_idem := Y.twoLetterPartHom_idem b
  cut_adj := Y.twoLetterPartHom_adj b
  pass := Y.testStrandPass b
  pass_actual := Y.testStrandPass_actual b
  cut_pass V := by
    rw [← MonoidalCategory.tensorHom_id]
    exact Y.testStrandPass_cut_left b V
  copyObj := Y.copyTestWord b
  copyCoords := copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)
  copyPass := Y.copyTestPass b

/-- **The passage of the test through the word of a list of letters of the wire is the cable of the cut passages of
the square of the probe** (clause (T0)). -/
theorem testCutStrand_pass_wireList (b : Bool) (l : List Bool) :
    (Y.testCutStrand b).pass (wireListWord Y l) =
      cutCab Y (Y.twoLetterPartHom b) (Y.testPassMap b) (WireTree.ofList l) :=
  Y.testStrandPass_wireList b l

end RNatCell

end SymPlGH.Evaluation.Odd.Record
