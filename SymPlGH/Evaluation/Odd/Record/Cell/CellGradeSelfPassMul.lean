module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftAbsorb

/-!
# The passage of the grade code through its own word fixes its product (Lemma 15.17)

Lemma 15.17 (the bundle of a lifted maximal code is braided commutative), Lemma 15.17 (the
grade code is the twisted product of the codes of the two probes; the checking rule on the lifts).

* `RNatCell.gradeSortCode_selfPassMul'`: **the passage of the grade code of the cell through its own word fixes its
  product on the range**: the product of the code of each probe absorbs the self-crossing of its total-zero lift
  (`codeLift_selfAbsorb`), so `gradeSortCode_selfPassMul` applies.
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

/-- **The passage of the grade code of the cell through its own word fixes its product on the range** (Lemma 15.17). -/
theorem gradeSortCode_selfPassMul' (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    (Y.gradeSortCode Hd).SelfPassMul :=
  Y.gradeSortCode_selfPassMul Hd (Y.codeLift_selfAbsorb true) (Y.codeLift_selfAbsorb false)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
