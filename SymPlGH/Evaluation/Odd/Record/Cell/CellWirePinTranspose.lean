module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinBlockTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin blocks of the dual wire are the transposes of those of the wire (Lemmas 15.17 and 15.23)

Lemmas 15.17 and 15.23.

The passage of the pins of the cell through `W` is that of the wire, the cable of the two outer codes through it
(`cellPairPassMat_letter_false`), and through `Wᵛ` that of the dual wire (`cellWvPinBlock_eq_Lv`). The dual of the
wire is the mate of the wire for both outer codes (`Lv_mate`) and the blocks of the two outer codes commute
(`outer_blocks_commute`), so the pin blocks of `Wᵛ` are the transposes of those of `W` with the pins exchanged:
`B^(Wᵛ)(t, s) = (B^W(s, t))ᵀ` (`RNatCell.cellWvPinBlock_eq_transpose`). This is the turn of the pair `Wᵛ W` on the cut
of the copied pin.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
