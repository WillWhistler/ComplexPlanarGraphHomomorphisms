module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cut nested cups and the supports of the copies of the centre (Section 15)

See Section 15.

The nested cup of a letter `a` (`nestedCupOf`: the cup of `aᵛ` inside the cup of `a`) and its two letters `a` cut on
their right by a map `p` of the empty word (`blockCutOf`) are carried by a slot twist to the same nested cup cut by the
twist of `p` (`otwist_cutNestedCups`), the uncut nested cup being fixed by every slot twist.

The unit of a host pairs with a copy of its centre to the block dimension times the support of the copy (`c_norm`).
So when a self-adjoint central element `h` fixes the unit, it fixes the support of every copy:
`h s = s` (`CopyCutData.prod_support_of_cut`); a cut by an element below the support then absorbs the cut by `h`
(`ocut_ocut_of_prod`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace CopyCutData

variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : R.OMap [] w} {s : R.Reg → L.K}

end CopyCutData

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
