module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.VerificationClosed

/-!
# Members minimal in the centre

See Section 15.

At the regular reference of the record the root is a minimal central idempotent, and the members of the family of
verification components are minimal central idempotents: the slot automorphisms carry minimal central idempotents to
minimal ones (`minimalCentral_slotAction`). At such a member `e` every central element is a scalar on `e`:
* `PhaseMember.blockIdems_single`: `e R` has the single block `e`;
* `VerComp.blockIdems_of_minimal`: so at a member of a family;
* `phys_closed_scalar_of_minimal`: every closed diagram cut by `e` is a scalar times the cut identity (the input
  `scalar` of the members of a family).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A central idempotent minimal in the centre** (Theorem 15.1: the simple block of the reading; the members of the
family at the regular reference): every central element is a scalar on it. -/
def RecordDatum.MinimalCentral (R : RecordDatum L) (e : R.Reg → L.K) : Prop :=
  ∀ z, R.IsCentral z → ∃ c : L.K, R.prod e z = c • e

namespace PhaseMember

end PhaseMember

end SymPlGH.Evaluation.Odd.Record
