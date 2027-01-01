module

public import SymPlGH.Evaluation.Odd.Record.ParityBlocks
public import SymPlGH.Evaluation.Odd.Record.BendingDensityVertex
public import SymPlGH.Evaluation.Odd.Record.ParityCapStep
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
/-!
# The parities of the compressed coupons from the block states

See Section 15.

The parity with which the slot line of an inserted compressed state passes the outputs before it is the degree of
the block of its coupon at the component reached at its gap and the fresh keys (`freshParity`), in the parities of
the member at that component. An actual state acting as the compressed coupon at a
member is a multiple of the block state there: both act as the same density, and the action of actual states is
faithful (`actFaithful`, from the snake and the isometry of the crossing). So the diagonal coordinates of its
spinor vanish off the support of the block, and the block is homogeneous.

* `act_injective_member`: an actual state acting as zero at a member of a family is zero;
* `coupParity_of_block`: a state acting as `c` times the block state has the parity of the block;
* `parityLaw_of_blocks`, `capParityLaw_of_blocks`: the parity laws at `freshParity K`, `capFreshParity Kc`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix WordSiteIdx sgn)
open RecordDatum

namespace VerificationData
open VerShared (ofRowCol)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The degree of a block keyed at a member** in the parities of the member (Theorem 15.20: the block spinors keyed
at a member are homogeneous in its parities). -/
def blockDegreeAt (Fam : VerFamily V.toLetters) (i : Fam.ι) (b : Fin V.blockCount)
    (hb : V.toLetters.KeyedAt (Fam.F i).comp b) : ZMod 2 :=
  Classical.choose ((Fam.F i).blocks_homogeneous b hb)

/-- **The parities of the cap coupons**: the degree of the cap block at the component reached at the gap and the
fresh keys, in the parities of the member at that component. -/
def capFreshParity (Fam : VerFamily V.toLetters) (Kc : V.CapKeyTableP) : V.CapParityTable := fun k lab z o => by
  classical
  exact if h : ∃ i, (Fam.F i).comp = z.1 ∧
      V.toLetters.KeyedAt (Fam.F i).comp (Kc k lab z fun j => (o j).map fun p => (p, 1, 0)) then
    V.blockDegreeAt Fam h.choose _ h.choose_spec.2 else 0

end VerificationData

end SymPlGH.Evaluation.Odd.Record
