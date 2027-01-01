module

public import SymPlGH.Evaluation.Odd.Record.GapOuter

@[expose] public section

attribute [local simp] Function.swap

/-!
# A state put in the gap of another, at the members of a family

Theorem 15.20 (an operator `1_(T_1) (x) J (x) 1_(T_2)` on an interval; the density of a tree state is the product of
the block densities, ordered by the super flip), Lemmas 13.27, 15.16 and 15.17, Theorem 15.20 (the slot line of an
inserted state; the passage of a letter algebra past the range of the normalised compressed coupon
`u = h f / λ^{1/2}`; the transport of the supports), Lemma 15.24.

A state coupon `X` with label `g` inserted after `Wl` enters the compressed density after the insertion only
through its compressed form `X^ = P_j X`, `P_j` the projection onto `Um` at the member `j` reached at the gap
(lemma β, `outerProj_insertOp`, with `gapMap_comp_outer`). The slot line of `X^` carries an actual state `y` before
it to an actual state `ỹ` at the moved member, with the unit of `Um` in the gap (`StateTwistLawW`): the passage
of the letter algebras of `Wr` past the range of `X^`, the passage of the letter algebras of `Wl` along the slot
line, read in the fibre by the passage unitaries `W_g` on the sites of `Wl`. With the gap form of the
juxtaposition at the member `i` (`GapJuxtAt`: the state put in the gap acts at the member `j` reached at the gap and is
read in the fibre at `i`) this gives the state of the insertion (`gapJuxt_of_juxtGap`) and the physical half of the
insertion identity (`insertDensity_physW`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
