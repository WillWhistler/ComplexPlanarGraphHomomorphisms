module

public import SymPlGH.Evaluation.Odd.Record.GapJuxtGeneral
public import SymPlGH.Evaluation.Odd.Record.ParityBlocks

/-!
# The slot line of an inserted state, with the parity of its compressed coupon

See Section 15.

The passage unitaries of the slot line of an inserted state depend on its label `g` and on the parity `e` of its
compressed coupon (`CoupParity`, the parity of the spinor of the compressed density of the coupon at the member reached
at the gap): `W g e`, at a verifying component `parity^e ∘ W g`. `StateTwistLawWP` is `StateTwistLawW` with the state
`ỹ` chosen for the parity `e`, and the intertwining asked only of coupons whose compressed density has a spinor of
parity `e`; `insertDensity_physWP` is the physical half of the insertion identity in this form, the inserted state
put in the gap at the member of the insertion (`GapJuxtAt`).
-/

@[expose] public section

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

omit V in
/-- **The passage unitaries on the sites of a prefix, as a matrix**: the matrix of `transportSpinor`, its column at
`t` the transport of the basis vector `t`. -/
def transportMat {V : VerificationData R laws} {g : R.Perms}
    (W : (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw g p))) (Fin (V.spin p)) ℂ) (Wl Wr : List (Fin V.pieces)) :
    Matrix (WordIdx V.spin (Wl.map (V.pieceTw g) ++ Wr)) (WordIdx V.spin (Wl ++ Wr)) ℂ :=
  fun s t => transportSpinor W Wl Wr (fun t' => if t' = t then 1 else 0) s

end VerificationData

end SymPlGH.Evaluation.Odd.Record
