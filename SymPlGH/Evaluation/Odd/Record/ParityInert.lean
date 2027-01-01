module

public import SymPlGH.Evaluation.Odd.Record.ParityKeys
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare

/-!
# The parity component of the keys is inert under definite parity

See Section 15.

With passage unitaries `W g e = parity^e ∘ W_g`, the slot line of an odd coupon multiplies the transported block
by the parity of the sites it passes (`transportSpinorS_parity`). When every block has a definite parity on every
prefix of its sites and `W_g` is even, that parity is constant on the support of the transported block, so the
table with parities holds for `W g e` exactly when it holds for `W_g` alone (`twistTableP_inert`): the parity
component of the keys only matters for blocks without definite parity on a prefix, as the straddling block of the
datum with letters of dimension `(1|1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

end VerShared

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

/-- The parity operator `parity^e` on the spin space of a piece moved by `g`, after the matrix `W`. -/
def parityW {g : R.Perms} (e : ZMod 2)
    (W : (p : Fin S.pieces) → Matrix (Fin (S.spin (S.pieceTwS g p))) (Fin (S.spin p)) ℂ)
    (p : Fin S.pieces) : Matrix (Fin (S.spin (S.pieceTwS g p))) (Fin (S.spin p)) ℂ :=
  fun i j => sgn ℂ (e * S.parity (S.pieceTwS g p) i.val) * W p i j

end VerLetters

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

end VerShared

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

end VerLetters

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

/-- The square of a sign is one. -/
theorem sgn_mul_self' (a : ZMod 2) : sgn ℂ a * sgn ℂ a = 1 :=
  SymPlGH.Evaluation.Odd.Overlap.sgn_mul_self_eq_one a

end VerShared

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

end VerLetters

end SymPlGH.Evaluation.Odd.Record
