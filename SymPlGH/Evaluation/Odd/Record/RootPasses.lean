module

public import SymPlGH.Evaluation.Odd.Record.VerificationClosed

/-!
# The root passes the ranges of the letter algebras

Lemma 15.17 (a projection of the unit `R` is available when it is an actual
`R`-bimodule projection; these are central in `R`, closed under products and finitely many; the
available components passing the neutral ranges of the reading are used; at a member
of the reading the equality of the central cuts holds on the initial neutral ranges by the lift identities; the root
`h` is a minimal nonzero available projection).

The identity diagram of the empty word, cut by the root `h`, is `ocut h (oid [])`; read at the unit as a matrix on
`R` it is the left multiplication by `h` (`toReg_atUnit_ocut_oid_nil`). So once the closed diagrams cut by the root
pass the ranges of the letter algebras, so does the root itself (`rootPasses_of_closed`): the passing of the root is
the passing of the closed diagram `id []`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The cut of the identity of the empty word, read at the unit as a matrix on `R`, is the left multiplication. -/
theorem toReg_atUnit_ocut_oid_nil (z : R.Reg → L.K) :
    toReg (atUnit (R.regAlgebra laws) (ocut R z (oid laws []))) = R.leftMul z := by
  rw [atUnit_ocut, oid_eq_leftExtend, atUnit_leftExtend, Matrix.mul_one]
  exact submatrix_kron_unique () (R.leftMul z)

variable {laws}

end SymPlGH.Evaluation.Odd.Record
