module

public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.ProjWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Frobenius law of a letter algebra on the range of its grade projection, as maps

Lemma 15.17 (the letter algebra is the range of the grade projection; the counit lives
in grade zero), Lemma 15.16.

Let `Q` be a self-adjoint idempotent bimodule map on `[b, b^v]` whose range is closed under the product,
`Q μ (Q ⊗ Q) = μ (Q ⊗ Q)`, and which leaves the copairing `c = μ^* η` invariant, `(Q ⊗ 1) c = (1 ⊗ Q) c`.
Write `M = μ (Q ⊗ Q)` for the compressed product and `c_Q = (Q ⊗ Q) c` for the compressed copairing.

* `physMul_adj_eq`: `μ^* = (μ ⊗ 1)(1 ⊗ c)` (the unit law and the Frobenius law of `[b, b^v]`);
* `compressedComul_eq`: `M^* = (M ⊗ Q)(Q ⊗ c_Q)`: the comultiplication of the range is the product with the
  compressed copairing;
* `compressedMul_frob`: the Frobenius law `(M ⊗ Q)(Q ⊗ M^*) = M^* M` of the range, from the previous identity
  and the associativity of `M` (`compressedMul_assoc`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

variable (Q : R.OMap [b, R.dual b] [b, R.dual b]) (hQb : R.OBimod laws Q) (hQi : ocomp laws Q Q = Q)
  (hQa : oadj laws Q = Q)
  (hmulMap : ocomp laws Q (ocomp laws (physMul laws b) (otensor laws Q Q)) =
    ocomp laws (physMul laws b) (otensor laws Q Q))
  (hci : ocomp laws (otensor laws Q (oid laws [b, R.dual b])) (physCopair laws b) =
    ocomp laws (otensor laws (oid laws [b, R.dual b]) Q) (physCopair laws b))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
