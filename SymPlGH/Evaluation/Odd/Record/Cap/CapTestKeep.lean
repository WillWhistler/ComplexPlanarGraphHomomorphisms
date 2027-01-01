module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPairing
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpineDepth

@[expose] public section

attribute [local simp] Function.swap

/-!
# The state after the caps at the root and the trace of the two densities at the member

See Section 15.

For a flat tree state read on every letter followed by a cap system, at the root label `1` with the tree and the
cap system of top label `1`, the record state after the tree and the first `n` caps is the prefix of the cap system
after the tree state (`termX_spinePrefix_comp`). The readers fix the cut tree state (`treeSelects_readAll`), both maps
pass the component (`term_twistedLeft`), so the trace of the cut gram of the record state is the trace of the density
of the prefix times the density of the tree at the member (`trace_cut_gram`); when the component reads the gram, the
state survives at the root exactly when that trace is nonzero (`exists_rootStart_ne_zero_iff_trace`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A term of top label `1` passes the left multiplications.** -/
theorem pass_termOf_one {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (htop : R.topLabel e ℓ = 1) (z : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (Record.termOf R laws e ℓ) *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        atUnit (R.regAlgebra laws) (Record.termOf R laws e ℓ) := by
  have h := R.term_twistedLeft laws e ℓ z
  rw [htop, laws.slotAction_one, Matrix.one_mulVec, leftMulR_eq] at h
  exact h

include laws in
/-- A self-adjoint left multiplication on a word is self-adjoint. -/
theorem adj_leftMul_kron {z : R.Reg → L.K} (hzs : R.star z = z) (w : List (Fin R.letters)) :
    R.adj (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) := by
  rw [R.adj_kronecker, adj_leftMul' laws, hzs, R.adj_one]

include laws in
/-- An idempotent left multiplication on a word is idempotent. -/
theorem leftMul_kron_idem {z : R.Reg → L.K} (hzz : R.prod z z = z) (w : List (Fin R.letters)) :
    (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) := by
  rw [← Matrix.mul_kronecker_mul, leftMul_mul_leftMul laws, hzz, Matrix.one_mul]

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

omit V in
/-- The value at the unit of zero is zero. -/
theorem atUnit_zero' {u v : List (Fin R.letters)} :
    atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
  ext p q
  simp [atUnit]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
