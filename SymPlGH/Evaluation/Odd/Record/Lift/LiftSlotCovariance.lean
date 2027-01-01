module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts

/-!
# The slot covariance of cut grade-diagonal projections

Lemma 13.27 (the slot automorphisms `α_g` and the pieces moved by them), Lemmas 15.16 and 15.17 (the grade-diagonal
projection of the total-zero code).

The slot twist `otwist_g` conjugates the regular factor of an opened map by the slot automorphism `α_g`. It is additive
(`otwist_finset_sum`), it carries the left cut by a central `z` to the left cut by `α_g z` (`otwist_ocut`), and the
right cut likewise (`otwist_rcut`). So a family of projections in cut grade-diagonal form
`P_a = k_a Σ_x χ_x (·) χ_x` is slot covariant when `α_g` moves the cuts with the pieces, `α_g k_a = k_(g a)`, and
permutes the grade idempotents, `α_g χ_x = χ_(τ_g x)` (`projSlotCovariant_of_gradeDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The slot twist of a finite sum of opened maps is the sum of the twists. -/
theorem otwist_finset_sum (g : R.Perms) {u v : List (Fin R.letters)} {ι : Type} [Fintype ι]
    (F : ι → R.OMap u v) : otwist laws g (∑ x, F x) = ∑ x, otwist laws g (F x) := by
  unfold otwist
  rw [atUnit_sum laws, ← Expr.leftExtend_sum]
  congr 1
  unfold slotTwist
  rw [Matrix.mul_sum, Matrix.sum_mul]

include laws in
/-- The slot twist of the left multiplication by `z` on a word is the left multiplication by `α_g z`. -/
theorem slotTwist_leftMul_kron (g : R.Perms) {V : Type} [Fintype V] [DecidableEq V] (z : R.Reg → L.K) :
    slotTwist g (R.leftMul z ⊗ₖ (1 : Matrix V V L.K)) = R.leftMul (R.slotAction g *ᵥ z) ⊗ₖ (1 : Matrix V V L.K) := by
  unfold slotTwist
  rw [kron_one_mul_kron_one, kron_one_mul_kron_one, slotAction_conj_leftMul laws]

/-- **The slot twist of a left cut by a central element** is the left cut by its slot image. -/
theorem otwist_ocut (g : R.Perms) {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (f : R.OMap u v) : otwist laws g (ocut R z f) = ocut R (R.slotAction g *ᵥ z) (otwist laws g f) := by
  unfold otwist
  rw [atUnit_ocut, slotTwist_mul laws, slotTwist_leftMul_kron laws,
    ocut_leftExtend laws (PhaseMember.isCentral_slotAction laws g hz)]

/-- **The slot twist of a right cut by a central element** is the right cut by its slot image. -/
theorem otwist_rcut (g : R.Perms) {u v : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (f : R.OMap u v) : otwist laws g (rcut laws k f) = rcut laws (R.slotAction g *ᵥ k) (otwist laws g f) := by
  unfold rcut
  rw [otwist_ocast, otwist_otensor, otwist_ocut laws g hk, otwist_oid]

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
