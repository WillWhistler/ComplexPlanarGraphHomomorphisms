module

public import SymPlGH.Evaluation.Odd.Record.ReaderPiecesCounts

/-!
# The end projections of a piece and the cuts under them (Lemma 15.17 (b), (d); Lemma 15.74)

The counts of a piece (`ReaderPieces.CountsAt`): its closure cut by a central element `z` from the left has the
trace `β tr (P z)`, and from the right `β tr (Q z)`, with central idempotents `P` and `Q`, its two end projections.

* `ocut_ne_zero_of_le_left`: for `β ≠ 0`, every nonzero central idempotent `e` under the left end projection `P`
  cuts the piece to a nonzero map, `e Y ≠ 0`;
* `rcut_ne_zero_of_le_right`: the same on the right, `Y k ≠ 0` for `k` under `Q`;
* `ReaderPieces.live_of_counts`: for the pieces of a reader family with the counts `CountsAt β`, `β ≠ 0`, both.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A nonzero idempotent matrix over the field of the datum has a nonzero trace. -/
theorem trace_ne_zero_of_idem_field {Y : Type} [Fintype Y] [DecidableEq Y] {z : Matrix Y Y L.K} (hz : z * z = z)
    (h0 : z ≠ 0) : z.trace ≠ 0 := by
  have : CharZero L.K := algebraRat.charZero L.K
  intro ht
  have he : IsIdempotentElem (Matrix.toLin' z) := by
    have h := congrArg Matrix.toLin' hz
    rw [Matrix.toLin'_mul] at h
    exact h
  have h := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he (by rw [Matrix.trace_toLin'_eq]; exact ht)
  exact h0 (by simpa using congrArg LinearMap.toMatrix' h)

include laws in
/-- The left multiplication by a nonzero central idempotent has a nonzero trace. -/
theorem trace_leftMul_ne_zero {e : R.Reg → L.K} (he : R.IsCentralIdem e) (h0 : e ≠ 0) :
    (R.leftMul e).trace ≠ 0 := by
  refine trace_ne_zero_of_idem_field ?_ ?_
  · rw [leftMul_mul_leftMul laws, he.2]
  · intro h
    apply h0
    rw [← leftMul_mulVec_unit laws e, h, Matrix.zero_mulVec]

theorem atUnit_zero' {u v : List (Fin R.letters)} : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
  ext p q
  simp [atUnit]

/-- **A cut under the left end projection does not kill the piece**: if the closure of `f` cut by every central
`z` from the left has the trace `β tr (P z)`, `β ≠ 0`, then `e f ≠ 0` for every nonzero central idempotent
`e = P e`. -/
theorem ocut_ne_zero_of_le_left {u : List (Fin R.letters)} (f : R.OMap u u) {β : L.K} (hβ : β ≠ 0)
    {P : R.Reg → L.K}
    (hP : ∀ z, R.IsCentral z → Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z f)) =
      β * Matrix.trace (R.leftMul P * R.leftMul z))
    {e : R.Reg → L.K} (he : R.IsCentralIdem e) (he0 : e ≠ 0) (hle : R.prod P e = e) : ocut R e f ≠ 0 := by
  intro h
  have h1 := hP e he.1
  rw [h, atUnit_zero' laws, Matrix.trace_zero, leftMul_mul_leftMul laws, hle] at h1
  exact mul_ne_zero hβ (trace_leftMul_ne_zero laws he he0) h1.symm

/-- **A cut under the right end projection does not kill the piece.** -/
theorem rcut_ne_zero_of_le_right {u : List (Fin R.letters)} (f : R.OMap u u) {β : L.K} (hβ : β ≠ 0)
    {Q : R.Reg → L.K}
    (hQ : ∀ z, R.IsCentral z → Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws z f)) =
      β * Matrix.trace (R.leftMul Q * R.leftMul z))
    {k : R.Reg → L.K} (hk : R.IsCentralIdem k) (hk0 : k ≠ 0) (hle : R.prod Q k = k) : rcut laws k f ≠ 0 := by
  intro h
  have h1 := hQ k hk.1
  rw [h, atUnit_zero' laws, Matrix.trace_zero, leftMul_mul_leftMul laws, hle] at h1
  exact mul_ne_zero hβ (trace_leftMul_ne_zero laws hk hk0) h1.symm

/-- **The pieces of a reader family with nonzero counts are live under their end projections** (Lemma 15.17 (b),
(d)): for the counts `CountsAt β`, `β ≠ 0`, every piece has end projections `P`, `Q`, central idempotents, such
that every nonzero central idempotent under `P` cuts it from the left to a nonzero map and every nonzero central
idempotent under `Q` cuts it from the right to a nonzero map. -/
theorem ReaderPieces.live_of_counts {Pcs : R.ReaderPieces laws} {β : L.K} (hβ : β ≠ 0) (hc : Pcs.CountsAt β)
    (a : Fin R.letters) (p : Pcs.Pc a) :
    ∃ P Q : R.Reg → L.K, R.IsCentralIdem P ∧ R.IsCentralIdem Q ∧
      (∀ e, R.IsCentralIdem e → e ≠ 0 → R.prod P e = e → ocut R e (Pcs.omap a p) ≠ 0) ∧
      (∀ k, R.IsCentralIdem k → k ≠ 0 → R.prod Q k = k → rcut laws k (Pcs.omap a p) ≠ 0) := by
  obtain ⟨⟨P, hP, hPt⟩, ⟨Q, hQ, hQt⟩⟩ := hc a p
  exact ⟨P, Q, hP, hQ, fun e he he0 hle => ocut_ne_zero_of_le_left laws _ hβ hPt he he0 hle,
    fun k hk hk0 hle => rcut_ne_zero_of_le_right laws _ hβ hQt hk hk0 hle⟩

end SymPlGH.Paper.Section15Steps
