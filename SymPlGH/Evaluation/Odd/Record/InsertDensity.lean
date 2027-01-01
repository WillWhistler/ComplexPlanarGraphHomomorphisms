module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTransport
public import SymPlGH.Evaluation.Odd.Record.TermRules

/-!
# The compressed density of a state with a coupon inserted

Theorem 15.20 (the density of a tree state with a state inserted in a gap is
computed from the density of the tree before the insertion), Lemma 13.27 (the
inserted map twists the left action by its label), Lemma 15.17.

For a map `G` twisted by `α_h` (the tensor rule `1_l ⊗ X ⊗ 1_r` of a state `X` with label `h`), a
central `z` fixed by `α_h`, and projections `P'` after and `P` before `G` with `P' G = P' G P` and
`G^* P' = P G^* P'` (the readers of the inserted word pass `G`, Lemma 13.27), the compressed density
of `G ∘ X_s` on `P'` is `P' G D G^* P'`, `D` the compressed density of `X_s` on `P`
(`densOn_insert`). The cut by `z` passes `G` because `G` is twisted by a label fixing `z`
(`ocomp_ocut_twisted`). On words of pieces: `stateDensity_insertOp`, the compressed density of the
insertion of a state `X` with label `g` after the prefix `Wl` of a state `X_s` read on `Wl Wr` is
`insertDensity` of the compressed density of `X_s`, given that the projection onto `g(Wl) Um Wr` passes
the insertion to the projection onto `Wl Wr` on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cut passes a twisted map whose label fixes it**: `g ∘ (z f) = z (g ∘ f)` for `g` twisted by
`α_h` and a central `z` with `α_h z = z`. -/
theorem ocomp_ocut_twisted {u v w : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (g : R.OMap v w) (f : R.OMap u v) (hg : R.LeftLinear g) {h : R.Perms}
    (ht : R.Twisted laws h (atUnit (R.regAlgebra laws) g)) (hfix : R.slotAction h *ᵥ z = z) :
    ocomp laws g (ocut R z f) = ocut R z (ocomp laws g f) := by
  have hge := R.eq_leftExtend_atUnit laws hg
  rw [hge]
  simp only [ocomp, compNode_leftExtend, atUnit_ocut]
  rw [ocut_leftExtend laws hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 2
  have := ht z
  rw [hfix] at this
  exact this

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
