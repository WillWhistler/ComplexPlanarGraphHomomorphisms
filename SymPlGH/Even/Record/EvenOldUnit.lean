module

public import SymPlGH.Even.Record.EvenOldLaws

/-!
# The unit of the regular range is nonzero

See Section 13. On a nonzero regular range (`0 < k`) the compressed unit `ιᴴ 1` is nonzero,
by the unit law of the regular range (`compUnit_ne_zero`); so the even record datum on the old letters
has a root and reading at a minimal central idempotent with no further hypothesis
(`exists_evenLaws_old_of_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The compressed unit is nonzero** on a nonzero regular range: the unit of the resolved frame. -/
theorem compUnit_ne_zero (hk : 0 < k) : R.ιᴴ *ᵥ F.frameUnit sort ≠ 0 :=
  R.resolvedFrame.unit_ne_zero hk

end SymPlGH.Even.Record
