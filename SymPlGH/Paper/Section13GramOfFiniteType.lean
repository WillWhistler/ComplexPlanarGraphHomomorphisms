module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# The projection lemma for `B*B` and `BB*` (after Lemma 13.1)

If the powers of `B*B` lie on finitely many lines, then `B*B = cP` and `BB* = cP'` for a number
`c ≥ 0` and projections `P` and `P'`. The map `B` may be zero (then `c = 0`).
-/

@[expose] public section

namespace SymPlGH.Paper

open Matrix SymPlGH.Evaluation.Frames

/-- The projection lemma (Lemma 13.1) for `B*B` and `BB*`. -/
theorem gram_rule_of_finitePowerRays {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℂ} (finite : FinitePowerRays (Bᴴ * B)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ (P : Matrix n n ℂ) (P' : Matrix m m ℂ), IsOrthProjection P ∧
      IsOrthProjection P' ∧ Bᴴ * B = (c : ℂ) • P ∧ B * Bᴴ = (c : ℂ) • P' := by
  by_cases h : B = 0
  · subst h
    exact ⟨0, le_rfl, 0, 0, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simp, by simp⟩
  · obtain ⟨c, hc, P, P', hP, hP', e, e', -⟩ := gram_rule h finite
    exact ⟨c, hc.le, P, P', hP, hP', e, e'⟩

end SymPlGH.Paper
