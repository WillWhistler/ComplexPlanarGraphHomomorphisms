module

public import SymPlGH.Even.Direct.LiveMap

/-!
# The first dart of a face with a property

Section 14: after a cut, a dart is read at the first dart of its face, from it on,
that survives. For a property of darts, the first dart of the face of `a` with the property, or a default dart when the
face has none (`LiveMap.firstOnFace`): it is reached from `a` along the face with no earlier dart having the property
(`firstOnFace_good`), it is the default when no dart of the face has the property (`firstOnFace_none`), and it is `a`
when `a` has the property (`firstOnFace_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

open scoped Classical in
/-- The first dart of the face of `a` (from `a` on) with the property `P`, or `w` if there is none. -/
def LiveMap.firstOnFace (M : LiveMap) (P : ℕ → Prop) (w a : ℕ) : ℕ :=
  if h : ∃ j, P (M.face^[j] a) then M.face^[Nat.find h] a else w

section FirstOnFace

open scoped Classical

variable {M : LiveMap} {P : ℕ → Prop}

/-- When some iterate of the face map satisfies `P`, the first such iterate is the chosen dart. -/
theorem firstOnFace_good {w a : ℕ} (h : ∃ j, P (M.face^[j] a)) :
    ∃ j, M.face^[j] a = M.firstOnFace P w a ∧ P (M.firstOnFace P w a) ∧ ∀ i < j, ¬ P (M.face^[i] a) := by
  unfold LiveMap.firstOnFace
  split
  next h' => exact ⟨_, rfl, Nat.find_spec h', fun i hi => Nat.find_min h' hi⟩
  next h' => exact absurd h h'

/-- When no iterate of the face map satisfies `P`, the default is chosen. -/
theorem firstOnFace_none {w a : ℕ} (h : ¬ ∃ j, P (M.face^[j] a)) : M.firstOnFace P w a = w := by
  unfold LiveMap.firstOnFace
  split
  next h' => exact absurd h' h
  next => rfl

/-- A dart satisfying `P` is its own first dart. -/
theorem firstOnFace_self {w a : ℕ} (ha : P a) : M.firstOnFace P w a = a := by
  obtain ⟨j, hj, _, min⟩ := firstOnFace_good (M := M) (P := P) (w := w) (a := a) ⟨0, ha⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact hj.symm
  · exact (min 0 pos ha).elim

end FirstOnFace

end SymPlGH.Record.Direct
