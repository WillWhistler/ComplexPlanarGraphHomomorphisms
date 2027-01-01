module

public import SymPlGH.Paper.Walk.Steps

/-!
# The walk ends: the entering darts of the moves

Lemma 51.1(c) in the form of its statement. The moves of the walk are its
passes and its steps; the entering dart of a move is the dart by which the walk
entered the row at which it makes the move, and the state records these darts,
carried to the current map, the last first (`State.past`).

* `walk_ends_entering_darts`: the walk ends after `N ≤ 3 |E|` moves; the
  entering darts from which it makes a pass or a step are distinct, and there
  are `N` of them, so that it makes at most `3 |E|` steps; the first of them is
  `d₀`; and it ends at the corner of `d₂` exactly when the zigzag through `d₀`
  passes `d₂`, at the corner of `d₀` otherwise. When it ends at the corner of
  `d₀`, the entering dart at the end is therefore the first entering dart again.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Hardness.Sorted.ThreadWalk (tauP)

variable (G : Gadget)

/-- Along the walk, before it ends: at most one step per move, and the first
entering dart recorded is `d₀` (before the first move the walk stands at `d₀`). -/
theorem walk_steps_le_and_first {N : ℕ} (hmin : ∀ k < N, ¬ (walk G k).Ended) :
    ∀ k ≤ N, (walk G k).steps ≤ k ∧
      (((walk G k).past = [] ∧ (walk G k).d = (walk G k).d0) ∨
        (walk G k).past.getLast? = some (walk G k).d0) := by
  intro k hk
  induction k with
  | zero => exact ⟨le_rfl, .inl ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨hs, hl⟩ := ih (by omega)
    have hEk := hmin k (by omega)
    rw [walk_succ]
    by_cases hp : (walk G k).IsPass
    · rw [show (walk G k).move = (walk G k).pass by simp [State.move, hEk, hp]]
      refine ⟨by show (walk G k).steps ≤ k + 1; omega, .inr ?_⟩
      show ((walk G k).d :: (walk G k).past).getLast? = some (walk G k).d0
      rcases hl with ⟨h0, hd⟩ | h
      · rw [h0, hd]; rfl
      · rw [List.getLast?_cons, h]; rfl
    · rw [show (walk G k).move = (walk G k).step by simp [State.move, hEk, hp]]
      refine ⟨by show (walk G k).steps + 1 ≤ k + 1; omega, .inr ?_⟩
      show (((walk G k).d :: (walk G k).past).map Sum.inl).getLast? = some (Sum.inl (walk G k).d0)
      rw [List.getLast?_map]
      rcases hl with ⟨h0, hd⟩ | h
      · rw [h0, hd]; rfl
      · rw [List.getLast?_cons, h]; rfl

/-- **The walk ends** (Lemma 51.1(c)). After `N ≤ 3 |E|` moves the walk has
ended, and not before; the entering darts from which it makes a pass or a step
are distinct and `N` in number, the first being `d₀`; it makes at most `3 |E|`
steps; it ends at the corner of `d₂` exactly when the zigzag through `d₀`
passes `d₂`, and at the corner of `d₀` otherwise. -/
theorem walk_ends_entering_darts : ∃ N ≤ 3 * numEdges G, (walk G N).Ended ∧
    (∀ k < N, ¬ (walk G k).Ended) ∧ (walk G N).past.Nodup ∧ (walk G N).past.length = N ∧
    (walk G N).past.getLast? = some (walk G N).d0 ∧ (walk G N).steps ≤ 3 * numEdges G ∧
    ((walk G N).d = (walk G N).d2 ↔ (tauP G.T).SameCycle G.d0 G.d2) ∧
    ((walk G N).d = (walk G N).d0 ↔ ¬ (tauP G.T).SameCycle G.d0 G.d2) := by
  obtain ⟨N, hN, hE, hmin, hnd, hlen, h2, h0⟩ := walk_terminates G
  obtain ⟨hs, hl⟩ := walk_steps_le_and_first G hmin N le_rfl
  have hlast : (walk G N).past.getLast? = some (walk G N).d0 := by
    rcases hl with ⟨hnil, -⟩ | h
    · exfalso
      have h1 := hE.1
      have : N = 0 := by rw [← hlen, hnil]; rfl
      subst this
      exact absurd h1 (by show ¬ 1 ≤ 0; omega)
    · exact h
  exact ⟨N, hN, hE, hmin, hnd, hlen, hlast, hs.trans hN, h2, h0⟩

end SymPlGH.Paper.Walk
