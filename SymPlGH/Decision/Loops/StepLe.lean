module

public import SymPlGH.Decision.Loops.Steps

/-!
# Derivations of bounded length

`StepLe s t N u v`: at most `N` elementary steps through paths from `s` to `t` lead from `u` to `v`
(Section 44). The bounds of Section 44 add along compositions (`StepLe.trans`), are kept in contexts
(`StepLe.context`), under reversal (`StepLe.symm`) and under inversion (`StepLe.inv`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-- At most `N` elementary steps through paths from `s` to `t` lead from `u` to `v`. -/
def StepLe (g : LoopGraph) (s t : Fin g.nv) (N : ℕ) (u v : List g.Letter) : Prop :=
  ∃ M ≤ N, g.StepIn s t M u v

variable {s t : Fin g.nv}

/-- Bounded steps within `N` give step equivalence within `N`. -/
theorem StepIn.le {N : ℕ} {u v : List g.Letter} (h : g.StepIn s t N u v) : g.StepLe s t N u v :=
  ⟨N, le_rfl, h⟩

/-- Every path is step equivalent to itself. -/
theorem StepLe.refl {u : List g.Letter} (h : g.Path s t u) (N : ℕ) : g.StepLe s t N u u :=
  ⟨0, Nat.zero_le _, StepIn.refl h⟩

/-- The left word of a step equivalence is a path. -/
theorem StepLe.path_left {N : ℕ} {u v : List g.Letter} (h : g.StepLe s t N u v) : g.Path s t u := by
  obtain ⟨M, -, h⟩ := h; exact h.path_left

/-- The right word of a step equivalence is a path. -/
theorem StepLe.path_right {N : ℕ} {u v : List g.Letter} (h : g.StepLe s t N u v) : g.Path s t v := by
  obtain ⟨M, -, h⟩ := h; exact h.path_right

/-- Step equivalence is monotone in the bound. -/
theorem StepLe.mono {N N' : ℕ} {u v : List g.Letter} (h : g.StepLe s t N u v) (hN : N ≤ N') :
    g.StepLe s t N' u v := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM.trans hN, h⟩

/-- Step equivalence is transitive, adding the bounds. -/
theorem StepLe.trans {N N' : ℕ} {u v w : List g.Letter} (h₁ : g.StepLe s t N u v)
    (h₂ : g.StepLe s t N' v w) : g.StepLe s t (N + N') u w := by
  obtain ⟨M, hM, h₁⟩ := h₁
  obtain ⟨M', hM', h₂⟩ := h₂
  exact ⟨M + M', Nat.add_le_add hM hM', StepIn.trans h₁ h₂⟩

/-- Step equivalence is symmetric. -/
theorem StepLe.symm {N : ℕ} {u v : List g.Letter} (h : g.StepLe s t N u v) : g.StepLe s t N v u := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, StepIn.symm h⟩

/-- Step equivalence is preserved by a path context on both sides. -/
theorem StepLe.context {s' t' : Fin g.nv} {N : ℕ} {u v p q : List g.Letter} (h : g.StepLe s t N u v)
    (hp : g.Path s' s p) (hq : g.Path t t' q) : g.StepLe s' t' N (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, StepIn.context h hp hq⟩

/-- Step equivalences of composable paths concatenate, adding the bounds. -/
theorem StepLe.append {y : Fin g.nv} {N N' : ℕ} {u v u' v' : List g.Letter} (h : g.StepLe s y N u v)
    (h' : g.StepLe y t N' u' v') : g.StepLe s t (N + N') (u ++ u') (v ++ v') := by
  have h1 := h.context (Path.nil s) h'.path_left
  have h2 := h'.context h.path_right (Path.nil t)
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact h1.trans h2

/-- A path followed by its inverse reduces to the empty word within its length. -/
theorem StepLe.mul_inv {y : Fin g.nv} (w : List g.Letter) (h : g.Path s y w) :
    g.StepLe s s w.length (w ++ g.inv w) [] := (StepIn.mul_inv w h).le

/-- The inverse of a path followed by the path reduces to the empty word within its length. -/
theorem StepLe.inv_mul {y : Fin g.nv} (w : List g.Letter) (h : g.Path y s w) :
    g.StepLe s s w.length (g.inv w ++ w) [] := (StepIn.inv_mul w h).le

/-- A listed relation that is a loop reduces to the empty word in one step. -/
theorem StepLe.rel {r : List g.Letter} (hr : r ∈ g.rels) (h : g.Path s s r) : g.StepLe s s 1 r [] :=
  (StepIn.rel hr h).le

/-- If `B⁻¹ A` is a listed relation, then `A` and `B` are step equivalent within `|B| + 1`. -/
theorem StepLe.subst' {A B : List g.Letter} (hA : g.Path s t A) (hB : g.Path s t B)
    (h : g.inv B ++ A ∈ g.rels) : g.StepLe s t (B.length + 1) A B := (StepIn.subst' hA hB h).le

/-- A letter followed by its inverse is its own inverse word. -/
theorem inv_pair (a : g.Letter) : g.inv [a, g.inv1 a] = [a, g.inv1 a] := by
  simp [inv, inv1_inv1]

/-- Elementary steps commute with inversion when the relators are closed under inversion. -/
theorem Step.inv (hinv : ∀ r ∈ g.rels, g.inv r ∈ g.rels) {u v : List g.Letter} (h : g.Step u v) :
    g.Step (g.inv u) (g.inv v) := by
  cases h with
  | insRel u v r hr =>
    simpa [inv_append, List.append_assoc] using Step.insRel (g.inv v) (g.inv u) (g.inv r) (hinv r hr)
  | delRel u v r hr =>
    simpa [inv_append, List.append_assoc] using Step.delRel (g.inv v) (g.inv u) (g.inv r) (hinv r hr)
  | insPair u v a =>
    rw [inv_append, inv_append, inv_append, inv_pair]
    simpa [List.append_assoc] using Step.insPair (g.inv v) (g.inv u) a
  | delPair u v a =>
    rw [inv_append, inv_append, inv_append, inv_pair]
    simpa [List.append_assoc] using Step.delPair (g.inv v) (g.inv u) a

/-- When relations are closed under inversion, bounded steps pass to the inverse words. -/
theorem StepIn.inv (hinv : ∀ r ∈ g.rels, g.inv r ∈ g.rels) :
    ∀ {s t : Fin g.nv} {N : ℕ} {u v : List g.Letter}, g.StepIn s t N u v → g.StepIn t s N (g.inv u) (g.inv v)
  | _, _, 0, u, v, ⟨e, h⟩ => by subst e; exact ⟨rfl, Path.inv h⟩
  | _, _, N + 1, u, v, ⟨hu, x, hx, h⟩ => ⟨Path.inv hu, g.inv x, hx.inv hinv, StepIn.inv hinv h⟩

/-- When relations are closed under inversion, step equivalence passes to the inverse words. -/
theorem StepLe.inv (hinv : ∀ r ∈ g.rels, g.inv r ∈ g.rels) {N : ℕ} {u v : List g.Letter}
    (h : g.StepLe s t N u v) : g.StepLe t s N (g.inv u) (g.inv v) := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, StepIn.inv hinv h⟩

end LoopGraph

end SymPlGH.Decision.Loops
