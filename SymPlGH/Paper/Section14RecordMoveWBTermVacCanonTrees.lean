module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter

/-!
# A graft at a leaf commutes with the cleaning of a tree (proof of Theorem 14.10)

A tree put in place of a leaf `k` (`CTree.substAt`) that is no ghost, has no ghost child and no ghosts, commutes with
the removal of every ghost child (`CTree.gclean_substAt`) and leaves the ghosts removed unchanged
(`CTree.ghosts_substAt`): a subtree holding the leaf `k` is never a ghost, and a ghost holds no leaf. A graft without
marks at a leaf that is not a mark commutes with making the marks trivial (`CTree.substAt_stripMarks_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A graft that is no ghost keeps the ghosts**: a tree with a non-ghost in place of a leaf is a ghost when the
tree is. -/
theorem CTree.isGhost_graft (k : ℕ) {X : CTree} (hX : X.isGhost = false) :
    ∀ t : CTree, (t.substAt k X).isGhost = t.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => CTree.isGhost_graft k hX c
  | .decoder _ _ => rfl
  | .leaf j => by
      by_cases h : j = k
      · simp [CTree.substAt, h, hX, CTree.isGhost]
      · simp [CTree.substAt, h, CTree.isGhost]

variable (k : ℕ) {X : CTree} (hX : X.isGhost = false) (hXc : X.gclean = X)

include hX hXc

mutual
/-- **The removal of the ghost children commutes with a graft** that is no ghost and its own cleaned tree. -/
theorem CTree.gclean_substAt : ∀ t : CTree, (t.substAt k X).gclean = t.gclean.substAt k X
  | .copy cs => by simp only [CTree.substAt, CTree.gclean, CForest.gclean_substAt cs]
  | .strip W a b c => by simp only [CTree.substAt, CTree.gclean, CTree.gclean_substAt c]
  | .decoder _ _ => rfl
  | .leaf j => by
      by_cases h : j = k
      · simp only [CTree.substAt, h, ↓reduceIte, CTree.gclean, hXc]
      · simp only [CTree.substAt, h, ↓reduceIte, CTree.gclean]

theorem CForest.gclean_substAt : ∀ cs : CForest, (cs.substAt k X).gclean = cs.gclean.substAt k X
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.substAt, CForest.gclean]
      rw [CTree.gclean_substAt t, CForest.gclean_substAt rest, CTree.isGhost_graft k hX]
      split_ifs <;> rfl
end

/-- A ghost does not hold the leaf of a graft. -/
theorem CTree.substAt_ghost {g : CTree} (hg : g.isGhost = true) : g.substAt k X = g :=
  CTree.substAt_of_not_mem k X g (by rw [CTree.leaves_ghost hg]; exact List.not_mem_nil)

variable (hXg : X.ghosts = [])

include hXg

mutual
/-- **A graft that is no ghost, its own cleaned tree and without ghosts keeps the ghosts removed.** -/
theorem CTree.ghosts_substAt : ∀ t : CTree, (t.substAt k X).ghosts = t.ghosts
  | .copy cs => by simp only [CTree.substAt, CTree.ghosts, CForest.ghosts_substAt cs]
  | .strip W a b c => by simp only [CTree.substAt, CTree.ghosts, CTree.ghosts_substAt c]
  | .decoder _ _ => rfl
  | .leaf j => by
      by_cases h : j = k
      · simp only [CTree.substAt, h, ↓reduceIte, hXg, CTree.ghosts]
      · simp only [CTree.substAt, h, ↓reduceIte]

theorem CForest.ghosts_substAt : ∀ cs : CForest, (cs.substAt k X).ghosts = cs.ghosts
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.substAt, CForest.ghosts]
      rw [CTree.ghosts_substAt t, CForest.ghosts_substAt rest, CTree.gclean_substAt k hX hXc t,
        CTree.isGhost_graft k hX]
      split_ifs with h
      · rw [CTree.substAt_ghost k hX hXc h]
      · rfl
end

omit hX hXc hXg

mutual
/-- Two trees put in place of two leaves, in either order. -/
theorem CTree.substAt_swap (k m : ℕ) (S R : CTree) (hkm : k ≠ m) (hS : m ∉ S.leaves) (hR : k ∉ R.leaves) :
    ∀ t : CTree, (t.substAt k S).substAt m R = (t.substAt m R).substAt k S
  | .copy cs => by simp only [CTree.substAt, CForest.substAt_swap k m S R hkm hS hR cs]
  | .strip W a b c => by simp only [CTree.substAt, CTree.substAt_swap k m S R hkm hS hR c]
  | .decoder _ _ => rfl
  | .leaf j => by
    by_cases h₁ : j = k
    · subst h₁
      simp only [CTree.substAt, if_pos rfl, if_neg hkm]
      exact CTree.substAt_of_not_mem m R S hS
    · by_cases h₂ : j = m
      · subst h₂
        simp only [CTree.substAt, if_neg h₁, if_pos rfl]
        exact (CTree.substAt_of_not_mem k S R hR).symm
      · simp [CTree.substAt, h₁, h₂]

theorem CForest.substAt_swap (k m : ℕ) (S R : CTree) (hkm : k ≠ m) (hS : m ∉ S.leaves) (hR : k ∉ R.leaves) :
    ∀ cs : CForest, (cs.substAt k S).substAt m R = (cs.substAt m R).substAt k S
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substAt, CTree.substAt_swap k m S R hkm hS hR t, CForest.substAt_swap k m S R hkm hS hR rest]
end

/-- **Making the marks trivial commutes with a graft without marks** at a leaf that is not a mark. -/
theorem CTree.substAt_stripMarks_comm (t S : CTree) (k : ℕ) (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo)
    (hS₁ : markOne ∉ S.leaves) (hS₂ : markTwo ∉ S.leaves) :
    (t.substAt k S).stripMarks = t.stripMarks.substAt k S := by
  unfold CTree.stripMarks
  have hc : ∀ j, j ∉ (CTree.copy .nil).leaves := fun j => by simp [CTree.leaves, CForest.leaves]
  rw [CTree.substAt_swap k markOne S _ h₁ hS₁ (hc k), CTree.substAt_swap k markTwo S _ h₂ hS₂ (hc k)]

/-! ## The strip of the vacuum at a leaf -/

/-- **The strip of the vacuum of `M` at the leaf `k`**, with the sides `a₁` and `a₂`. -/
def vacStrip (M : Letter) (a₁ a₂ k : ℕ) : CTree := .strip [M] [a₁] [a₂] (.leaf k)

theorem vacStrip_isGhost (M : Letter) (a₁ a₂ k : ℕ) : (vacStrip M a₁ a₂ k).isGhost = false := rfl

theorem vacStrip_gclean (M : Letter) (a₁ a₂ k : ℕ) : (vacStrip M a₁ a₂ k).gclean = vacStrip M a₁ a₂ k := rfl

theorem vacStrip_ghosts (M : Letter) (a₁ a₂ k : ℕ) : (vacStrip M a₁ a₂ k).ghosts = [] := rfl

theorem vacStrip_leaves (M : Letter) (a₁ a₂ k : ℕ) : (vacStrip M a₁ a₂ k).leaves = [k] := rfl

/-- **The vacuum strip at a leaf other than the marks commutes with the cleaning of a tree.** -/
theorem vacStrip_canon (T : CTree) (M : Letter) (a₁ a₂ : ℕ) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    ((T.substAt k (vacStrip M a₁ a₂ k)).stripMarks).gclean =
      (T.stripMarks.gclean).substAt k (vacStrip M a₁ a₂ k) := by
  rw [CTree.substAt_stripMarks_comm T _ k h₁ h₂ (by simp [vacStrip_leaves, Ne.symm h₁])
      (by simp [vacStrip_leaves, Ne.symm h₂]),
    CTree.gclean_substAt k (vacStrip_isGhost M a₁ a₂ k) (vacStrip_gclean M a₁ a₂ k)]

/-- **The vacuum strip at a leaf other than the marks keeps the ghosts of a tree.** -/
theorem vacStrip_ghosts_canon (T : CTree) (M : Letter) (a₁ a₂ : ℕ) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    ((T.substAt k (vacStrip M a₁ a₂ k)).stripMarks).ghosts = T.stripMarks.ghosts := by
  rw [CTree.substAt_stripMarks_comm T _ k h₁ h₂ (by simp [vacStrip_leaves, Ne.symm h₁])
      (by simp [vacStrip_leaves, Ne.symm h₂]),
    CTree.ghosts_substAt k (vacStrip_isGhost M a₁ a₂ k) (vacStrip_gclean M a₁ a₂ k) (vacStrip_ghosts M a₁ a₂ k)]

end SymPlGH.Decision.Even.Open
