module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# Every ghost of a tree at once (proof of Theorem 14.10)

Removing the first ghost child of a tree again and again ends in the tree with every child that cleans to a ghost
removed, bottom up (`CTree.gclean`): removing one ghost child keeps it (`CTree.gclean_dropGhost`), and a tree with no
ghost child is its own (`CTree.gclean_of_noGhost`). The ghosts removed on the way (`CTree.ghosts`) are the first
ghost and the ghosts removed from the tree without it (`CTree.ghosts_dropGhost`). The same holds for the fringe trees
along an edge (`fringeClean`, `fringeGhosts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The cleaned tree and its ghosts -/

mutual
/-- **The tree with every ghost child removed**, bottom up: a child that becomes a ghost once its own ghost children
are removed is removed. -/
def CTree.gclean : CTree → CTree
  | .copy cs => .copy cs.gclean
  | .strip W a b c => .strip W a b c.gclean
  | .decoder d a => .decoder d a
  | .leaf k => .leaf k

/-- The forest with every ghost removed, bottom up. -/
def CForest.gclean : CForest → CForest
  | .nil => .nil
  | .cons t rest => if t.gclean.isGhost then rest.gclean else .cons t.gclean rest.gclean
end

mutual
/-- **The ghosts removed from a tree**, each as it is when it is removed. -/
def CTree.ghosts : CTree → List CTree
  | .copy cs => cs.ghosts
  | .strip _ _ _ c => c.ghosts
  | .decoder _ _ => []
  | .leaf _ => []

/-- The ghosts removed from a forest. -/
def CForest.ghosts : CForest → List CTree
  | .nil => []
  | .cons t rest => t.ghosts ++ ((if t.gclean.isGhost then [t.gclean] else []) ++ rest.ghosts)
end

/-- A ghost has no ghost child. -/
theorem CTree.hasGhost_of_isGhost : ∀ {t : CTree}, t.isGhost = true → t.hasGhost = false
  | .copy .nil, _ => rfl
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, h => CTree.hasGhost_of_isGhost (t := c) h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

mutual
/-- **A tree with no ghost child is its own cleaned tree**, and has no ghosts. -/
theorem CTree.gclean_of_noGhost : ∀ {t : CTree}, t.hasGhost = false → t.gclean = t ∧ t.ghosts = []
  | .copy cs, h => by
      obtain ⟨e₁, e₂⟩ := CForest.gclean_of_noGhost (cs := cs) h
      exact ⟨by rw [CTree.gclean, e₁], e₂⟩
  | .strip _ _ _ c, h => by
      obtain ⟨e₁, e₂⟩ := CTree.gclean_of_noGhost (t := c) h
      exact ⟨by rw [CTree.gclean, e₁], e₂⟩
  | .decoder _ _, _ => ⟨rfl, rfl⟩
  | .leaf _, _ => ⟨rfl, rfl⟩

theorem CForest.gclean_of_noGhost : ∀ {cs : CForest}, cs.hasGhost = false → cs.gclean = cs ∧ cs.ghosts = []
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons t rest, h => by
      have h' : t.isGhost = false ∧ t.hasGhost = false ∧ rest.hasGhost = false := by
        simpa [CForest.hasGhost, Bool.or_eq_false_iff, and_assoc] using h
      obtain ⟨e₁, e₂⟩ := CTree.gclean_of_noGhost (t := t) h'.2.1
      obtain ⟨e₃, e₄⟩ := CForest.gclean_of_noGhost (cs := rest) h'.2.2
      refine ⟨?_, ?_⟩
      · simp only [CForest.gclean, e₁, h'.1, Bool.false_eq_true, ↓reduceIte, e₃]
      · simp only [CForest.ghosts, e₂, e₁, h'.1, Bool.false_eq_true, ↓reduceIte, e₄, List.append_nil]
end

/-- A ghost is its own cleaned tree. -/
theorem CTree.gclean_of_isGhost {t : CTree} (h : t.isGhost = true) : t.gclean = t ∧ t.ghosts = [] :=
  CTree.gclean_of_noGhost (CTree.hasGhost_of_isGhost h)

mutual
/-- **Removing the first ghost child keeps the cleaned tree**, and the ghosts are the first ghost and those of the
tree without it. -/
theorem CTree.gclean_dropGhost : ∀ {t : CTree}, t.hasGhost = true →
    t.dropGhost.gclean = t.gclean ∧ t.ghosts = t.theGhost :: t.dropGhost.ghosts ∨
      t.dropGhost.gclean = t.gclean ∧ (t.theGhost :: t.dropGhost.ghosts).Perm t.ghosts
  | .copy cs, h => by
      rcases CForest.gclean_dropGhost (cs := cs) h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inr ⟨by simp only [CTree.dropGhost, CTree.gclean, e₁], by
          simp only [CTree.ghosts, CTree.theGhost, CTree.dropGhost, e₂]; exact List.Perm.refl _⟩
      · exact Or.inr ⟨by simp only [CTree.dropGhost, CTree.gclean, e₁], by
          simpa only [CTree.ghosts, CTree.theGhost, CTree.dropGhost] using e₂⟩
  | .strip _ _ _ c, h => by
      rcases CTree.gclean_dropGhost (t := c) h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inr ⟨by simp only [CTree.dropGhost, CTree.gclean, e₁], by
          simp only [CTree.ghosts, CTree.theGhost, CTree.dropGhost, e₂]; exact List.Perm.refl _⟩
      · exact Or.inr ⟨by simp only [CTree.dropGhost, CTree.gclean, e₁], by
          simpa only [CTree.ghosts, CTree.theGhost, CTree.dropGhost] using e₂⟩
  | .decoder _ _, h => by simp [CTree.hasGhost] at h
  | .leaf _, h => by simp [CTree.hasGhost] at h

theorem CForest.gclean_dropGhost : ∀ {cs : CForest}, cs.hasGhost = true →
    cs.dropGhost.gclean = cs.gclean ∧ cs.ghosts = cs.theGhost :: cs.dropGhost.ghosts ∨
      cs.dropGhost.gclean = cs.gclean ∧ (cs.theGhost :: cs.dropGhost.ghosts).Perm cs.ghosts
  | .nil, h => by simp [CForest.hasGhost] at h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · obtain ⟨e₁, e₂⟩ := CTree.gclean_of_isGhost h₁
        refine Or.inl ⟨?_, ?_⟩
        · simp only [CForest.dropGhost, h₁, ↓reduceIte, CForest.gclean, e₁]
        · simp only [CForest.ghosts, e₂, e₁, h₁, ↓reduceIte, CForest.theGhost, CForest.dropGhost, List.nil_append,
            List.singleton_append]
      · have h₁' : t.isGhost = false := by simpa using h₁
        by_cases h₂ : t.hasGhost = true
        · have hrec := CTree.gclean_dropGhost (t := t) h₂
          have e₁ : t.dropGhost.gclean = t.gclean := by rcases hrec with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
          have e₂ : (t.theGhost :: t.dropGhost.ghosts).Perm t.ghosts := by
            rcases hrec with ⟨-, e⟩ | ⟨-, e⟩
            · rw [e]
            · exact e
          refine Or.inr ⟨?_, ?_⟩
          · simp only [CForest.dropGhost, h₁', h₂, Bool.false_eq_true, ↓reduceIte, CForest.gclean, e₁]
          · simp only [CForest.ghosts, CForest.theGhost, CForest.dropGhost, h₁', h₂, Bool.false_eq_true,
              ↓reduceIte, e₁]
            exact (e₂.append_right _)
        · have h₂' : t.hasGhost = false := by simpa using h₂
          have h₃ : rest.hasGhost = true := by
            rcases CForest.hasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          obtain ⟨g₁, g₂⟩ := CTree.gclean_of_noGhost h₂'
          have hrec := CForest.gclean_dropGhost (cs := rest) h₃
          have e₁ : rest.dropGhost.gclean = rest.gclean := by rcases hrec with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
          have e₂ : (rest.theGhost :: rest.dropGhost.ghosts).Perm rest.ghosts := by
            rcases hrec with ⟨-, e⟩ | ⟨-, e⟩
            · rw [e]
            · exact e
          refine Or.inr ⟨?_, ?_⟩
          · simp only [CForest.dropGhost, h₁', h₂', Bool.false_eq_true, ↓reduceIte, CForest.gclean, e₁]
          · simp only [CForest.ghosts, CForest.theGhost, CForest.dropGhost, h₁', h₂', Bool.false_eq_true,
              ↓reduceIte, g₂, g₁, h₁', List.nil_append]
            exact e₂
end

/-- **Removing the first ghost child keeps the cleaned tree.** -/
theorem CTree.gclean_dropGhost' {t : CTree} (h : t.hasGhost = true) :
    t.dropGhost.gclean = t.gclean ∧ (t.theGhost :: t.dropGhost.ghosts).Perm t.ghosts := by
  rcases CTree.gclean_dropGhost h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨e₁, by rw [e₂]⟩
  · exact ⟨e₁, e₂⟩

mutual
/-- **A cleaned tree has no ghost child.** -/
theorem CTree.hasGhost_gclean : ∀ t : CTree, t.gclean.hasGhost = false
  | .copy cs => CForest.hasGhost_gclean cs
  | .strip _ _ _ c => CTree.hasGhost_gclean c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.hasGhost_gclean : ∀ cs : CForest, cs.gclean.hasGhost = false
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.gclean]
      split
      · exact CForest.hasGhost_gclean rest
      · rename_i h
        simp only [CForest.hasGhost, Bool.or_eq_false_iff]
        exact ⟨⟨by simpa using h, CTree.hasGhost_gclean t⟩, CForest.hasGhost_gclean rest⟩
end

/-! ## The fringe trees along an edge -/

/-- **The fringe trees with every ghost removed**: a tree that cleans to a ghost leaves, the others are cleaned. -/
def fringeClean : List (Bool × CTree) → List (Bool × CTree)
  | [] => []
  | f :: fs => if f.2.gclean.isGhost then fringeClean fs else (f.1, f.2.gclean) :: fringeClean fs

/-- The ghosts removed from the fringe trees. -/
def fringeGhosts : List (Bool × CTree) → List CTree
  | [] => []
  | f :: fs => f.2.ghosts ++ ((if f.2.gclean.isGhost then [f.2.gclean] else []) ++ fringeGhosts fs)

theorem fringeClean_of_none : ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = false →
    fringeClean fs = fs ∧ fringeGhosts fs = []
  | [], _ => ⟨rfl, rfl⟩
  | f :: fs, h => by
      have hf : fringeHasGhost f = false ∧ fs.any fringeHasGhost = false := by
        simpa only [List.any_cons, Bool.or_eq_false_iff] using h
      have hf₁ : f.2.isGhost = false ∧ f.2.hasGhost = false := by
        simpa only [fringeHasGhost, Bool.or_eq_false_iff] using hf.1
      have h' : f.2.isGhost = false ∧ f.2.hasGhost = false ∧ fs.any fringeHasGhost = false := ⟨hf₁.1, hf₁.2, hf.2⟩
      obtain ⟨e₁, e₂⟩ := CTree.gclean_of_noGhost h'.2.1
      obtain ⟨e₃, e₄⟩ := fringeClean_of_none (fs := fs) h'.2.2
      refine ⟨?_, ?_⟩
      · simp only [fringeClean, e₁, h'.1, Bool.false_eq_true, ↓reduceIte, e₃]
      · simp only [fringeGhosts, e₂, e₁, h'.1, Bool.false_eq_true, ↓reduceIte, e₄, List.append_nil]

/-- **Removing the first ghost of the fringe trees keeps the cleaned fringes**, and the ghosts are the first ghost and
those of the fringes without it. -/
theorem fringeClean_drop : ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = true →
    fringeClean (fringeDrop fs) = fringeClean fs ∧
      (fringeGhost fs :: fringeGhosts (fringeDrop fs)).Perm (fringeGhosts fs)
  | [], h => by simp at h
  | f :: fs, h => by
      by_cases h₁ : f.2.isGhost = true
      · obtain ⟨e₁, e₂⟩ := CTree.gclean_of_isGhost h₁
        refine ⟨?_, ?_⟩
        · simp only [fringeDrop, h₁, ↓reduceIte, fringeClean, e₁]
        · simp only [fringeGhosts, e₂, e₁, h₁, ↓reduceIte, fringeGhost, fringeDrop, List.nil_append,
            List.singleton_append]
          exact List.Perm.refl _
      · have h₁' : f.2.isGhost = false := by simpa using h₁
        by_cases h₂ : f.2.hasGhost = true
        · obtain ⟨e₁, e₂⟩ := CTree.gclean_dropGhost' h₂
          refine ⟨?_, ?_⟩
          · simp only [fringeDrop, h₁', h₂, Bool.false_eq_true, ↓reduceIte, fringeClean, e₁]
          · simp only [fringeGhosts, fringeGhost, fringeDrop, h₁', h₂, Bool.false_eq_true, ↓reduceIte, e₁]
            exact e₂.append_right _
        · have h₂' : f.2.hasGhost = false := by simpa using h₂
          have h₃ : fs.any fringeHasGhost = true := by
            have : fringeHasGhost f = false := by simp [fringeHasGhost, h₁', h₂']
            simpa [List.any_cons, this] using h
          obtain ⟨g₁, g₂⟩ := CTree.gclean_of_noGhost h₂'
          obtain ⟨e₁, e₂⟩ := fringeClean_drop (fs := fs) h₃
          refine ⟨?_, ?_⟩
          · simp only [fringeDrop, h₁', h₂', Bool.false_eq_true, ↓reduceIte, fringeClean, e₁, g₁]
          · simp only [fringeGhosts, fringeGhost, fringeDrop, h₁', h₂', Bool.false_eq_true, ↓reduceIte, g₂, g₁,
              List.nil_append]
            exact e₂

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Decision.Even.Open

mutual
/-- **The legs of a tree are those of its cleaned tree and of its ghosts.** -/
theorem CTree.legs_perm_gclean : ∀ t : CTree, t.legs.Perm (t.gclean.legs ++ t.ghosts.flatMap CTree.legs)
  | .copy cs => CForest.legs_perm_gclean cs
  | .strip _ a b c => by
      have ih := CTree.legs_perm_gclean c
      refine List.perm_iff_count.mpr fun n => ?_
      have := ih.count_eq n
      simp only [CTree.legs, CTree.gclean, CTree.ghosts, List.count_append] at this ⊢
      omega
  | .decoder _ _ => by simp [CTree.legs, CTree.gclean, CTree.ghosts]
  | .leaf _ => by simp [CTree.legs, CTree.gclean, CTree.ghosts]

theorem CForest.legs_perm_gclean : ∀ cs : CForest, cs.legs.Perm (cs.gclean.legs ++ cs.ghosts.flatMap CTree.legs)
  | .nil => by simp [CForest.legs, CForest.gclean, CForest.ghosts]
  | .cons t rest => by
      have ih₁ := CTree.legs_perm_gclean t
      have ih₂ := CForest.legs_perm_gclean rest
      refine List.perm_iff_count.mpr fun n => ?_
      have e₁ := ih₁.count_eq n
      have e₂ := ih₂.count_eq n
      by_cases h : t.gclean.isGhost = true
      · simp only [CForest.legs, CForest.gclean, CForest.ghosts, h, ↓reduceIte, List.count_append,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e₁ e₂ ⊢
        omega
      · simp only [CForest.legs, CForest.gclean, CForest.ghosts, h, Bool.false_eq_true, ↓reduceIte,
          List.count_append, List.flatMap_append, List.flatMap_nil, List.nil_append] at e₁ e₂ ⊢
        omega
end

/-- **The legs of the fringe trees are those of the cleaned fringes and of their ghosts.** -/
theorem fringe_legs_perm : ∀ fs : List (Bool × CTree),
    (fs.flatMap fun f => f.2.legs).Perm ((fringeClean fs).flatMap (fun f => f.2.legs) ++
      (fringeGhosts fs).flatMap CTree.legs)
  | [] => by simp [fringeClean, fringeGhosts]
  | f :: fs => by
      have ih₁ := CTree.legs_perm_gclean f.2
      have ih₂ := fringe_legs_perm fs
      refine List.perm_iff_count.mpr fun n => ?_
      have e₁ := ih₁.count_eq n
      have e₂ := ih₂.count_eq n
      by_cases h : f.2.gclean.isGhost = true
      · simp only [List.flatMap_cons, fringeClean, fringeGhosts, h, ↓reduceIte, List.count_append,
          List.flatMap_append, List.flatMap_nil, List.append_nil] at e₁ e₂ ⊢
        omega
      · simp only [List.flatMap_cons, fringeClean, fringeGhosts, h, Bool.false_eq_true, ↓reduceIte,
          List.count_append, List.flatMap_append, List.flatMap_nil, List.nil_append] at e₁ e₂ ⊢
        omega

mutual
/-- The leaves of a cleaned tree are its leaves. -/
theorem CTree.leaves_gclean : ∀ t : CTree, t.gclean.leaves = t.leaves
  | .copy cs => by simp only [CTree.gclean, CTree.leaves, CForest.leaves_gclean cs]
  | .strip _ _ _ c => by simp only [CTree.gclean, CTree.leaves, CTree.leaves_gclean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.leaves_gclean : ∀ cs : CForest, cs.gclean.leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.gclean]
      split
      · rename_i h
        rw [CForest.leaves, CForest.leaves_gclean rest, ← CTree.leaves_gclean t, CTree.leaves_ghost h,
          List.nil_append]
      · simp only [CForest.leaves, CTree.leaves_gclean t, CForest.leaves_gclean rest]
end

end SymPlGH.Decision.Even.Open
