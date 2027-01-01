module

public import SymPlGH.Paper.Section14OpenUnmarkedPlace
public import SymPlGH.Decision.Even.Open.StateWBStep
public import SymPlGH.Decision.Even.Open.StateBLRegion

/-!
# Ghost chains

A chain of strips over an empty COPY vertex (a *ghost*, `CTree.isGhost`) has no leaves, and at every colour of its
root leg its tensor is the product of the cups joining the two sides of its strips (`CTree.val_ghost`, by the rows of
the passage of a word). Removing the first ghost child of a tree (`CTree.dropGhost`) splits its contour, its legs and
its tensor accordingly (`CTree.items_dropGhost`, `CTree.val_dropGhost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Ghosts -/

/-- **A ghost**: a chain of strips over an empty COPY vertex. -/
def CTree.isGhost : CTree → Bool
  | .copy .nil => true
  | .copy (.cons _ _) => false
  | .strip _ _ _ c => c.isGhost
  | .decoder _ _ => false
  | .leaf _ => false

/-- The first sides of the strips of a ghost, outermost first. -/
def CTree.ghostFirst : CTree → List ℕ
  | .strip _ a _ c => a ++ c.ghostFirst
  | _ => []

/-- The second sides of the strips of a ghost, innermost first. -/
def CTree.ghostSecond : CTree → List ℕ
  | .strip _ _ b c => c.ghostSecond ++ b
  | _ => []

/-- The word of the first sides of a ghost. -/
def CTree.ghostWord : CTree → Word
  | .strip W _ _ c => WordNode.dualWord W ++ c.ghostWord
  | _ => []

/-- **The cups of a ghost**: the second sides read the first sides reversed. -/
def CTree.cupInd (t : CTree) (ℓ : ℕ → ℕ) : ℂ :=
  if t.ghostSecond.map ℓ = (t.ghostFirst.map ℓ).reverse then 1 else 0

theorem CTree.items_ghost : ∀ {g : CTree}, g.isGhost = true →
    g.items = (g.ghostFirst ++ g.ghostSecond).map Sum.inl
  | .copy .nil, _ => rfl
  | .strip W a b c, h => by
      have ih := CTree.items_ghost (g := c) h
      simp only [CTree.items, CTree.ghostFirst, CTree.ghostSecond, ih, List.map_append, List.append_assoc]

theorem CTree.legs_ghost {g : CTree} (h : g.isGhost = true) : g.legs = g.ghostFirst ++ g.ghostSecond := by
  rw [CTree.legs_eq_items, CTree.items_ghost h, filterMap_getLeft_map_inl]

theorem CTree.leaves_ghost {g : CTree} (h : g.isGhost = true) : g.leaves = [] := by
  rw [CTree.leaves_eq_items, CTree.items_ghost h]
  induction g.ghostFirst ++ g.ghostSecond with
  | nil => rfl
  | cons n l ih => simpa using ih

variable {K : StrandKit} {letters : List ℕ}

theorem CTree.ghost_length : ∀ {g : CTree}, g.isGhost = true → g.WF K letters →
    g.ghostSecond.length = g.ghostFirst.length
  | .copy .nil, _, _ => rfl
  | .strip W a b c, h, hwf => by
      have ih := CTree.ghost_length (g := c) h hwf.2.2.2
      simp only [CTree.ghostFirst, CTree.ghostSecond, List.length_append, ih, hwf.1, hwf.2.1]
      omega

/-- The first sides of a ghost read its ghost word; the second sides read its dual. -/
theorem CTree.ghost_letters (ltr : ℕ → Letter) : ∀ {g : CTree}, g.isGhost = true → g.NodesRead K ltr →
    g.ghostFirst.map ltr = g.ghostWord ∧ g.ghostSecond.map ltr = WordNode.dualWord g.ghostWord
  | .copy .nil, _, _ => ⟨rfl, rfl⟩
  | .strip W a b c, h, hr => by
      obtain ⟨ih₁, ih₂⟩ := CTree.ghost_letters ltr (g := c) h hr.2.2
      refine ⟨?_, ?_⟩
      · simp only [CTree.ghostFirst, CTree.ghostWord, List.map_append, ih₁, hr.1]
      · simp only [CTree.ghostSecond, CTree.ghostWord, List.map_append, ih₂, hr.2.1]
        rw [dualWord_eq_map_flip, dualWord_eq_map_flip, dualWord_eq_map_flip, List.map_append,
          List.reverse_append, List.map_reverse, List.map_map]
        congr 1
        have : (flipLetter ∘ flipLetter) = id := funext fun x => by simp [flipLetter]
        rw [this, List.map_id, List.reverse_reverse]

/-- A list read by a word within the dimensions is an assignment of the word. -/
theorem valid_of_map {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ℓ : ℕ → ℕ} :
    ∀ {ns : List ℕ} {W : Word}, ns.map ltr = W → (∀ n ∈ ns, ℓ n < dim (ltr n).1) → Valid dim W (ns.map ℓ)
  | [], _, h, _ => by subst h; exact List.Forall₂.nil
  | n :: ns, W, h, hb => by
      subst h
      exact List.Forall₂.cons (hb n List.mem_cons_self)
        (valid_of_map rfl fun m hm => hb m (List.mem_cons_of_mem _ hm))

/-- **The tensor of a ghost** at a colour below `q` is the product of the cups of its strips. -/
theorem CTree.val_ghost (M : MagicBlocks K.dim letters K.q K.pass) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) :
    ∀ {g : CTree}, g.isGhost = true → g.WF K letters → g.NodesRead K ltr →
      (∀ n ∈ g.legs, ℓ n < K.dim (ltr n).1) → ∀ {p : ℕ}, p < K.q → g.val K p κ ℓ = g.cupInd ℓ
  | .copy .nil, _, _, _, _, _, _ => by simp [CTree.val, CForest.val, CTree.cupInd, CTree.ghostFirst, CTree.ghostSecond]
  | .strip W a b c, h, hwf, hr, hb, p, hp => by
      have hbc : ∀ n ∈ c.legs, ℓ n < K.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [CTree.legs]; exact List.mem_append_right _ (List.mem_append_left _ hn))
      have ih : ∀ i : Fin K.q, c.val K i.val κ ℓ = c.cupInd ℓ := fun i =>
        CTree.val_ghost M ltr κ ℓ (g := c) h hwf.2.2.2 hr.2.2 hbc i.isLt
      have vb : Valid K.dim W (b.map ℓ) := valid_of_map hr.2.1 fun n hn =>
        hb n (by simp only [CTree.legs]; exact List.mem_append_right _ (List.mem_append_right _ hn))
      have va : Valid K.dim W (a.map ℓ).reverse := by
        have e : a.reverse.map ltr = W.map flipLetter := by
          rw [List.map_reverse, hr.1, dualWord_eq_map_flip, List.reverse_reverse]
        have v' : Valid K.dim (W.map flipLetter) (a.reverse.map ℓ) := valid_of_map e fun n hn =>
          hb n (by simp only [CTree.legs]; exact List.mem_append_left _ (List.mem_reverse.mp hn))
        rw [← List.map_reverse]
        exact valid_map_flip v'
      simp only [CTree.val]
      rw [Finset.sum_congr rfl fun i _ => by rw [ih i], ← Finset.sum_mul,
        wordBlock_rowSum M W hwf.2.2.1 p hp _ _ va vb]
      have hl := CTree.ghost_length (g := c) h hwf.2.2.2
      have key : (c.ghostSecond.map ℓ ++ b.map ℓ = (c.ghostFirst.map ℓ).reverse ++ (a.map ℓ).reverse) ↔
          (c.ghostSecond.map ℓ = (c.ghostFirst.map ℓ).reverse ∧ (a.map ℓ).reverse = b.map ℓ) :=
        ⟨fun h' => let hh := List.append_inj h' (by simp [hl]); ⟨hh.1, hh.2.symm⟩,
          fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
      unfold CTree.cupInd
      simp only [CTree.ghostFirst, CTree.ghostSecond, List.map_append, List.reverse_append, key]
      split_ifs <;> simp_all

/-! ### The first ghost child of a tree -/

mutual
/-- A tree has a ghost child somewhere. -/
def CTree.hasGhost : CTree → Bool
  | .copy cs => cs.hasGhost
  | .strip _ _ _ c => c.hasGhost
  | .decoder _ _ => false
  | .leaf _ => false

/-- A forest has a ghost member or a ghost child somewhere. -/
def CForest.hasGhost : CForest → Bool
  | .nil => false
  | .cons t rest => t.isGhost || t.hasGhost || rest.hasGhost
end

mutual
/-- **The tree with its first ghost child removed.** -/
def CTree.dropGhost : CTree → CTree
  | .copy cs => .copy cs.dropGhost
  | .strip W a b c => .strip W a b c.dropGhost
  | .decoder d a => .decoder d a
  | .leaf k => .leaf k

/-- The forest with its first ghost removed. -/
def CForest.dropGhost : CForest → CForest
  | .nil => .nil
  | .cons t rest =>
      if t.isGhost then rest else if t.hasGhost then .cons t.dropGhost rest else .cons t rest.dropGhost
end

mutual
/-- **The first ghost child of a tree.** -/
def CTree.theGhost : CTree → CTree
  | .copy cs => cs.theGhost
  | .strip _ _ _ c => c.theGhost
  | .decoder _ _ => .copy .nil
  | .leaf _ => .copy .nil

/-- The first ghost of a forest. -/
def CForest.theGhost : CForest → CTree
  | .nil => .copy .nil
  | .cons t rest => if t.isGhost then t else if t.hasGhost then t.theGhost else rest.theGhost
end

theorem CForest.hasGhost_cons {t : CTree} {rest : CForest} :
    (CForest.cons t rest).hasGhost = true ↔ t.isGhost = true ∨ t.hasGhost = true ∨ rest.hasGhost = true := by
  simp [CForest.hasGhost, Bool.or_eq_true, or_assoc]

mutual
theorem CTree.theGhost_isGhost : ∀ {t : CTree}, t.hasGhost = true → t.theGhost.isGhost = true
  | .copy cs, h => CForest.theGhost_isGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.theGhost_isGhost (t := c) h
  | .decoder _ _, h => by simp [CTree.hasGhost] at h
  | .leaf _, h => by simp [CTree.hasGhost] at h

theorem CForest.theGhost_isGhost : ∀ {cs : CForest}, cs.hasGhost = true → cs.theGhost.isGhost = true
  | .nil, h => by simp [CForest.hasGhost] at h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.theGhost, h₁, ↓reduceIte]
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.theGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact CTree.theGhost_isGhost h₂
        · have h₃ : rest.hasGhost = true := by
            rcases CForest.hasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          simp only [CForest.theGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact CForest.theGhost_isGhost h₃
end

mutual
/-- **The contour around the first ghost**: the contour of the ghost is a block of the contour, and the tree without
it has the contour with the block removed. -/
theorem CTree.items_dropGhost : ∀ {t : CTree}, t.hasGhost = true →
    ∃ X Z : List Item, t.items = X ++ t.theGhost.items ++ Z ∧ t.dropGhost.items = X ++ Z
  | .copy cs, h => by
      obtain ⟨X, Z, e₁, e₂⟩ := CForest.items_dropGhost (cs := cs) h
      exact ⟨X, Z, e₁, e₂⟩
  | .strip W a b c, h => by
      obtain ⟨X, Z, e₁, e₂⟩ := CTree.items_dropGhost (t := c) h
      refine ⟨a.map Sum.inl ++ X, Z ++ b.map Sum.inl, ?_, ?_⟩
      · simp only [CTree.items, CTree.theGhost, e₁, List.append_assoc]
      · simp only [CTree.items, CTree.dropGhost, e₂, List.append_assoc]
  | .decoder _ _, h => by simp [CTree.hasGhost] at h
  | .leaf _, h => by simp [CTree.hasGhost] at h

theorem CForest.items_dropGhost : ∀ {cs : CForest}, cs.hasGhost = true →
    ∃ X Z : List Item, cs.items = X ++ cs.theGhost.items ++ Z ∧ cs.dropGhost.items = X ++ Z
  | .nil, h => by simp [CForest.hasGhost] at h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · refine ⟨[], rest.items, ?_, ?_⟩
        · simp [CForest.items, CForest.theGhost, h₁]
        · simp [CForest.dropGhost, h₁]
      · by_cases h₂ : t.hasGhost = true
        · obtain ⟨X, Z, e₁, e₂⟩ := CTree.items_dropGhost (t := t) h₂
          refine ⟨X, Z ++ rest.items, ?_, ?_⟩
          · simp [CForest.items, CForest.theGhost, h₁, h₂, e₁]
          · simp [CForest.items, CForest.dropGhost, h₁, h₂, e₂]
        · have h₃ : rest.hasGhost = true := by
            rcases CForest.hasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          obtain ⟨X, Z, e₁, e₂⟩ := CForest.items_dropGhost (cs := rest) h₃
          refine ⟨t.items ++ X, Z, ?_, ?_⟩
          · simp [CForest.items, CForest.theGhost, h₁, h₂, e₁]
          · simp [CForest.items, CForest.dropGhost, h₁, h₂, e₂]
end

mutual
theorem CTree.leaves_dropGhost : ∀ t : CTree, t.dropGhost.leaves = t.leaves
  | .copy cs => by simp only [CTree.dropGhost, CTree.leaves, CForest.leaves_dropGhost cs]
  | .strip _ _ _ c => by simp only [CTree.dropGhost, CTree.leaves, CTree.leaves_dropGhost c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.leaves_dropGhost : ∀ cs : CForest, cs.dropGhost.leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
      by_cases h₁ : t.isGhost = true
      · simp [CForest.dropGhost, h₁, CForest.leaves, CTree.leaves_ghost h₁]
      · by_cases h₂ : t.hasGhost = true
        · simp [CForest.dropGhost, h₁, h₂, CForest.leaves, CTree.leaves_dropGhost t]
        · simp [CForest.dropGhost, h₁, h₂, CForest.leaves, CForest.leaves_dropGhost rest]
end

mutual
theorem CTree.wf_dropGhost : ∀ {t : CTree}, t.WF K letters → t.dropGhost.WF K letters
  | .copy cs, h => CForest.wf_dropGhost (cs := cs) h
  | .strip _ _ _ c, h => ⟨h.1, h.2.1, h.2.2.1, CTree.wf_dropGhost (t := c) h.2.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.wf_dropGhost : ∀ {cs : CForest}, cs.WF K letters → cs.dropGhost.WF K letters
  | .nil, h => h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.dropGhost, h₁, ↓reduceIte]; exact h.2
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.dropGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact ⟨CTree.wf_dropGhost h.1, h.2⟩
        · simp only [CForest.dropGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h.1, CForest.wf_dropGhost h.2⟩
end

mutual
theorem CTree.wf_theGhost : ∀ {t : CTree}, t.WF K letters → t.theGhost.WF K letters
  | .copy cs, h => CForest.wf_theGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.wf_theGhost (t := c) h.2.2.2
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.wf_theGhost : ∀ {cs : CForest}, cs.WF K letters → cs.theGhost.WF K letters
  | .nil, _ => trivial
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.theGhost, h₁, ↓reduceIte]; exact h.1
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.theGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact CTree.wf_theGhost h.1
        · simp only [CForest.theGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact CForest.wf_theGhost h.2
end

mutual
theorem CTree.decsIn_dropGhost {dd : List ℕ} : ∀ {t : CTree}, t.DecsIn dd → t.dropGhost.DecsIn dd
  | .copy cs, h => CForest.decsIn_dropGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.decsIn_dropGhost (t := c) h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.decsIn_dropGhost {dd : List ℕ} : ∀ {cs : CForest}, cs.DecsIn dd → cs.dropGhost.DecsIn dd
  | .nil, h => h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.dropGhost, h₁, ↓reduceIte]; exact h.2
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.dropGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact ⟨CTree.decsIn_dropGhost h.1, h.2⟩
        · simp only [CForest.dropGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h.1, CForest.decsIn_dropGhost h.2⟩
end

mutual
theorem CTree.nodesRead_dropGhost {ltr : ℕ → Letter} : ∀ {t : CTree}, t.NodesRead K ltr →
    t.dropGhost.NodesRead K ltr
  | .copy cs, h => CForest.nodesRead_dropGhost (cs := cs) h
  | .strip _ _ _ c, h => ⟨h.1, h.2.1, CTree.nodesRead_dropGhost (t := c) h.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.nodesRead_dropGhost {ltr : ℕ → Letter} : ∀ {cs : CForest}, cs.NodesRead K ltr →
    cs.dropGhost.NodesRead K ltr
  | .nil, h => h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.dropGhost, h₁, ↓reduceIte]; exact h.2
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.dropGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact ⟨CTree.nodesRead_dropGhost h.1, h.2⟩
        · simp only [CForest.dropGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h.1, CForest.nodesRead_dropGhost h.2⟩
end

mutual
theorem CTree.nodesRead_theGhost {ltr : ℕ → Letter} : ∀ {t : CTree}, t.NodesRead K ltr →
    t.theGhost.NodesRead K ltr
  | .copy cs, h => CForest.nodesRead_theGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.nodesRead_theGhost (t := c) h.2.2
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.nodesRead_theGhost {ltr : ℕ → Letter} : ∀ {cs : CForest}, cs.NodesRead K ltr →
    cs.theGhost.NodesRead K ltr
  | .nil, _ => trivial
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.theGhost, h₁, ↓reduceIte]; exact h.1
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.theGhost, h₁, h₂, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
          exact CTree.nodesRead_theGhost h.1
        · simp only [CForest.theGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          exact CForest.nodesRead_theGhost h.2
end

/-- The legs around the first ghost. -/
theorem CTree.legs_dropGhost {t : CTree} (h : t.hasGhost = true) :
    ∃ X Z : List ℕ, t.legs = X ++ t.theGhost.legs ++ Z ∧ t.dropGhost.legs = X ++ Z := by
  obtain ⟨X, Z, e₁, e₂⟩ := CTree.items_dropGhost h
  refine ⟨X.filterMap Sum.getLeft?, Z.filterMap Sum.getLeft?, ?_, ?_⟩
  · rw [CTree.legs_eq_items, CTree.legs_eq_items t.theGhost, e₁, List.filterMap_append, List.filterMap_append]
  · rw [CTree.legs_eq_items, e₂, List.filterMap_append]

theorem CForest.legs_dropGhost {cs : CForest} (h : cs.hasGhost = true) :
    ∃ X Z : List ℕ, cs.legs = X ++ cs.theGhost.legs ++ Z ∧ cs.dropGhost.legs = X ++ Z := by
  have := CTree.legs_dropGhost (t := .copy cs) h
  simpa only [CTree.legs, CTree.dropGhost, CTree.theGhost] using this

mutual
/-- **The tensor of a tree splits off its first ghost** at every colour below `q`, the legs within their dimensions. -/
theorem CTree.val_dropGhost (M : MagicBlocks K.dim letters K.q K.pass) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) :
    ∀ {t : CTree}, t.hasGhost = true → t.WF K letters → t.NodesRead K ltr →
      (∀ n ∈ t.legs, ℓ n < K.dim (ltr n).1) → ∀ {p : ℕ}, p < K.q →
        t.val K p κ ℓ = t.dropGhost.val K p κ ℓ * t.theGhost.cupInd ℓ
  | .copy cs, h, hwf, hr, hb, p, hp => by
      simp only [CTree.val, CTree.dropGhost, CTree.theGhost]
      exact CForest.val_dropGhost M ltr κ ℓ (cs := cs) h hwf hr (by simpa only [CTree.legs] using hb) hp
  | .strip W a b c, h, hwf, hr, hb, p, hp => by
      have hbc : ∀ n ∈ c.legs, ℓ n < K.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [CTree.legs]; exact List.mem_append_right _ (List.mem_append_left _ hn))
      simp only [CTree.val, CTree.dropGhost, CTree.theGhost]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [CTree.val_dropGhost M ltr κ ℓ (t := c) h hwf.2.2.2 hr.2.2 hbc i.isLt, mul_assoc]
  | .decoder _ _, h, _, _, _, _, _ => by simp [CTree.hasGhost] at h
  | .leaf _, h, _, _, _, _, _ => by simp [CTree.hasGhost] at h

theorem CForest.val_dropGhost (M : MagicBlocks K.dim letters K.q K.pass) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) :
    ∀ {cs : CForest}, cs.hasGhost = true → cs.WF K letters → cs.NodesRead K ltr →
      (∀ n ∈ cs.legs, ℓ n < K.dim (ltr n).1) → ∀ {p : ℕ}, p < K.q →
        cs.val K p κ ℓ = cs.dropGhost.val K p κ ℓ * cs.theGhost.cupInd ℓ
  | .nil, h, _, _, _, _, _ => by simp [CForest.hasGhost] at h
  | .cons t rest, h, hwf, hr, hb, p, hp => by
      have hbt : ∀ n ∈ t.legs, ℓ n < K.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [CForest.legs]; exact List.mem_append_left _ hn)
      have hbr : ∀ n ∈ rest.legs, ℓ n < K.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [CForest.legs]; exact List.mem_append_right _ hn)
      by_cases h₁ : t.isGhost = true
      · simp only [CForest.val, CForest.dropGhost, CForest.theGhost, h₁, ↓reduceIte]
        rw [CTree.val_ghost M ltr κ ℓ h₁ hwf.1 hr.1 hbt hp, mul_comm]
      · by_cases h₂ : t.hasGhost = true
        · simp only [CForest.val, CForest.dropGhost, CForest.theGhost, h₁, h₂, ↓reduceIte, ↓reduceIte,
            Bool.false_eq_true]
          rw [CTree.val_dropGhost M ltr κ ℓ h₂ hwf.1 hr.1 hbt hp]
          ring
        · have h₃ : rest.hasGhost = true := by
            rcases CForest.hasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          simp only [CForest.val, CForest.dropGhost, CForest.theGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
          rw [CForest.val_dropGhost M ltr κ ℓ h₃ hwf.2 hr.2 hbr hp]
          ring
end

/-! ### Capping a map at a block of its legs -/

/-- **The map `R` capped at the legs `gl`** of a ghost read in `L` (from their first position), the first sides
carrying the word `Y`: the sum over the assignments `a` of `Y` of `R` read with `a` and `a` reversed at the block. When
`L` reads none of `gl`, the map is kept. -/
def ghostCap (dim : ℕ → ℕ) (Y : Word) (gl L : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  if gl.any (fun n => decide (n ∈ L)) then
    fun l => sumOver dim Y fun a => R (l.take (L.findIdx fun n => decide (n ∈ gl)) ++ a ++ a.reverse ++
      l.drop (L.findIdx fun n => decide (n ∈ gl)))
  else R

/-- **The cups of a block summed into a map**: summing the names of a block `first ++ second` (the second sides the
dual word of the first) against the cups of the block caps the map at the block. -/
theorem sumVars_cap (dim : ℕ → ℕ) (ltr : ℕ → Letter) {first second : List ℕ} (hnd : (first ++ second).Nodup)
    {Y : Word} (h₁ : first.map ltr = Y) (h₂ : second.map ltr = WordNode.dualWord Y) {u v : List ℕ}
    (hu : ∀ n ∈ u, n ∉ first ++ second) (hv : ∀ n ∈ v, n ∉ first ++ second) (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun n => dim (ltr n).1) (first ++ second)
        (fun ℓ' => (if second.map ℓ' = (first.map ℓ').reverse then 1 else 0) * R ((u ++ first ++ second ++ v).map ℓ'))
        ℓ =
      sumOver dim Y (fun a => R (u.map ℓ ++ a ++ a.reverse ++ v.map ℓ)) := by
  rw [sumVars_eq_sumOver dim ltr, List.map_append, h₁, h₂, sumOver_append_words]
  refine sumOver_congr dim Y fun a va => ?_
  have la : a.length = first.length := by rw [← va.length_eq, ← h₁, List.length_map]
  have key : ∀ y : List ℕ, Valid dim (WordNode.dualWord Y) y →
      (if second.map (assign ℓ (first ++ second) (a ++ y)) =
          (first.map (assign ℓ (first ++ second) (a ++ y))).reverse then (1 : ℂ) else 0) *
        R ((u ++ first ++ second ++ v).map (assign ℓ (first ++ second) (a ++ y))) =
      (if y = a.reverse then 1 else 0) * R (u.map ℓ ++ a ++ y ++ v.map ℓ) := by
    intro y vy
    have ly : y.length = second.length := by rw [← vy.length_eq, ← h₂, List.length_map]
    have hm := map_assign ℓ (first ++ second) (a ++ y) hnd (by simp [la, ly])
    rw [List.map_append] at hm
    obtain ⟨e₁, e₂⟩ := List.append_inj hm (by simp [la])
    have eu : u.map (assign ℓ (first ++ second) (a ++ y)) = u.map ℓ :=
      List.map_congr_left fun n hn => assign_of_not_mem ℓ _ _ (hu n hn)
    have ev : v.map (assign ℓ (first ++ second) (a ++ y)) = v.map ℓ :=
      List.map_congr_left fun n hn => assign_of_not_mem ℓ _ _ (hv n hn)
    simp only [List.map_append, e₁, e₂, eu, ev]
  rw [sumOver_congr dim _ key]
  exact sumOver_reverse_delta dim Y a va (fun y => R (u.map ℓ ++ a ++ y ++ v.map ℓ))

/-! ### The first ghost of a state -/

section State

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The vertex records with the first ghost of the first tree that holds one removed. -/
def ghostVerts : List (VRec D) → List (VRec D)
  | [] => []
  | v :: vs => if v.tree.hasGhost then ⟨v.root, v.ds, v.tree.dropGhost⟩ :: vs else v :: ghostVerts vs

/-- The first ghost of the records. -/
def ghostOf : List (VRec D) → CTree
  | [] => .copy .nil
  | v :: vs => if v.tree.hasGhost then v.tree.theGhost else ghostOf vs

theorem ghostVerts_split : ∀ {vs : List (VRec D)}, (∃ v ∈ vs, v.tree.hasGhost = true) →
    ∃ (pre post : List (VRec D)) (v : VRec D), vs = pre ++ v :: post ∧ v.tree.hasGhost = true ∧
      ghostVerts vs = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post ∧ ghostOf vs = v.tree.theGhost
  | [], h => by simp at h
  | v :: vs, h => by
      by_cases hv : v.tree.hasGhost = true
      · exact ⟨[], vs, v, rfl, hv, by simp [ghostVerts, hv], by simp [ghostOf, hv]⟩
      · have h' : ∃ u ∈ vs, u.tree.hasGhost = true := by
          obtain ⟨u, hu, hg⟩ := h
          rcases List.mem_cons.mp hu with rfl | hu
          · exact absurd hg hv
          · exact ⟨u, hu, hg⟩
        obtain ⟨pre, post, u, e, hu, e₁, e₂⟩ := ghostVerts_split h'
        refine ⟨v :: pre, post, u, by rw [e]; rfl, hu, ?_, ?_⟩
        · simp only [ghostVerts, hv, Bool.false_eq_true, ↓reduceIte, e₁, List.cons_append]
        · simp only [ghostOf, hv, Bool.false_eq_true, ↓reduceIte, e₂]

theorem ghostVerts_none : ∀ {vs : List (VRec D)}, (∀ v ∈ vs, v.tree.hasGhost = false) →
    ghostVerts vs = vs ∧ ghostOf vs = .copy .nil
  | [], _ => ⟨rfl, rfl⟩
  | v :: vs, h => by
      have hv := h v List.mem_cons_self
      obtain ⟨e₁, e₂⟩ := ghostVerts_none (vs := vs) fun u hu => h u (List.mem_cons_of_mem _ hu)
      exact ⟨by simp [ghostVerts, hv, e₁], by simp [ghostOf, hv, e₂]⟩

/-- **The items kept when the legs `gl` are removed.** -/
def ghostKeep (gl : List ℕ) : Item → Bool
  | .inl n => !decide (n ∈ gl)
  | .inr _ => true

theorem ghostKeep_map_inl {gl a : List ℕ} (h : ∀ n ∈ a, n ∉ gl) :
    (a.map (Sum.inl : ℕ → Item)).filter (ghostKeep gl) = a.map Sum.inl := by
  induction a with
  | nil => rfl
  | cons n a ih =>
      simp only [List.map_cons, List.filter_cons, ghostKeep, h n List.mem_cons_self, decide_false, Bool.not_false,
        ↓reduceIte, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

theorem ghostKeep_map_inl_all {gl a : List ℕ} (h : ∀ n ∈ a, n ∈ gl) :
    (a.map (Sum.inl : ℕ → Item)).filter (ghostKeep gl) = [] := by
  induction a with
  | nil => rfl
  | cons n a ih =>
      simp only [List.map_cons, List.filter_cons, ghostKeep, h n List.mem_cons_self, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

theorem itemLegs_filter_ghostKeep (gl : List ℕ) (l : List Item) :
    itemLegs (l.filter (ghostKeep gl)) = (itemLegs l).filter fun n => !decide (n ∈ gl) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      unfold itemLegs at ih ⊢
      cases x with
      | inl n =>
          by_cases hn : n ∈ gl
          · rw [List.filter_cons_of_neg (by simp [ghostKeep, hn]), List.filterMap_cons_some (f := Sum.getLeft?) (a := Sum.inl n) (b := n) rfl,
              List.filter_cons_of_neg (by simp [hn])]
            exact ih
          · rw [List.filter_cons_of_pos (by simp [ghostKeep, hn]), List.filterMap_cons_some (f := Sum.getLeft?) (a := Sum.inl n) (b := n) rfl,
              List.filterMap_cons_some (f := Sum.getLeft?) (a := Sum.inl n) (b := n) rfl, List.filter_cons_of_pos (by simp [hn]), ih]
      | inr k =>
          rw [List.filter_cons_of_pos (by simp [ghostKeep]), List.filterMap_cons_none (f := Sum.getLeft?) (a := Sum.inr k) rfl,
            List.filterMap_cons_none (f := Sum.getLeft?) (a := Sum.inr k) rfl]
          exact ih

/-- The decorations with the legs `gl` removed from the contents of the white corners. -/
def Deco.dropSeg (dc : Deco D) (gl : List ℕ) : Deco D :=
  ⟨dc.right, dc.shore, dc.cname, fun d => (dc.seg d).filter (ghostKeep gl), dc.fringes⟩

theorem Deco.dropSeg_chain (dc : Deco D) {gl : List ℕ} (p : D) :
    ∀ ds : List D, (∀ w ∈ ds, ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ gl) →
      (dc.dropSeg gl).chain p ds = (dc.chain p ds).filter (ghostKeep gl)
  | [], _ => rfl
  | w :: ws, hf => by
      show (dc.dropSeg gl).chain w ws ++ (dc.dropSeg gl).entry w p = _
      rw [Deco.dropSeg_chain dc w ws fun w' hw' => hf w' (List.mem_cons_of_mem _ hw')]
      show _ ++ ((dc.fringeLegs (dc.right w)).map Sum.inl ++ (dc.seg (dc.right p)).filter (ghostKeep gl)) =
        (dc.chain w ws ++ ((dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right p))).filter (ghostKeep gl)
      rw [List.filter_append, List.filter_append, ghostKeep_map_inl (hf w List.mem_cons_self)]

theorem Deco.dropSeg_reading (dc : Deco D) {gl : List ℕ} {ds : List D}
    (hf : ∀ w ∈ ds, ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ gl) :
    (dc.dropSeg gl).reading ds = (dc.reading ds).filter (ghostKeep gl) := by
  unfold Deco.reading
  cases ds.getLast? with
  | none => rfl
  | some g => exact dc.dropSeg_chain g ds hf

/-- **An item of the reading of a face** is a fringe leg along the edge of one of its darts, or an item of the
contents of the white corner at `right w'` for one of its darts `w'`. -/
theorem Deco.mem_chain' (dc : Deco D) {x : Item} (p : D) : ∀ {ds : List D}, x ∈ dc.chain p ds →
    (∃ w ∈ ds, x ∈ (dc.fringeLegs (dc.right w)).map Sum.inl) ∨ ∃ w', (w' = p ∨ w' ∈ ds) ∧ x ∈ dc.seg (dc.right w')
  | [], h => by simp [Deco.chain] at h
  | w :: ws, h => by
      simp only [Deco.chain, List.mem_append, Deco.entry] at h
      rcases h with h | h | h
      · rcases Deco.mem_chain' dc w h with ⟨w₁, hw₁, hx⟩ | ⟨w', hw', hx⟩
        · exact Or.inl ⟨w₁, List.mem_cons_of_mem _ hw₁, hx⟩
        · refine Or.inr ⟨w', ?_, hx⟩
          rcases hw' with rfl | hw'
          · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ hw')
      · exact Or.inl ⟨w, List.mem_cons_self, h⟩
      · exact Or.inr ⟨p, Or.inl rfl, h⟩

theorem Deco.mem_reading' (dc : Deco D) {x : Item} {ds : List D} (h : x ∈ dc.reading ds) :
    (∃ w ∈ ds, x ∈ (dc.fringeLegs (dc.right w)).map Sum.inl) ∨ ∃ w' ∈ ds, x ∈ dc.seg (dc.right w') := by
  unfold Deco.reading at h
  cases hg : ds.getLast? with
  | none => rw [hg] at h; simp at h
  | some g =>
      rw [hg] at h
      rcases dc.mem_chain' g h with h | ⟨w', hw', hx⟩
      · exact Or.inl h
      · refine Or.inr ⟨w', ?_, hx⟩
        rcases hw' with rfl | hw'
        · exact List.mem_of_getLast? hg
        · exact hw'

namespace OState

/-- The legs of the first ghost of the state. -/
def ghostLegs (st : OState D) : List ℕ := (ghostOf st.verts).legs

/-- The word of the first sides of the first ghost of the state. -/
def ghostY (st : OState D) : Word := (ghostOf st.verts).ghostWord

/-- **The outer map capped at the first ghost**, read on the outer reading with the ghost legs removed. -/
def ghostOuter (Kt : OpenKit) (st : OState D) : List ℕ → ℂ :=
  match st.pieces with
  | [.face ds] =>
      rotMap (ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading ds))
          (rotMap st.outerMap 0 (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1))))
        (legShift ((st.deco.reading ds).filter (ghostKeep st.ghostLegs))
          (((st.deco.reading ds).filter (ghostKeep st.ghostLegs)).idxOf (Sum.inr markOne) + 1)) 0
  | _ => st.outerMap

/-- **The state with its first ghost removed** (the first ghost child of the first tree holding one): the ghost
leaves its tree, its legs leave the contents of the white corners and the summed legs, and the region map reading
them (an inner white face or the outer map) is capped at them. -/
def dropGhost₁ (Kt : OpenKit) (st : OState D) : OState D :=
  { st with
    verts := ghostVerts st.verts
    seg := fun d => (st.seg d).filter (ghostKeep st.ghostLegs)
    whites := st.whites.map fun w =>
      ⟨w.ds, ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading w.ds)) w.R⟩
    outerMap := st.ghostOuter Kt
    legs := st.legs.filter fun n => !decide (n ∈ st.ghostLegs) }

theorem dropGhost₁_deco (Kt : OpenKit) (st : OState D) :
    (st.dropGhost₁ Kt).deco = st.deco.dropSeg st.ghostLegs := rfl

end OState

end State

/-! ### Where the first ghost lies -/

section Locate

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A block without the item `m` in a list split at `m` lies on one side of it. -/
theorem block_side {X blk Z S T : List Item} {m : Item} (h : X ++ blk ++ Z = S ++ m :: T) (hm : m ∉ blk) :
    (∃ Q, S = X ++ blk ++ Q) ∨ ∃ X', T = X' ++ blk ++ Z := by
  rcases List.append_eq_append_iff.mp h with ⟨a', e₁, e₂⟩ | ⟨c', e₁, e₂⟩
  · exact Or.inl ⟨a', e₁⟩
  · rcases c' with _ | ⟨m', c''⟩
    · exact Or.inl ⟨[], by simpa using e₁.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at e₂
      obtain ⟨rfl, rfl⟩ := e₂
      rcases List.append_eq_append_iff.mp e₁ with ⟨a', -, e₃⟩ | ⟨c₁, -, e₃⟩
      · exact absurd (by rw [e₃]; simp) hm
      · rcases c₁ with _ | ⟨m₁, c₂⟩
        · exact absurd (by rw [List.nil_append] at e₃; rw [← e₃]; simp) hm
        · simp only [List.cons_append, List.cons.injEq] at e₃
          obtain ⟨-, rfl⟩ := e₃
          exact Or.inr ⟨c₂, by simp⟩

/-- **A block of legs in the contour of alternating corners** lies in the contents of one white corner. -/
theorem block_in_corner {black : D → Bool} {ci : D → List Item}
    (hb : ∀ x, black x = true → ∃ k, ci x = [Sum.inr k]) :
    ∀ (ds : List D), AltDarts black ds → ∀ {X Z blk : List Item}, (∀ x ∈ blk, ∃ n, x = Sum.inl n) →
      (ds.map ci).flatten = X ++ blk ++ Z → ∃ e ∈ ds, black e = false ∧ ∃ P Q, ci e = P ++ blk ++ Q
  | [], h, _, _, _, _, _ => absurd h id
  | [w], h, X, Z, blk, _, e => ⟨w, List.mem_singleton_self w, h, X, Z, by simpa using e⟩
  | w :: b :: rest, h, X, Z, blk, hl, e => by
      obtain ⟨k, hk⟩ := hb b h.2.1
      have e' : X ++ blk ++ Z = ci w ++ Sum.inr k :: (rest.map ci).flatten := by
        rw [← e]; simp [hk]
      have hm : Sum.inr k ∉ blk := fun hm => by
        obtain ⟨n, hn⟩ := hl _ hm
        cases hn
      rcases block_side e' hm with ⟨Q, hQ⟩ | ⟨X', hX'⟩
      · exact ⟨w, List.mem_cons_self, h.1, X, Q, hQ⟩
      · obtain ⟨e₀, he₀, hb₀, P, Q, hPQ⟩ := block_in_corner hb rest h.2.2 hl hX'
        exact ⟨e₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he₀), hb₀, P, Q, hPQ⟩

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st)

include hu in
/-- **The corners of a vertex alternate** in the unmarked state. -/
theorem uinv_altDarts {v : VRec D} (hv : v ∈ st.verts) : AltDarts st.black v.ds := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) := uinv_vert_cycle hu hv
  have hb : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
  have flip : ∀ x, st.black (st.S.left⁻¹ x) = !st.black x := OState.black_leftInv st
  have chain : StepChain (⇑(st.S.left⁻¹)) (v.root :: v.ds) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v.root :: v.ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  have ne : v.ds ≠ [] := by
    intro e
    have := cyc.apply_mem (List.mem_cons_self (a := v.root) (l := v.ds))
    rw [e, List.mem_singleton] at this
    have hf := flip v.root
    rw [this, hb] at hf
    exact absurd hf (by decide)
  refine altDarts_of_chain flip v.root v.ds hb chain (fun h => ?_) ne
  have hl := cyc.apply_getLast
  rw [List.getLast_cons h] at hl
  have hf := flip (v.ds.getLast h)
  rw [hl, hb] at hf
  cases hc : st.black (v.ds.getLast h)
  · rfl
  · rw [hc] at hf; exact absurd hf (by decide)

include hu in
theorem uinv_objLegs_nodup : st.objLegs.Nodup := hu.legs_obj.nodup_iff.mpr hu.legs_nodup

include hu in
/-- The legs of a tree of the state are summed legs. -/
theorem uinv_tree_legs_mem {v : VRec D} (hv : v ∈ st.verts) {n : ℕ} (hn : n ∈ v.tree.legs) : n ∈ st.legs :=
  hu.legs_obj.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hn⟩)))

include hu in
/-- The legs of the trees and of the fringes are distinct. -/
theorem uinv_legs_split : (st.verts.flatMap fun v => v.tree.legs).Nodup ∧
    ∀ n ∈ st.verts.flatMap (fun v => v.tree.legs), n ∉ st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e := by
  have h := uinv_objLegs_nodup hu
  unfold OState.objLegs at h
  have h₁ := (List.nodup_append.mp h).1
  refine ⟨(List.nodup_append.mp h₁).1, fun n hn hn' => ?_⟩
  exact (List.nodup_append.mp h₁).2.2 n hn n hn' rfl

include hu in
/-- **A white corner lies in the darts of a vertex record.** -/
theorem uinv_white_mem {e : D} (he : st.black e = false) : ∃ u ∈ st.verts, e ∈ u.ds := by
  obtain ⟨p, hp, he'⟩ := List.mem_flatMap.mp (hu.records.vertCover e)
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hp
  rcases List.mem_cons.mp he' with rfl | h
  · have := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
    exact absurd (he.symm.trans this) (by decide)
  · exact ⟨u, hu', h⟩

include hu in
/-- The legs of a white corner are legs of the tree of its vertex. -/
theorem uinv_seg_legs {u : VRec D} (hu' : u ∈ st.verts) {e : D} (he : e ∈ u.ds) (hw : st.black e = false) :
    ∀ n ∈ itemLegs (st.seg e), n ∈ u.tree.legs := by
  intro n hn
  rw [CTree.legs_eq_items, hu.items u hu']
  have : st.seg e = st.cornerItems e := by simp [OState.cornerItems, hw]
  rw [this] at hn
  unfold itemLegs at hn
  obtain ⟨x, hx, hx'⟩ := List.mem_filterMap.mp hn
  exact List.mem_filterMap.mpr ⟨x, List.mem_flatten.mpr ⟨_, List.mem_map_of_mem he, hx⟩, hx'⟩

include hu in
theorem uinv_ds_nodup {u : VRec D} (hu' : u ∈ st.verts) : u.ds.Nodup :=
  (List.nodup_cons.mp (uinv_vert_cycle hu hu').nodup).2

include hu in
/-- **The first ghost of a tree lies in one white corner**, and its legs are read nowhere else: neither around it in
that corner nor in any other white corner. -/
theorem uinv_ghost_locate {pre post : List (VRec D)} {v : VRec D} (hv : st.verts = pre ++ v :: post)
    (hg : v.tree.hasGhost = true) :
    ∃ (e : D) (P Q : List Item), e ∈ v.ds ∧ st.black e = false ∧ st.seg e = P ++ v.tree.theGhost.items ++ Q ∧
      (∀ n ∈ itemLegs P ++ itemLegs Q, n ∉ v.tree.theGhost.legs) ∧
      ∀ e', st.black e' = false → e' ≠ e → ∀ n ∈ itemLegs (st.seg e'), n ∉ v.tree.theGhost.legs := by
  have hvm : v ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  set g := v.tree.theGhost with hgdef
  have hgg : g.isGhost = true := CTree.theGhost_isGhost hg
  obtain ⟨X, Z, eX, -⟩ := CTree.items_dropGhost hg
  have hcorn : (v.ds.map st.cornerItems).flatten = X ++ g.items ++ Z := by rw [← hu.items v hvm, eX]
  have hblk : ∀ x ∈ g.items, ∃ n, x = Sum.inl n := by
    intro x hx
    rw [CTree.items_ghost hgg] at hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨n, rfl⟩
  obtain ⟨e, he, hwe, P, Q, hPQ⟩ := block_in_corner (black := st.black) (ci := st.cornerItems)
    (fun x hx => ⟨st.cname x, by simp [OState.cornerItems, hx]⟩) v.ds (uinv_altDarts hu hvm) hblk hcorn
  have hse : st.seg e = P ++ g.items ++ Q := by
    have : st.cornerItems e = st.seg e := by simp [OState.cornerItems, hwe]
    rw [← this, hPQ]
  -- the legs of the tree of `v` are distinct, corner by corner
  have hlegs : v.tree.legs = v.ds.flatMap fun x => itemLegs (st.cornerItems x) := by
    rw [CTree.legs_eq_items, hu.items v hvm]
    show itemLegs _ = _
    induction v.ds with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, itemLegs_append, ih]
  have hnd : v.tree.legs.Nodup := by
    have h := (uinv_legs_split hu).1
    rw [hv, List.flatMap_append, List.flatMap_cons] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
  have hgl : g.legs = itemLegs g.items := CTree.legs_eq_items g
  have hsegnd : (itemLegs (st.seg e)).Nodup := by
    rw [hlegs] at hnd
    have := (List.nodup_flatMap.mp hnd).1 e he
    have hc : st.cornerItems e = st.seg e := by simp [OState.cornerItems, hwe]
    rwa [hc] at this
  refine ⟨e, P, Q, he, hwe, hse, ?_, ?_⟩
  · intro n hn hng
    rw [hse, itemLegs_append, itemLegs_append] at hsegnd
    rw [hgl] at hng
    rcases List.mem_append.mp hn with hn | hn
    · exact (List.nodup_append.mp (List.nodup_append.mp hsegnd).1).2.2 n hn n hng rfl
    · exact (List.nodup_append.mp hsegnd).2.2 n (List.mem_append_right _ hng) n hn rfl
  · intro e' hwe' hne n hn hng
    have hng' : n ∈ itemLegs (st.seg e) := by
      rw [hse, itemLegs_append, itemLegs_append]
      exact List.mem_append_left _ (List.mem_append_right _ (hgl ▸ hng))
    obtain ⟨u, hu', he'u⟩ := uinv_white_mem hu hwe'
    have hnu := uinv_seg_legs hu hu' he'u hwe' n hn
    have hnv := uinv_seg_legs hu hvm he hwe n hng'
    rw [hv] at hu'
    rcases List.mem_append.mp hu' with hu' | hu'
    · have h := (uinv_legs_split hu).1
      rw [hv, List.flatMap_append, List.flatMap_cons] at h
      exact (List.nodup_append.mp h).2.2 n (List.mem_flatMap.mpr ⟨u, hu', hnu⟩) n
        (List.mem_append_left _ hnv) rfl
    · rcases List.mem_cons.mp hu' with rfl | hu'
      · rw [hlegs] at hnd
        have hpw := (List.nodup_flatMap.mp hnd).2
        have hc : ∀ x, st.black x = false → st.cornerItems x = st.seg x := fun x hx => by
          simp [OState.cornerItems, hx]
        haveI : Std.Symm (fun x y : D => List.Disjoint (itemLegs (st.cornerItems x)) (itemLegs (st.cornerItems y))) :=
          ⟨fun _ _ h => List.Disjoint.symm h⟩
        have hd : List.Disjoint (itemLegs (st.cornerItems e)) (itemLegs (st.cornerItems e')) :=
          hpw.forall he he'u (fun h => hne h.symm)
        rw [hc e hwe, hc e' hwe'] at hd
        exact hd hng' hn
      · have h := (uinv_legs_split hu).1
        rw [hv, List.flatMap_append, List.flatMap_cons] at h
        exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.2 n hnv n (List.mem_flatMap.mpr ⟨u, hu', hnu⟩) rfl

theorem mem_itemLegs' {n : ℕ} {l : List Item} : n ∈ itemLegs l ↔ Sum.inl n ∈ l := by
  unfold itemLegs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    cases x with
    | inl m => simp at e; rw [← e]; exact hx
    | inr _ => simp at e
  · intro h
    exact ⟨_, h, rfl⟩

theorem OState.black_right (st : OState D) (w : D) : st.black (st.S.right w) = st.C.faceColour w := by
  unfold OState.black
  have := st.C.colourAtFace w
  rw [Equiv.Perm.mul_apply] at this
  exact this

/-- **The reading of a face around the corner of the ghost**: a face reading the white corner `e` reads it as one
block of its reading, and around it no leg of `gl`; a face not reading `e` reads no leg of `gl`. -/
theorem face_split (st : OState D) {gl : List ℕ} {e : D}
    (hseg : ∀ e', st.black e' = false → e' ≠ e → ∀ n ∈ itemLegs (st.seg e'), n ∉ gl) {L : List D}
    (hL : L.Nodup) (hcol : ∀ w ∈ L, st.C.faceColour w = false)
    (hfr : ∀ w ∈ L, ∀ n ∈ st.deco.fringeLegs (st.S.right w), n ∉ gl) :
    (st.S.right e ∈ L → ∃ A B, st.deco.reading L = A ++ st.seg e ++ B ∧ ∀ n ∈ itemLegs A ++ itemLegs B, n ∉ gl) ∧
      (st.S.right e ∉ L → ∀ n ∈ itemLegs (st.deco.reading L), n ∉ gl) := by
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  refine ⟨fun hq => ?_, fun hq n hn => ?_⟩
  · obtain ⟨A, B, e₁, e₂⟩ := st.deco.reading_withSeg e [] hL hq (hinv e) fun w' _ h => by
      have h' : st.S.right w' = e := h
      have := congrArg st.S.right h'
      rw [hinv] at this
      exact this
    refine ⟨A, B, e₁, fun n hn hng => ?_⟩
    have hx : Sum.inl n ∈ (st.deco.withSeg e []).reading L := by
      rw [e₂, List.append_nil]
      rw [← itemLegs_append] at hn
      exact List.mem_append.mpr ((List.mem_append.mp (mem_itemLegs'.mp hn)))
    rcases (st.deco.withSeg e []).mem_reading' hx with ⟨w, hw, hx'⟩ | ⟨w', hw', hx'⟩
    · obtain ⟨m, hm, e'⟩ := List.mem_map.mp hx'
      cases e'
      exact hfr w hw n hm hng
    · show False
      change Sum.inl n ∈ Function.update st.seg e [] (st.S.right w') at hx'
      by_cases he : st.S.right w' = e
      · rw [he, Function.update_self] at hx'
        simp at hx'
      · rw [Function.update_of_ne he] at hx'
        exact hseg _ (by rw [OState.black_right]; exact hcol w' hw') he n (mem_itemLegs'.mpr hx') hng
  · intro hng
    rcases st.deco.mem_reading' (mem_itemLegs'.mp hn) with ⟨w, hw, hx'⟩ | ⟨w', hw', hx'⟩
    · obtain ⟨m, hm, e'⟩ := List.mem_map.mp hx'
      cases e'
      exact hfr w hw n hm hng
    · have he : st.S.right w' ≠ e := fun h => hq (by rw [← h, hinv]; exact hw')
      exact hseg _ (by rw [OState.black_right]; exact hcol w' hw') he n (mem_itemLegs'.mpr hx') hng

end Locate

/-! ### The value with the first ghost removed -/

section Facts

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {pre post : List (VRec D)} {v : VRec D} (hv : st.verts = pre ++ v :: post)
  (hg : v.tree.hasGhost = true)

include hv in
theorem ghost_mem_verts : v ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self

include hu hv hg in
/-- The legs of the tree of the ghost: the legs before it, its legs, the legs after it, all distinct, with the
legs of the tree without the ghost. -/
theorem ghost_tree_legs : ∃ X Z : List ℕ, v.tree.legs = X ++ v.tree.theGhost.legs ++ Z ∧
    v.tree.dropGhost.legs = X ++ Z ∧ (X ++ v.tree.theGhost.legs ++ Z).Nodup := by
  obtain ⟨X, Z, e₁, e₂⟩ := CTree.legs_dropGhost hg
  refine ⟨X, Z, e₁, e₂, ?_⟩
  rw [← e₁]
  have h := (uinv_legs_split hu).1
  rw [hv, List.flatMap_append, List.flatMap_cons] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1

include hu hv hg in
theorem ghost_legs_nodup : v.tree.theGhost.legs.Nodup := by
  obtain ⟨X, Z, -, -, h⟩ := ghost_tree_legs hu hv hg
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

include hu hv hg in
theorem ghost_legs_in_tree : ∀ n ∈ v.tree.theGhost.legs, n ∈ v.tree.legs := by
  obtain ⟨X, Z, e, -, -⟩ := ghost_tree_legs hu hv hg
  intro n hn
  rw [e]
  exact List.mem_append_left _ (List.mem_append_right _ hn)

include hu hv hg in
theorem ghost_legs_mem : ∀ n ∈ v.tree.theGhost.legs, n ∈ st.legs := fun n hn =>
  uinv_tree_legs_mem hu (ghost_mem_verts hv) (ghost_legs_in_tree hu hv hg n hn)

include hu hv hg in
theorem ghost_not_drop : ∀ n ∈ v.tree.dropGhost.legs, n ∉ v.tree.theGhost.legs := by
  obtain ⟨X, Z, -, e, h⟩ := ghost_tree_legs hu hv hg
  intro n hn hn'
  rw [e] at hn
  rcases List.mem_append.mp hn with hn | hn
  · exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.2 n hn n hn' rfl
  · exact (List.nodup_append.mp h).2.2 n (List.mem_append_right _ hn') n hn rfl

include hu hv hg in
theorem ghost_not_other : ∀ u ∈ pre ++ post, ∀ n ∈ u.tree.legs, n ∉ v.tree.theGhost.legs := by
  intro u hu' n hn hn'
  have hnv := ghost_legs_in_tree hu hv hg n hn'
  have h := (uinv_legs_split hu).1
  rw [hv, List.flatMap_append, List.flatMap_cons] at h
  rcases List.mem_append.mp hu' with hu' | hu'
  · exact (List.nodup_append.mp h).2.2 n (List.mem_flatMap.mpr ⟨u, hu', hn⟩) n (List.mem_append_left _ hnv) rfl
  · exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.2 n hnv n (List.mem_flatMap.mpr ⟨u, hu', hn⟩) rfl

include hu hv hg in
theorem ghost_not_fringe : ∀ e ∈ st.blacks.flatten, ∀ n ∈ st.deco.fringeLegs e, n ∉ v.tree.theGhost.legs := by
  intro e he n hn hn'
  exact (uinv_legs_split hu).2 n (List.mem_flatMap.mpr ⟨v, ghost_mem_verts hv, ghost_legs_in_tree hu hv hg n hn'⟩)
    (List.mem_flatMap.mpr ⟨e, he, hn⟩)

include hu in
/-- The dart across the edge of a dart of a white face or of the outer face lies in a black face. -/
theorem uinv_right_black {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {w : D}
    (hw : w ∈ L) : st.S.right w ∈ st.blacks.flatten := by
  have hcolw : st.C.faceColour w = false := by
    rcases List.mem_append.mp hL with hL | hL
    · exact (hu.records.whiteCycle L hL).2 w hw
    · exact (hu.records.outerCycle L hL).2 w hw
  have hcol : st.C.faceColour (st.S.right w) = true := by rw [st.C.colourAcrossEdge, hcolw]; rfl
  have cover := hu.records.face_cover (st.S.right w)
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · exact h
  · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
    rw [(hu.records.whiteCycle L' hL').2 _ hw'] at hcol
    exact absurd hcol (by decide)
  · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
    rw [(hu.records.outerCycle L' hL').2 _ hw'] at hcol
    exact absurd hcol (by decide)

include hu in
theorem uinv_face_nodup {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) : L.Nodup := by
  rcases List.mem_append.mp hL with hL | hL
  · exact (hu.records.whiteCycle L hL).1.nodup
  · exact (hu.records.outerCycle L hL).1.nodup

include hu in
theorem uinv_face_white {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    ∀ w ∈ L, st.C.faceColour w = false := by
  rcases List.mem_append.mp hL with hL | hL
  · exact (hu.records.whiteCycle L hL).2
  · exact (hu.records.outerCycle L hL).2

end Facts

section Faces

variable {D : Type} [Fintype D] [DecidableEq D]

theorem filter_ghostKeep_of_free {gl : List ℕ} {l : List Item} (h : ∀ n ∈ itemLegs l, n ∉ gl) :
    l.filter (ghostKeep gl) = l := by
  refine List.filter_eq_self.mpr fun x hx => ?_
  cases x with
  | inl n => simp [ghostKeep, h n (mem_itemLegs'.mpr hx)]
  | inr _ => rfl

theorem ghostCap_of_free (dim : ℕ → ℕ) (Y : Word) {gl L : List ℕ} (h : ∀ n ∈ L, n ∉ gl) (R : List ℕ → ℂ) :
    ghostCap dim Y gl L R = R := by
  unfold ghostCap
  rw [if_neg]
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
  exact fun n hn hnL => h n hnL hn

theorem findIdx_block {gl u w : List ℕ} (hu : ∀ n ∈ u, n ∉ gl) {x : ℕ} (hx : x ∈ gl) (rest : List ℕ) :
    (u ++ x :: rest ++ w).findIdx (fun n => decide (n ∈ gl)) = u.length := by
  rw [List.append_assoc, List.findIdx_append]
  have h₁ : u.findIdx (fun n => decide (n ∈ gl)) = u.length :=
    List.findIdx_eq_length.mpr fun n hn => by simp [hu n hn]
  rw [h₁, if_neg (lt_irrefl _), List.cons_append, List.findIdx_cons]
  simp [hx]

/-- **A face not reading the ghost** keeps its map and its reading, and reads no ghost leg. -/
theorem face_keep (dc : Deco D) (dim : ℕ → ℕ) (Y : Word) {gl : List ℕ} {L : List D}
    (hfr : ∀ w ∈ L, ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ gl) (hfree : ∀ n ∈ itemLegs (dc.reading L), n ∉ gl)
    (R : List ℕ → ℂ) {ℓ ℓ' : ℕ → ℕ} (hℓ : ∀ n, n ∉ gl → ℓ' n = ℓ n) :
    ghostCap dim Y gl (itemLegs (dc.reading L)) R ((itemLegs ((dc.dropSeg gl).reading L)).map ℓ) =
      R ((itemLegs (dc.reading L)).map ℓ') := by
  rw [ghostCap_of_free dim Y hfree, dc.dropSeg_reading hfr, filter_ghostKeep_of_free hfree]
  congr 1
  exact List.map_congr_left fun n hn => (hℓ n (hfree n hn)).symm

/-- **The face reading the ghost** is capped at its block: summing the ghost legs against the cups of the ghost gives
the capped map on the reading without them. -/
theorem face_cap (dc : Deco D) (dim : ℕ → ℕ) (ltr : ℕ → Letter) {g : CTree} (hg : g.isGhost = true)
    (hnd : g.legs.Nodup) (h₁ : g.ghostFirst.map ltr = g.ghostWord)
    (h₂ : g.ghostSecond.map ltr = WordNode.dualWord g.ghostWord) (hne : g.legs ≠ []) {L : List D}
    (hfr : ∀ w ∈ L, ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ g.legs) {A B P Q : List Item}
    (hrd : dc.reading L = A ++ (P ++ g.items ++ Q) ++ B)
    (hfree : ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun n => dim (ltr n).1) g.legs (fun ℓ' => g.cupInd ℓ' * R ((itemLegs (dc.reading L)).map ℓ')) ℓ =
      ghostCap dim g.ghostWord g.legs (itemLegs (dc.reading L)) R ((itemLegs ((dc.dropSeg g.legs).reading L)).map ℓ) := by
  have hgl : g.legs = g.ghostFirst ++ g.ghostSecond := CTree.legs_ghost hg
  have hit : itemLegs g.items = g.ghostFirst ++ g.ghostSecond := by
    rw [CTree.items_ghost hg, itemLegs_map_inl]
  set u := itemLegs A ++ itemLegs P with hu
  set w := itemLegs Q ++ itemLegs B with hw
  have hfu : ∀ n ∈ u, n ∉ g.legs := fun n hn => hfree n (by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_left _ h))
  have hfw : ∀ n ∈ w, n ∉ g.legs := fun n hn => hfree n (by
    rcases List.mem_append.mp hn with h | h
    · exact List.mem_append_right _ (List.mem_append_right _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h))
  have hL : itemLegs (dc.reading L) = u ++ g.ghostFirst ++ g.ghostSecond ++ w := by
    rw [hrd]
    simp only [itemLegs_append, hit, hu, hw, List.append_assoc]
  have hL' : itemLegs ((dc.dropSeg g.legs).reading L) = u ++ w := by
    rw [dc.dropSeg_reading hfr, hrd, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      CTree.items_ghost hg, ghostKeep_map_inl_all (fun n hn => by rw [hgl]; exact hn)]
    have fA := filter_ghostKeep_of_free (gl := g.legs) (l := A) fun n hn => hfree n
      (List.mem_append_left _ (List.mem_append_left _ hn))
    have fB := filter_ghostKeep_of_free (gl := g.legs) (l := B) fun n hn => hfree n
      (List.mem_append_left _ (List.mem_append_right _ hn))
    have fP := filter_ghostKeep_of_free (gl := g.legs) (l := P) fun n hn => hfree n
      (List.mem_append_right _ (List.mem_append_left _ hn))
    have fQ := filter_ghostKeep_of_free (gl := g.legs) (l := Q) fun n hn => hfree n
      (List.mem_append_right _ (List.mem_append_right _ hn))
    rw [fA, fB, fP, fQ]
    simp only [itemLegs_append, List.append_nil, hu, hw, List.append_assoc]
  obtain ⟨x, rest, hxr⟩ : ∃ x rest, g.ghostFirst ++ g.ghostSecond = x :: rest := by
    cases h : g.ghostFirst ++ g.ghostSecond with
    | nil => exact absurd (hgl.trans h) hne
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hk : (itemLegs (dc.reading L)).findIdx (fun n => decide (n ∈ g.legs)) = u.length := by
    rw [hL, List.append_assoc u, hxr]
    exact findIdx_block hfu (by rw [hgl, hxr]; exact List.mem_cons_self) rest
  have hany : g.legs.any (fun n => decide (n ∈ itemLegs (dc.reading L))) = true := by
    rw [List.any_eq_true]
    refine ⟨x, by rw [hgl, hxr]; exact List.mem_cons_self, ?_⟩
    rw [hL, List.append_assoc u, hxr]
    simp
  unfold ghostCap
  rw [if_pos hany, hk, hL']
  simp only [List.map_append, List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]
  have hnd' : (g.ghostFirst ++ g.ghostSecond).Nodup := hgl ▸ hnd
  have := sumVars_cap dim ltr hnd' h₁ h₂ (u := u) (v := w)
    (fun n hn hn' => hfu n hn (hgl ▸ hn')) (fun n hn hn' => hfw n hn (hgl ▸ hn')) R ℓ
  rw [← this, hgl]
  refine sumVars_congr _ _ _ _ _ fun ℓ' => ?_
  rw [hL]
  rfl

/-- **The shape of the face reading the ghost**: its legs are `u`, the ghost legs, `w`; without the ghost they are
`u`, `w`; the capped map caps at the position after `u`. -/
theorem face_cap_shape (dc : Deco D) (dim : ℕ → ℕ) {g : CTree} (hg : g.isGhost = true) (hne : g.legs ≠ [])
    {L : List D} (hfr : ∀ w ∈ L, ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ g.legs) {A B P Q : List Item}
    (hrd : dc.reading L = A ++ (P ++ g.items ++ Q) ++ B)
    (hfree : ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs) :
    ∃ u w : List ℕ, itemLegs (dc.reading L) = u ++ g.ghostFirst ++ g.ghostSecond ++ w ∧
      itemLegs ((dc.dropSeg g.legs).reading L) = u ++ w ∧ (∀ n ∈ u ++ w, n ∉ g.legs) ∧
      ∀ R : List ℕ → ℂ, ghostCap dim g.ghostWord g.legs (itemLegs (dc.reading L)) R =
        fun l => sumOver dim g.ghostWord fun a => R (l.take u.length ++ a ++ a.reverse ++ l.drop u.length) := by
  have hgl : g.legs = g.ghostFirst ++ g.ghostSecond := CTree.legs_ghost hg
  have hit : itemLegs g.items = g.ghostFirst ++ g.ghostSecond := by
    rw [CTree.items_ghost hg, itemLegs_map_inl]
  refine ⟨itemLegs A ++ itemLegs P, itemLegs Q ++ itemLegs B, ?_, ?_, ?_, ?_⟩
  · rw [hrd]
    simp only [itemLegs_append, hit, List.append_assoc]
  · rw [dc.dropSeg_reading hfr, hrd, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      CTree.items_ghost hg, ghostKeep_map_inl_all (fun n hn => by rw [hgl]; exact hn)]
    rw [filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_left _ (List.mem_append_left _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_left _ (List.mem_append_right _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_right _ (List.mem_append_left _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_right _ (List.mem_append_right _ hn)))]
    simp only [itemLegs_append, List.append_nil, List.append_assoc]
  · intro n hn
    simp only [List.mem_append] at hn
    refine hfree n ?_
    simp only [List.mem_append]
    tauto
  · intro R
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, g.ghostFirst ++ g.ghostSecond = x :: rest := by
      cases h : g.ghostFirst ++ g.ghostSecond with
      | nil => exact absurd (hgl.trans h) hne
      | cons x rest => exact ⟨x, rest, rfl⟩
    have hL : itemLegs (dc.reading L) = (itemLegs A ++ itemLegs P) ++ x :: rest ++ (itemLegs Q ++ itemLegs B) := by
      rw [hrd, ← hxr]
      simp only [itemLegs_append, hit, List.append_assoc]
    have hfu : ∀ n ∈ itemLegs A ++ itemLegs P, n ∉ g.legs := fun n hn => hfree n (by
      rcases List.mem_append.mp hn with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ (List.mem_append_left _ h))
    have hk : (itemLegs (dc.reading L)).findIdx (fun n => decide (n ∈ g.legs)) = (itemLegs A ++ itemLegs P).length := by
      rw [hL]
      exact findIdx_block hfu (by rw [hgl, hxr]; exact List.mem_cons_self) rest
    have hany : g.legs.any (fun n => decide (n ∈ itemLegs (dc.reading L))) = true := by
      rw [List.any_eq_true]
      refine ⟨x, by rw [hgl, hxr]; exact List.mem_cons_self, ?_⟩
      rw [hL]
      simp
    unfold ghostCap
    rw [if_pos hany, hk]

end Faces

section Value

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st)

include hu in
/-- The name of the root corner of a vertex is a corner name of the state. -/
theorem uinv_root_corner {u : VRec D} (hu' : u ∈ st.verts) : st.cname u.root ∈ st.corners := by
  have hb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  have hcol : st.C.faceColour (st.S.right u.root) = true := by
    rw [← OState.black_right, hinv]; exact hb
  have hmem : st.S.right u.root ∈ st.blacks.flatten := by
    have cover := hu.records.face_cover (st.S.right u.root)
    simp only [List.flatten_append, List.mem_append] at cover
    rcases cover with (h | h) | h
    · exact h
    · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
      rw [(hu.records.whiteCycle L' hL').2 _ hw'] at hcol
      exact absurd hcol (by decide)
    · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
      rw [(hu.records.outerCycle L' hL').2 _ hw'] at hcol
      exact absurd hcol (by decide)
  refine hu.corners.mem_iff.mpr (List.mem_map.mpr ⟨_, hmem, ?_⟩)
  rw [hinv]

variable {pre post : List (VRec D)} {v : VRec D} (hv : st.verts = pre ++ v :: post) (hg : v.tree.hasGhost = true)
  (hgv : ghostVerts st.verts = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post)
  (hgo : ghostOf st.verts = v.tree.theGhost)

include hu hv hg hgv hgo in
/-- **The trees split off the cups of the ghost.** -/
theorem vertexProd_dropGhost (laws : KitLaws Kt letters decs) (κ ℓ ℓ' : ℕ → ℕ)
    (hκ : ∀ n ∈ st.corners, κ n < Kt.q) (hb : ∀ n ∈ st.legs, ℓ' n < Kt.dim (st.ltr n).1)
    (hℓ : ∀ n, n ∉ v.tree.theGhost.legs → ℓ' n = ℓ n) :
    st.frame.vertexProd Kt κ ℓ' = (st.dropGhost₁ Kt).frame.vertexProd Kt κ ℓ * v.tree.theGhost.cupInd ℓ' := by
  have hvm := ghost_mem_verts hv
  have hoth : ∀ u ∈ pre ++ post, st.deco.vertexVal Kt u κ ℓ' = st.deco.vertexVal Kt u κ ℓ := fun u hu' =>
    CTree.val_congr_legs _ _ _ fun n hn => hℓ n (ghost_not_other hu hv hg u hu' n hn)
  obtain ⟨hwf, hword, -⟩ := hu.tree_ok v hvm
  have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
  have hval := CTree.val_dropGhost (laws.magic (st.C.shore v.root)) st.ltr κ ℓ' hg hwf hread
    (fun n hn => hb n (uinv_tree_legs_mem hu hvm hn)) (hκ _ (uinv_root_corner hu hvm))
  have hdrop : v.tree.dropGhost.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ' =
      v.tree.dropGhost.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ :=
    CTree.val_congr_legs _ _ _ fun n hn => hℓ n (ghost_not_drop hu hv hg n hn)
  show (st.verts.map fun u => st.deco.vertexVal Kt u κ ℓ').prod =
    ((ghostVerts st.verts).map fun u => (st.deco.dropSeg st.ghostLegs).vertexVal Kt u κ ℓ).prod * _
  rw [hgv, hv, List.map_append, List.map_append, List.map_cons, List.map_cons, List.prod_append, List.prod_append,
    List.prod_cons, List.prod_cons]
  rw [List.map_congr_left fun u hu' => hoth u (List.mem_append_left _ hu'),
    List.map_congr_left fun u hu' => hoth u (List.mem_append_right _ hu')]
  simp only [Deco.vertexVal, Deco.dropSeg]
  change _ * (v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ' * _) = _
  rw [hval, hdrop]
  simp only [show st.deco.shore = st.C.shore from rfl, show st.deco.cname = st.cname from rfl]
  ring

include hu hv hg in
/-- **The host traces do not read the ghost.** -/
theorem hostProd_dropGhost (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ∉ v.tree.theGhost.legs → ℓ' n = ℓ n) :
    st.frame.hostProd Kt κ ℓ' = (st.dropGhost₁ Kt).frame.hostProd Kt κ ℓ := by
  show (st.blacks.map fun L => Matrix.trace (st.deco.hostWord Kt L κ ℓ')).prod =
    (st.blacks.map fun L => Matrix.trace ((st.deco.dropSeg st.ghostLegs).hostWord Kt L κ ℓ)).prod
  congr 1
  refine List.map_congr_left fun L hL => ?_
  congr 1
  refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, rfl, rfl⟩
  exact fringeMat_congr_legs _ _ fun n hn =>
    hℓ n (ghost_not_fringe hu hv hg e (List.mem_flatten.mpr ⟨L, hL, he⟩) n hn)

variable {ds₀ : List D} (hp : st.pieces = [.face ds₀])

theorem rotMap_rotMap_cancel (G : List ℕ → ℂ) {s : ℕ} {N : List ℕ} (hs : s ≤ N.length) (ℓ : ℕ → ℕ) :
    rotMap (rotMap G s 0) 0 s (N.map ℓ) = G (N.map ℓ) := by
  have h₁ := rotMap_apply (rotMap G s 0) s (Nat.zero_le N.length) ℓ
  have h₂ := rotMap_apply G 0 hs ℓ
  rw [List.rotate_zero] at h₁ h₂
  rw [h₁, h₂]

include hp in
/-- The outer content of a state with one face piece: its outer map read on the reading of the face, rotated. -/
theorem outerVal_face (κ ℓ : ℕ → ℕ) :
    st.frame.outerVal Kt κ ℓ = rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
      ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1)) ((itemLegs (st.deco.reading ds₀)).map ℓ) := by
  unfold Frame.outerVal
  rw [OState.outerReading_face hp]
  have e : st.frame.pieces = [.face ds₀] := hp
  rw [e]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pieceVal, mul_one, one_mul]
  unfold afterMark
  rw [itemLegs_rotate]
  have := rotMap_apply st.outerMap (legShift (st.deco.reading ds₀) ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1))
    (Nat.zero_le (itemLegs (st.deco.reading ds₀)).length) ℓ
  rw [List.rotate_zero] at this
  exact this.symm

include hu hp hv hg hgo in
/-- The outer content with the first ghost removed. -/
theorem outerVal_dropGhost (κ ℓ : ℕ → ℕ) :
    (st.dropGhost₁ Kt).frame.outerVal Kt κ ℓ = ghostCap Kt.dim v.tree.theGhost.ghostWord v.tree.theGhost.legs
      (itemLegs (st.deco.reading ds₀)) (rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
        ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1)))
      ((itemLegs ((st.deco.dropSeg v.tree.theGhost.legs).reading ds₀)).map ℓ) := by
  have hgl : st.ghostLegs = v.tree.theGhost.legs := by unfold OState.ghostLegs; rw [hgo]
  have hY : st.ghostY = v.tree.theGhost.ghostWord := by unfold OState.ghostY; rw [hgo]
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hfr : ∀ w ∈ ds₀, ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ v.tree.theGhost.legs := fun w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hds hw)
  have hp' : (st.dropGhost₁ Kt).pieces = [.face ds₀] := hp
  rw [outerVal_face hp']
  have hrd : (st.dropGhost₁ Kt).deco.reading ds₀ = (st.deco.reading ds₀).filter (ghostKeep v.tree.theGhost.legs) := by
    rw [OState.dropGhost₁_deco, hgl]
    exact st.deco.dropSeg_reading hfr
  have hom : (st.dropGhost₁ Kt).outerMap = st.ghostOuter Kt := rfl
  rw [hom]
  unfold OState.ghostOuter
  rw [hp]
  simp only [hgl, hY]
  rw [hrd, rotMap_rotMap_cancel _ (legShift_le _ _), st.deco.dropSeg_reading hfr]

theorem not_mem_of_flatten_nodup {Ls A B : List (List D)} {L₁ : List D} (h : Ls.flatten.Nodup)
    (e : Ls = A ++ L₁ :: B) {x : D} (hx : x ∈ L₁) : ∀ L ∈ A ++ B, x ∉ L := by
  rw [e, List.flatten_append, List.flatten_cons] at h
  intro L hL hxL
  rcases List.mem_append.mp hL with hL | hL
  · exact (List.nodup_append.mp h).2.2 x (List.mem_flatten.mpr ⟨L, hL, hxL⟩) x (List.mem_append_left _ hx) rfl
  · exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.2 x hx x (List.mem_flatten.mpr ⟨L, hL, hxL⟩) rfl

include hu hp hv hg hgo in
/-- **The faces with the first ghost removed**: summing the ghost legs against the cups of the ghost turns the region
maps and the outer content into those of the state without the ghost. -/
theorem faces_dropGhost (κ ℓ : ℕ → ℕ) :
    sumVars (st.frame.ldim Kt) v.tree.theGhost.legs
        (fun ℓ' => v.tree.theGhost.cupInd ℓ' * (st.frame.regionProd ℓ' * st.frame.outerVal Kt κ ℓ')) ℓ =
      (st.dropGhost₁ Kt).frame.regionProd ℓ * (st.dropGhost₁ Kt).frame.outerVal Kt κ ℓ := by
  set g := v.tree.theGhost with hgdef
  have hgl : st.ghostLegs = g.legs := by unfold OState.ghostLegs; rw [hgo]
  have hY : st.ghostY = g.ghostWord := by unfold OState.ghostY; rw [hgo]
  have hvm := ghost_mem_verts hv
  have hgg : g.isGhost = true := CTree.theGhost_isGhost hg
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hFw : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  have hfr : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ w ∈ L,
      ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ g.legs := fun L hL w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hL hw)
  set R₀ := rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
    ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1)) with hR₀
  have hreg' : (st.dropGhost₁ Kt).frame.regionProd ℓ = (st.whites.map fun w => ghostCap Kt.dim g.ghostWord g.legs
      (itemLegs (st.deco.reading w.ds)) w.R ((itemLegs ((st.deco.dropSeg g.legs).reading w.ds)).map ℓ)).prod := by
    show ((st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading w.ds))
      w.R⟩ : WRec D)).map fun w => w.R ((itemLegs ((st.deco.dropSeg st.ghostLegs).reading w.ds)).map ℓ)).prod = _
    rw [List.map_map, hgl, hY]
    rfl
  rw [hreg', outerVal_dropGhost hu hv hg hgo hp]
  have hlhs : ∀ ℓ' : ℕ → ℕ, st.frame.regionProd ℓ' * st.frame.outerVal Kt κ ℓ' =
      (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod *
        R₀ ((itemLegs (st.deco.reading ds₀)).map ℓ') := fun ℓ' => by
    rw [outerVal_face hp]
    rfl
  simp only [hlhs]
  -- the faces not reading the ghost
  have keepL : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) →
      ∀ (R : List ℕ → ℂ) (ℓ' : ℕ → ℕ), (∀ n, n ∉ g.legs → ℓ' n = ℓ n) →
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
            ((itemLegs ((st.deco.dropSeg g.legs).reading L)).map ℓ) =
          R ((itemLegs (st.deco.reading L)).map ℓ') := fun L hL hfree R ℓ' hℓ =>
    face_keep st.deco Kt.dim g.ghostWord (hfr L hL) hfree R hℓ
  by_cases hne : g.legs = []
  · -- a ghost without legs
    have hfree : ∀ L : List D, ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs := fun L n _ => by simp [hne]
    have hcup : g.cupInd ℓ = 1 := by
      have e := CTree.legs_ghost hgg
      rw [hne] at e
      have h₁ : g.ghostFirst = [] := (List.append_eq_nil_iff.mp e.symm).1
      have h₂ : g.ghostSecond = [] := (List.append_eq_nil_iff.mp e.symm).2
      simp [CTree.cupInd, h₁, h₂]
    rw [hne]
    show g.cupInd ℓ * _ = _
    rw [hcup, one_mul, ← hne, keepL ds₀ hds (hfree ds₀) R₀ ℓ fun _ _ => rfl]
    congr 1
    congr 1
    exact List.map_congr_left fun w hw => (keepL w.ds (hFw w hw) (hfree w.ds) w.R ℓ fun _ _ => rfl).symm
  -- the ghost in its white corner
  obtain ⟨e, P, Q, he, hwe, hse, hPQ, hseg⟩ := uinv_ghost_locate hu hv hg
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  have hqc : st.C.faceColour (st.S.right e) = false := by
    rw [← OState.black_right, hinv]; exact hwe
  obtain ⟨hwf, hword, -⟩ := hu.tree_ok v hvm
  have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
  obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg (CTree.nodesRead_theGhost hread)
  have hnd := ghost_legs_nodup hu hv hg
  have split := fun L (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) =>
    face_split st hseg (uinv_face_nodup hu hL) (uinv_face_white hu hL) (hfr L hL)
  have capL : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.right e ∈ L → ∀ R : List ℕ → ℂ,
      sumVars (st.frame.ldim Kt) g.legs (fun ℓ' => g.cupInd ℓ' * R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ =
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
          ((itemLegs ((st.deco.dropSeg g.legs).reading L)).map ℓ) := by
    intro L hL hq R
    obtain ⟨A, B, hrd, hfAB⟩ := (split L hL).1 hq
    rw [hse] at hrd
    exact face_cap st.deco Kt.dim st.ltr hgg hnd h₁ h₂ hne (hfr L hL) hrd (fun n hn => by
      rcases List.mem_append.mp hn with hn | hn
      · exact hfAB n hn
      · exact hPQ n hn) R ℓ
  have hnodup := hu.records.faceNodup
  have cover := hu.records.face_cover (st.S.right e)
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (hb | hw) | hq₀
  · obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hb
    rw [(hu.records.blackCycle L hL).2 _ hqL] at hqc
    exact absurd hqc (by decide)
  · -- the ghost read by an inner white face
    obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hL
    obtain ⟨W₁, W₂, hW⟩ := List.append_of_mem hw₀
    have hLs : st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces =
        (st.blacks ++ W₁.map (·.ds)) ++ w₀.ds :: (W₂.map (·.ds) ++ [ds₀]) := by
      rw [hW, hp]; simp [facePieces]
    have hnot := not_mem_of_flatten_nodup hnodup hLs hqL
    have hnotW : ∀ w ∈ W₁ ++ W₂, st.S.right e ∉ w.ds := fun w hw' hq => by
      rcases List.mem_append.mp hw' with h | h
      · exact hnot w.ds (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))) hq
      · exact hnot w.ds (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))) hq
    have hnot₀ : st.S.right e ∉ ds₀ := hnot ds₀ (by simp)
    have hwW : ∀ w ∈ W₁ ++ W₂, w ∈ st.whites := fun w hw' => by
      rw [hW]
      rcases List.mem_append.mp hw' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have kw : ∀ w ∈ W₁ ++ W₂, ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ g.legs → ℓ' n = ℓ n) →
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
            ((itemLegs ((st.deco.dropSeg g.legs).reading w.ds)).map ℓ) =
          w.R ((itemLegs (st.deco.reading w.ds)).map ℓ') := fun w hw' ℓ' hℓ =>
      keepL w.ds (hFw w (hwW w hw')) ((split w.ds (hFw w (hwW w hw'))).2 (hnotW w hw')) w.R ℓ' hℓ
    have k₀ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ g.legs → ℓ' n = ℓ n) →
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading ds₀)) R₀
            ((itemLegs ((st.deco.dropSeg g.legs).reading ds₀)).map ℓ) =
          R₀ ((itemLegs (st.deco.reading ds₀)).map ℓ') := fun ℓ' hℓ =>
      keepL ds₀ hds ((split ds₀ hds).2 hnot₀) R₀ ℓ' hℓ
    rw [hW]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    set C₁ := (W₁.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.dropSeg g.legs).reading w.ds)).map ℓ)).prod
    set C₂ := (W₂.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.dropSeg g.legs).reading w.ds)).map ℓ)).prod
    set C₀ := ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading ds₀)) R₀
      ((itemLegs ((st.deco.dropSeg g.legs).reading ds₀)).map ℓ)
    rw [sumVars_congr_on _ g.legs _ (fun ℓ' => (C₁ * C₂ * C₀) *
      (g.cupInd ℓ' * w₀.R ((itemLegs (st.deco.reading w₀.ds)).map ℓ'))) ℓ fun ℓ' hv' => by
        have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
        have e₁ : (W₁.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C₁ := by
          congr 1
          exact List.map_congr_left fun w hw' => (kw w (List.mem_append_left _ hw') ℓ' hℓ).symm
        have e₂ : (W₂.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C₂ := by
          congr 1
          exact List.map_congr_left fun w hw' => (kw w (List.mem_append_right _ hw') ℓ' hℓ).symm
        rw [e₁, e₂, ← k₀ ℓ' hℓ]
        ring]
    rw [sumVars_mul_left, capL w₀.ds (hFw w₀ hw₀) hqL w₀.R]
    ring
  · -- the ghost read by the outer face
    rw [hp] at hq₀
    simp only [facePieces, List.flatten_cons, List.flatten_nil, List.append_nil] at hq₀
    have hLs : st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces =
        (st.blacks ++ st.whites.map (·.ds)) ++ ds₀ :: [] := by
      rw [hp]; simp [facePieces]
    have hnot := not_mem_of_flatten_nodup hnodup hLs hq₀
    have hnotW : ∀ w ∈ st.whites, st.S.right e ∉ w.ds := fun w hw' hq =>
      hnot w.ds (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hw'))) hq
    set C := (st.whites.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.dropSeg g.legs).reading w.ds)).map ℓ)).prod
    rw [sumVars_congr_on _ g.legs _ (fun ℓ' => C *
      (g.cupInd ℓ' * R₀ ((itemLegs (st.deco.reading ds₀)).map ℓ'))) ℓ fun ℓ' hv' => by
        have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
        have e₁ : (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C := by
          congr 1
          exact List.map_congr_left fun w hw' =>
            (keepL w.ds (hFw w hw') ((split w.ds (hFw w hw')).2 (hnotW w hw')) w.R ℓ' hℓ).symm
        rw [e₁]
        ring]
    rw [sumVars_mul_left, capL ds₀ hds hq₀ R₀]

include hu hp hv hg hgv hgo in
/-- **The value is kept when the first ghost is removed.** -/
theorem value_dropGhost₁ (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.dropGhost₁ Kt).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  set g := v.tree.theGhost with hgdef
  have hgl : st.ghostLegs = g.legs := by unfold OState.ghostLegs; rw [hgo]
  have hlegs' : (st.dropGhost₁ Kt).legs = st.legs.filter fun n => !decide (n ∈ g.legs) := by
    show st.legs.filter (fun n => !decide (n ∈ st.ghostLegs)) = _
    rw [hgl]
  have hnd := hu.legs_nodup
  have hgnd := ghost_legs_nodup hu hv hg
  have hgsub := ghost_legs_mem hu hv hg
  have hperm : st.legs.Perm ((st.legs.filter fun n => !decide (n ∈ g.legs)) ++ g.legs) := by
    have h₁ := List.filter_append_perm (fun n => !decide (n ∈ g.legs)) st.legs
    refine h₁.symm.trans (List.Perm.append_left _ ?_)
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) hgnd).mpr fun n => ?_
    simp only [List.mem_filter, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hgsub n h, h⟩⟩
  unfold OState.value Frame.value
  refine sumVars_congr_on _ _ _ _ _ fun κ hκ => ?_
  show sumVars (st.frame.ldim Kt) (st.dropGhost₁ Kt).legs (fun ℓ => (st.dropGhost₁ Kt).frame.integrand Kt κ ℓ)
      (fun _ => 0) = sumVars (st.frame.ldim Kt) st.legs (fun ℓ => st.frame.integrand Kt κ ℓ) (fun _ => 0)
  rw [hlegs', sumVars_perm _ hperm hnd, sumVars_append]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ hℓv => ?_
  rw [sumVars_congr_on _ g.legs _ (fun ℓ' => ((st.dropGhost₁ Kt).frame.vertexProd Kt κ ℓ *
      (st.dropGhost₁ Kt).frame.hostProd Kt κ ℓ) * (g.cupInd ℓ' * (st.frame.regionProd ℓ' *
        st.frame.outerVal Kt κ ℓ'))) ℓ fun ℓ' hv' => by
      have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
      have hb : ∀ n ∈ st.legs, ℓ' n < Kt.dim (st.ltr n).1 := fun n hn => by
        by_cases h : n ∈ g.legs
        · exact hv'.1 n h
        · rw [hℓ n h]
          exact hℓv.1 n (List.mem_filter.mpr ⟨hn, by simp [h]⟩)
      unfold Frame.integrand
      rw [vertexProd_dropGhost hu hv hg hgv hgo laws κ ℓ ℓ' hκ.1 hb hℓ, hostProd_dropGhost hu hv hg κ ℓ ℓ' hℓ]
      ring]
  rw [sumVars_mul_left, faces_dropGhost hu hv hg hgo hp κ ℓ]
  unfold Frame.integrand
  ring

theorem ghostVerts_rootds : ∀ vs : List (VRec D),
    (ghostVerts vs).map (fun u => (u.root, u.ds)) = vs.map fun u => (u.root, u.ds)
  | [] => rfl
  | v :: vs => by
      by_cases h : v.tree.hasGhost = true
      · simp [ghostVerts, h]
      · simp [ghostVerts, h, ghostVerts_rootds vs]

include hu hp hv hg hgv hgo in
/-- **The state with its first ghost removed keeps the invariant.** -/
theorem uinv_dropGhost₁ : UInv Kt letters decs PM (st.dropGhost₁ Kt) := by
  set g := v.tree.theGhost with hgdef
  have hgl : st.ghostLegs = g.legs := by unfold OState.ghostLegs; rw [hgo]
  have hY : st.ghostY = g.ghostWord := by unfold OState.ghostY; rw [hgo]
  have hvm := ghost_mem_verts hv
  have hgg : g.isGhost = true := CTree.theGhost_isGhost hg
  have hverts' : (st.dropGhost₁ Kt).verts = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post := hgv
  have hmem' : ∀ u ∈ (st.dropGhost₁ Kt).verts, (u ∈ pre ++ post) ∨ u = ⟨v.root, v.ds, v.tree.dropGhost⟩ := by
    intro u hu'
    rw [hverts'] at hu'
    rcases List.mem_append.mp hu' with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_append_right _ h)
  have hpo : ∀ u ∈ pre ++ post, u ∈ st.verts := fun u h => by
    rw [hv]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hseg' : ∀ d, (st.dropGhost₁ Kt).seg d = (st.seg d).filter (ghostKeep g.legs) := fun d => by
    show (st.seg d).filter (ghostKeep st.ghostLegs) = _
    rw [hgl]
  have hcorner : ∀ x, (st.dropGhost₁ Kt).cornerItems x = (st.cornerItems x).filter (ghostKeep g.legs) := by
    intro x
    unfold OState.cornerItems
    by_cases hb : st.black x = true
    · have hb' : (st.dropGhost₁ Kt).black x = true := hb
      rw [if_pos hb, if_pos hb']
      rfl
    · have hb' : (st.dropGhost₁ Kt).black x = false := by
        show st.black x = false
        simpa using hb
      rw [if_neg hb, if_neg (by simp [hb'])]
      exact hseg' x
  have hcornerf : ∀ ds : List D, (ds.map (st.dropGhost₁ Kt).cornerItems).flatten =
      ((ds.map st.cornerItems).flatten).filter (ghostKeep g.legs) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.flatten_cons, List.filter_append, ih, hcorner]
  obtain ⟨X, Z, eX, eXZ, hXnd⟩ := ghost_tree_legs hu hv hg
  have hfreeO : ∀ u ∈ pre ++ post, ∀ n ∈ itemLegs u.tree.items, n ∉ g.legs := fun u hu' n hn =>
    ghost_not_other hu hv hg u hu' n (by rw [CTree.legs_eq_items]; exact hn)
  have hfr : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ w ∈ L,
      ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ g.legs := fun L hL w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hL hw)
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hFw : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  -- planarity of a face after the drop
  have plane : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ R : List ℕ → ℂ,
      PM.mem (st.legWord (itemLegs (st.deco.reading L))) R →
      PM.mem (st.legWord (itemLegs ((st.deco.dropSeg g.legs).reading L)))
        (ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R) := by
    intro L hL R hR
    by_cases hfree : ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs
    · rw [ghostCap_of_free _ _ hfree, st.deco.dropSeg_reading (hfr L hL), filter_ghostKeep_of_free hfree]
      exact hR
    · have hne : g.legs ≠ [] := fun h => hfree fun n _ => by simp [h]
      obtain ⟨e, P, Q, he, hwe, hse, hPQ, hseg⟩ := uinv_ghost_locate hu hv hg
      have split := face_split st hseg (uinv_face_nodup hu hL) (uinv_face_white hu hL) (hfr L hL)
      have hq : st.S.right e ∈ L := by
        by_contra hq
        exact hfree (split.2 hq)
      obtain ⟨A, B, hrd, hfAB⟩ := split.1 hq
      rw [hse] at hrd
      obtain ⟨u, w, hL₁, hL₂, -, hcap⟩ := face_cap_shape st.deco Kt.dim hgg hne (hfr L hL) hrd (fun n hn => by
        rcases List.mem_append.mp hn with hn | hn
        · exact hfAB n hn
        · exact hPQ n hn)
      obtain ⟨hwf, hword, -⟩ := hu.tree_ok v hvm
      have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
      obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg (CTree.nodesRead_theGhost hread)
      rw [hcap, hL₂]
      rw [hL₁] at hR
      have hw : st.legWord (u ++ g.ghostFirst ++ g.ghostSecond ++ w) =
          st.legWord u ++ g.ghostWord ++ WordNode.dualWord g.ghostWord ++ st.legWord w := by
        simp only [OState.legWord, List.map_append, h₁, h₂]
      rw [hw] at hR
      have := PM.cap hR
      have hlu : (st.legWord u).length = u.length := List.length_map _
      rw [hlu] at this
      show PM.mem ((u ++ w).map st.ltr) _
      rw [List.map_append]
      exact this
  refine
    { records := ?_
      cname_inj := hu.cname_inj
      cname_mark := hu.cname_mark
      corners := hu.corners
      items := ?_
      seg_legs := ?_
      tree_ok := ?_
      leaves_nodup := ?_
      fringe_ok := hu.fringe_ok
      legs_nodup := ?_
      legs_obj := ?_
      region_mem := ?_
      pieces_face := hu.pieces_face
      outer_plane := ?_
      sel := hu.sel
      supply := hu.supply }
  · have e₁ : (st.dropGhost₁ Kt).verts.map (fun u => (u.root, u.ds)) = st.verts.map fun u => (u.root, u.ds) :=
      ghostVerts_rootds st.verts
    have e₂ : (st.dropGhost₁ Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map _).map _ = _
      rw [List.map_map]
      rfl
    rw [e₁, e₂]
    exact hu.records
  · intro u hu'
    rw [hcornerf]
    rcases hmem' u hu' with h | rfl
    · rw [← hu.items u (hpo u h)]
      exact (filter_ghostKeep_of_free (hfreeO u h)).symm
    · show v.tree.dropGhost.items = _
      rw [← hu.items v hvm]
      obtain ⟨X', Z', e₁, e₂⟩ := CTree.items_dropGhost hg
      have hnd : (itemLegs X' ++ g.legs ++ itemLegs Z').Nodup := by
        have h := (uinv_legs_split hu).1
        rw [hv, List.flatMap_append, List.flatMap_cons] at h
        have h' := (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
        rw [CTree.legs_eq_items, e₁, ← itemLegs, itemLegs_append, itemLegs_append] at h'
        rwa [show itemLegs g.items = g.legs from (CTree.legs_eq_items g).symm] at h'
      have fX : X'.filter (ghostKeep g.legs) = X' := filter_ghostKeep_of_free fun n hn hn' =>
        (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 n hn n hn' rfl
      have fZ : Z'.filter (ghostKeep g.legs) = Z' := filter_ghostKeep_of_free fun n hn hn' =>
        (List.nodup_append.mp hnd).2.2 n (List.mem_append_right _ hn') n hn rfl
      rw [e₁, e₂, List.filter_append, List.filter_append, CTree.items_ghost hgg,
        ghostKeep_map_inl_all (fun n hn => by rw [CTree.legs_ghost hgg]; exact hn), List.append_nil, fX, fZ]
  · intro d hd x hx
    rw [hseg'] at hx
    exact hu.seg_legs d hd x (List.mem_filter.mp hx).1
  · intro u hu'
    rcases hmem' u hu' with h | rfl
    · exact hu.tree_ok u (hpo u h)
    · obtain ⟨hwf, hword, hdecs⟩ := hu.tree_ok v hvm
      have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
      have hwf' := CTree.wf_dropGhost hwf
      exact ⟨hwf', ((CTree.nodesRead_iff st.ltr _ hwf').mpr (CTree.nodesRead_dropGhost hread)).symm,
        CTree.decsIn_dropGhost hdecs⟩
  · have := hu.leaves_nodup
    rw [hv] at this
    show ((ghostVerts st.verts).flatMap fun u => u.tree.leaves).Nodup
    rw [hgv]
    simpa [List.flatMap_append, CTree.leaves_dropGhost] using this
  · show (st.legs.filter fun n => !decide (n ∈ st.ghostLegs)).Nodup
    exact hu.legs_nodup.filter _
  · have hT : treePieces st.pieces = [] := by rw [hp]; rfl
    have hF : ∀ n ∈ st.blacks.flatten.flatMap (fun e => st.deco.fringeLegs e), n ∉ g.legs := fun n hn => by
      obtain ⟨e, he, hn'⟩ := List.mem_flatMap.mp hn
      exact ghost_not_fringe hu hv hg e he n hn'
    have hfreeL : ∀ {l : List ℕ}, (∀ n ∈ l, n ∉ g.legs) → l.filter (fun n => !decide (n ∈ g.legs)) = l :=
      fun h => List.filter_eq_self.mpr fun n hn => by simp [h n hn]
    have hobj : (st.dropGhost₁ Kt).objLegs = st.objLegs.filter fun n => !decide (n ∈ g.legs) := by
      unfold OState.objLegs
      rw [hT, show (st.dropGhost₁ Kt).pieces = st.pieces from rfl, hT, hverts', hv]
      simp only [List.flatMap_append, List.flatMap_cons, List.filter_append, List.flatMap_nil, List.filter_nil]
      have hpre : (pre.flatMap fun u => u.tree.legs).filter (fun n => !decide (n ∈ g.legs)) =
          pre.flatMap fun u => u.tree.legs := hfreeL fun n hn => by
        obtain ⟨u, hu', hn'⟩ := List.mem_flatMap.mp hn
        exact ghost_not_other hu hv hg u (List.mem_append_left _ hu') n hn'
      have hpost : (post.flatMap fun u => u.tree.legs).filter (fun n => !decide (n ∈ g.legs)) =
          post.flatMap fun u => u.tree.legs := hfreeL fun n hn => by
        obtain ⟨u, hu', hn'⟩ := List.mem_flatMap.mp hn
        exact ghost_not_other hu hv hg u (List.mem_append_right _ hu') n hn'
      have hvl : v.tree.legs.filter (fun n => !decide (n ∈ g.legs)) = v.tree.dropGhost.legs := by
        rw [eX, eXZ, List.filter_append, List.filter_append]
        have h₁ : X.filter (fun n => !decide (n ∈ g.legs)) = X := hfreeL fun n hn hn' =>
          (List.nodup_append.mp (List.nodup_append.mp hXnd).1).2.2 n hn n hn' rfl
        have h₂ : Z.filter (fun n => !decide (n ∈ g.legs)) = Z := hfreeL fun n hn hn' =>
          (List.nodup_append.mp hXnd).2.2 n (List.mem_append_right _ hn') n hn rfl
        have h₃ : g.legs.filter (fun n => !decide (n ∈ g.legs)) = [] := List.filter_eq_nil_iff.mpr fun n hn => by
          simp [hn]
        rw [h₁, h₂, h₃, List.append_nil]
      rw [hpre, hpost, hvl, hfreeL hF]
      rfl
    rw [hobj]
    show (st.objLegs.filter _).Perm (st.legs.filter fun n => !decide (n ∈ st.ghostLegs))
    rw [hgl]
    exact hu.legs_obj.filter _
  · intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    show PM.mem (st.legWord (itemLegs ((st.deco.dropSeg st.ghostLegs).reading w₀.ds)))
      (ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading w₀.ds)) w₀.R)
    rw [hgl, hY]
    exact plane w₀.ds (hFw w₀ hw₀) w₀.R (hu.region_mem w₀ hw₀)
  · intro hne
    have hpl := hu.outer_plane (by rw [hp]; simp)
    rw [OState.outerReading_face hp] at hpl
    rw [OState.outerReading_face (show (st.dropGhost₁ Kt).pieces = [.face ds₀] from hp)]
    unfold afterMark at hpl ⊢
    rw [itemLegs_rotate] at hpl ⊢
    have hfr0 : ∀ w ∈ ds₀, ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ st.ghostLegs := by
      rw [hgl]; exact hfr ds₀ hds
    have hrd' : (st.dropGhost₁ Kt).deco.reading ds₀ = (st.deco.reading ds₀).filter (ghostKeep st.ghostLegs) :=
      st.deco.dropSeg_reading hfr0
    rw [hrd']
    have hgo' : (st.dropGhost₁ Kt).outerMap = rotMap (ghostCap Kt.dim st.ghostY st.ghostLegs
        (itemLegs (st.deco.reading ds₀)) (rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
          ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1))))
        (legShift ((st.deco.reading ds₀).filter (ghostKeep st.ghostLegs))
          (((st.deco.reading ds₀).filter (ghostKeep st.ghostLegs)).idxOf (Sum.inr markOne) + 1)) 0 := by
      show st.ghostOuter Kt = _
      unfold OState.ghostOuter
      rw [hp]
    rw [hgo']
    have h₀ := PlaneMaps.mem_rotMap PM (N := itemLegs (st.deco.reading ds₀)) (i := 0) (Nat.zero_le _)
      (legShift_le _ _) hpl
    rw [List.rotate_zero] at h₀
    have hG := plane ds₀ hds _ h₀
    rw [st.deco.dropSeg_reading (hfr ds₀ hds), ← hgl, ← hY] at hG
    exact PlaneMaps.mem_rotMap PM (legShift_le _ _) (Nat.zero_le _) (by rw [List.rotate_zero]; exact hG)

end Value

/-! ### The outer face through the white bigon -/

section Pieces

variable {D : Type} [Fintype D] [DecidableEq D]

theorem wbClear_pieces (Kt : OpenKit) {st : OState D} (d : D) {ds : List D} (hp : st.pieces = [.face ds]) :
    ∃ ds', (st.wbClear Kt d).pieces = [.face ds'] := by
  dsimp only [OState.wbClear, OState.passAtNext, OState.passNext, OState.passNext₁, OState.passNorm,
    OState.withPieces, OState.passMid, OState.withRecords, OState.wbStage₆, OState.wbStage₅, OState.graftOutNext,
    OState.graftOut, OState.wbStage₃, OState.wbStage₂, OState.bigonRootNext, OState.rootBareNext, OState.vertCups,
    OState.vertCups₁, OState.wbRooted, OState.reroot]
  rw [hp]
  exact ⟨_, rfl⟩

theorem wbVisitState_pieces (Kt : OpenKit) (vac : Letter → ℕ → ℂ) {c : OState D} (d : D) (dsy : List D)
    (psx psy : StripStack) (resty : List CTree) (τ : NFTerm) {ds : List D} (hc : c.pieces = [.face ds]) :
    (OState.wbVisitState Kt vac c d dsy psx psy resty τ).pieces = [.face ds] := by
  have h : (OState.wbVacStage Kt vac c d dsy psx psy resty τ).1.pieces = c.pieces := by
    unfold OState.wbVacStage
    cases τ.A <;> rfl
  rw [← hc, ← h]
  rfl

theorem pullTo_face {E : Type} (f : E ↪ D) {ps : List (Piece D)} {ds : List D} (h : ps = [.face ds]) :
    ∃ ds', ps.map (Piece.pullTo f) = [.face ds'] := by
  subst h
  exact ⟨_, rfl⟩

theorem wbTermMerge_pieces (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (st c : OState D) (d : D) (dsy : List D)
    (psx psy : StripStack) (resty : List CTree) (τ : NFTerm) (dsx : List D) (h : WBAt st d) {s : OState D}
    (hout : ¬ s.OuterP d) {ds : List D} (hs : s.pieces = [.face ds]) :
    ∃ ds', (st.wbTermMerge Kt vac c d dsy psx psy resty τ dsx h s hout).pieces = [.face ds'] := by
  dsimp only [OState.wbTermMerge, OState.wbMergeNext, OState.mgNext, OState.onCut, OState.mgData, OState.mgPre,
    OState.withRecords, OState.rebase]
  exact pullTo_face _ hs

end Pieces

/-! ### All ghosts removed -/

mutual
/-- The number of nodes of a tree. -/
def CTree.size : CTree → ℕ
  | .copy cs => cs.size + 1
  | .strip _ _ _ c => c.size + 1
  | .decoder _ _ => 1
  | .leaf _ => 1

/-- The number of nodes of a forest. -/
def CForest.size : CForest → ℕ
  | .nil => 0
  | .cons t rest => t.size + rest.size
end

theorem CTree.size_pos : ∀ t : CTree, 0 < t.size
  | .copy _ => Nat.succ_pos _
  | .strip _ _ _ _ => Nat.succ_pos _
  | .decoder _ _ => Nat.one_pos
  | .leaf _ => Nat.one_pos

mutual
theorem CTree.size_dropGhost : ∀ {t : CTree}, t.hasGhost = true → t.dropGhost.size < t.size
  | .copy cs, h => by
      have := CForest.size_dropGhost (cs := cs) h
      simp only [CTree.dropGhost, CTree.size]
      omega
  | .strip _ _ _ c, h => by
      have := CTree.size_dropGhost (t := c) h
      simp only [CTree.dropGhost, CTree.size]
      omega
  | .decoder _ _, h => by simp [CTree.hasGhost] at h
  | .leaf _, h => by simp [CTree.hasGhost] at h

theorem CForest.size_dropGhost : ∀ {cs : CForest}, cs.hasGhost = true → cs.dropGhost.size < cs.size
  | .nil, h => by simp [CForest.hasGhost] at h
  | .cons t rest, h => by
      by_cases h₁ : t.isGhost = true
      · have := CTree.size_pos t
        simp only [CForest.dropGhost, h₁, ↓reduceIte, CForest.size]
        omega
      · by_cases h₂ : t.hasGhost = true
        · have := CTree.size_dropGhost h₂
          simp only [CForest.dropGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte, CForest.size]
          omega
        · have h₃ : rest.hasGhost = true := by
            rcases CForest.hasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          have := CForest.size_dropGhost h₃
          simp only [CForest.dropGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte, CForest.size]
          omega
end


/-! ### Ghosts in the fringes: the fringe lists -/

section FringeList

/-- A fringe tree that is a ghost or holds one. -/
def fringeHasGhost (f : Bool × CTree) : Bool := f.2.isGhost || f.2.hasGhost

/-- **The fringes with their first ghost removed**: a ghost fringe tree leaves, a fringe tree holding a ghost loses its
first ghost child. -/
def fringeDrop : List (Bool × CTree) → List (Bool × CTree)
  | [] => []
  | f :: fs => if f.2.isGhost then fs else if f.2.hasGhost then (f.1, f.2.dropGhost) :: fs else f :: fringeDrop fs

/-- **The first ghost of the fringes.** -/
def fringeGhost : List (Bool × CTree) → CTree
  | [] => .copy .nil
  | f :: fs => if f.2.isGhost then f.2 else if f.2.hasGhost then f.2.theGhost else fringeGhost fs

theorem fringeHasGhost_cons {f : Bool × CTree} {fs : List (Bool × CTree)} :
    (f :: fs).any fringeHasGhost = true ↔ f.2.isGhost = true ∨ f.2.hasGhost = true ∨ fs.any fringeHasGhost = true := by
  simp [fringeHasGhost, or_assoc]

/-- The first ghost of the fringes is a ghost, the whole fringe tree or the first ghost child of a fringe tree. -/
theorem fringeGhost_spec : ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = true →
    ∃ f ∈ fs, (f.2.isGhost = true ∧ fringeGhost fs = f.2) ∨ (f.2.hasGhost = true ∧ fringeGhost fs = f.2.theGhost)
  | [], h => by simp at h
  | f :: fs, h => by
      by_cases h₁ : f.2.isGhost = true
      · exact ⟨f, List.mem_cons_self, Or.inl ⟨h₁, by simp [fringeGhost, h₁]⟩⟩
      · by_cases h₂ : f.2.hasGhost = true
        · exact ⟨f, List.mem_cons_self, Or.inr ⟨h₂, by simp [fringeGhost, h₁, h₂]⟩⟩
        · have h₃ : fs.any fringeHasGhost = true := by
            rcases fringeHasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          obtain ⟨g, hg, hs⟩ := fringeGhost_spec h₃
          refine ⟨g, List.mem_cons_of_mem _ hg, ?_⟩
          simpa [fringeGhost, h₁, h₂] using hs

theorem fringeGhost_isGhost {fs : List (Bool × CTree)} (h : fs.any fringeHasGhost = true) :
    (fringeGhost fs).isGhost = true := by
  obtain ⟨f, -, hs | hs⟩ := fringeGhost_spec h
  · rw [hs.2]; exact hs.1
  · rw [hs.2]; exact CTree.theGhost_isGhost hs.1

/-- **The legs of the fringes around the first ghost.** -/
theorem intervalLegs_fringeDrop : ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = true →
    ∃ X Z : List ℕ, intervalLegs fs = X ++ (fringeGhost fs).legs ++ Z ∧ intervalLegs (fringeDrop fs) = X ++ Z
  | [], h => by simp at h
  | f :: fs, h => by
      by_cases h₁ : f.2.isGhost = true
      · exact ⟨[], intervalLegs fs, by simp [intervalLegs, fringeGhost, h₁], by simp [intervalLegs, fringeDrop, h₁]⟩
      · by_cases h₂ : f.2.hasGhost = true
        · obtain ⟨X, Z, e₁, e₂⟩ := CTree.legs_dropGhost h₂
          refine ⟨X, Z ++ intervalLegs fs, ?_, ?_⟩
          · simp [intervalLegs, fringeGhost, h₁, h₂] at e₁ ⊢
            simp [e₁]
          · simp [intervalLegs, fringeDrop, h₁, h₂] at e₂ ⊢
            simp [e₂]
        · have h₃ : fs.any fringeHasGhost = true := by
            rcases fringeHasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          obtain ⟨X, Z, e₁, e₂⟩ := intervalLegs_fringeDrop h₃
          refine ⟨f.2.legs ++ X, Z, ?_, ?_⟩
          · simp [intervalLegs, fringeGhost, h₁, h₂] at e₁ ⊢
            simp [e₁]
          · simp [intervalLegs, fringeDrop, h₁, h₂] at e₂ ⊢
            simp [e₂]

/-- A fringe tree after the removal is a fringe tree before it, or one with its first ghost removed. -/
theorem mem_fringeDrop : ∀ {fs : List (Bool × CTree)} {f' : Bool × CTree}, f' ∈ fringeDrop fs →
    ∃ f ∈ fs, f' = f ∨ f' = (f.1, f.2.dropGhost)
  | [], _, h => by simp [fringeDrop] at h
  | f :: fs, f', h => by
      by_cases h₁ : f.2.isGhost = true
      · simp only [fringeDrop, h₁, ↓reduceIte] at h
        exact ⟨f', List.mem_cons_of_mem _ h, Or.inl rfl⟩
      · by_cases h₂ : f.2.hasGhost = true
        · simp only [fringeDrop, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨f, List.mem_cons_self, Or.inr rfl⟩
          · exact ⟨f', List.mem_cons_of_mem _ h, Or.inl rfl⟩
        · simp only [fringeDrop, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨f', List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨g, hg, e⟩ := mem_fringeDrop h
            exact ⟨g, List.mem_cons_of_mem _ hg, e⟩

end FringeList

/-! ### The fringe matrices of a ghost -/

section FringeMat

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

theorem sum_corner (hH : Kt.H.IsHadamard) (hq : (Kt.q : ℂ) ≠ 0) (s : Bool) :
    ∑ x : Fin Kt.q, corner Kt.H s x = 1 := by
  cases s
  · simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact sum_rowProjection
  · simp only [corner, ↓reduceIte]
    exact sum_columnProjection hH hq

/-- **A ghost fringe tree is the cup of its strips times the identity.** -/
theorem jLeaf_ghost (laws : KitLaws Kt letters decs) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) {sh : Bool} {g : CTree}
    (hg : g.isGhost = true) (hwf : g.WF (Kt.strand sh) letters) (hr : g.NodesRead (Kt.strand sh) ltr)
    (hb : ∀ n ∈ g.legs, ℓ n < Kt.dim (ltr n).1) :
    jLeaf Kt.H sh (fun x => g.val (Kt.strand sh) x κ ℓ) = g.cupInd ℓ • (1 : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) := by
  unfold jLeaf
  have hx : ∀ x : Fin Kt.q, g.val (Kt.strand sh) x.val κ ℓ = g.cupInd ℓ := fun x =>
    CTree.val_ghost (K := Kt.strand sh) (laws.magic sh) ltr κ ℓ hg hwf hr hb x.isLt
  simp only [hx, ← Finset.smul_sum, sum_corner laws.hadamard laws.q_ne]

/-- **A fringe tree holding a ghost** is the cup of the ghost times the fringe tree without it. -/
theorem jLeaf_dropGhost (laws : KitLaws Kt letters decs) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) {sh : Bool} {t : CTree}
    (hg : t.hasGhost = true) (hwf : t.WF (Kt.strand sh) letters) (hr : t.NodesRead (Kt.strand sh) ltr)
    (hb : ∀ n ∈ t.legs, ℓ n < Kt.dim (ltr n).1) :
    jLeaf Kt.H sh (fun x => t.val (Kt.strand sh) x κ ℓ) =
      t.theGhost.cupInd ℓ • jLeaf Kt.H sh (fun x => t.dropGhost.val (Kt.strand sh) x κ ℓ) := by
  unfold jLeaf
  have hx : ∀ x : Fin Kt.q, t.val (Kt.strand sh) x.val κ ℓ =
      t.dropGhost.val (Kt.strand sh) x.val κ ℓ * t.theGhost.cupInd ℓ := fun x =>
    CTree.val_dropGhost (K := Kt.strand sh) (laws.magic sh) ltr κ ℓ hg hwf hr hb x.isLt
  simp only [hx, Finset.smul_sum, smul_smul, mul_comm]

/-- **The fringe matrix splits off the cup of the first ghost of the fringes.** -/
theorem fringeMat_fringeDrop (laws : KitLaws Kt letters decs) (ltr : ℕ → Letter) (κ ℓ : ℕ → ℕ) :
    ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = true →
      (∀ f ∈ fs, f.2.WF (Kt.strand f.1) letters ∧ f.2.NodesRead (Kt.strand f.1) ltr) →
      (∀ n ∈ intervalLegs fs, ℓ n < Kt.dim (ltr n).1) →
      fringeMat Kt fs κ ℓ = (fringeGhost fs).cupInd ℓ • fringeMat Kt (fringeDrop fs) κ ℓ
  | [], h, _, _ => by simp at h
  | f :: fs, h, hok, hb => by
      have hbf : ∀ n ∈ f.2.legs, ℓ n < Kt.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [intervalLegs, List.flatMap_cons]; exact List.mem_append_left _ hn)
      have hbr : ∀ n ∈ intervalLegs fs, ℓ n < Kt.dim (ltr n).1 := fun n hn =>
        hb n (by simp only [intervalLegs, List.flatMap_cons] at hn ⊢; exact List.mem_append_right _ hn)
      obtain ⟨hwf, hr⟩ := hok f List.mem_cons_self
      by_cases h₁ : f.2.isGhost = true
      · simp only [fringeMat, fringeDrop, fringeGhost, h₁, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [jLeaf_ghost laws ltr κ ℓ h₁ hwf hr hbf, smul_mul_assoc, one_mul]
      · by_cases h₂ : f.2.hasGhost = true
        · simp only [fringeMat, fringeDrop, fringeGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.prod_cons]
          rw [jLeaf_dropGhost laws ltr κ ℓ h₂ hwf hr hbf, smul_mul_assoc]
        · have h₃ : fs.any fringeHasGhost = true := by
            rcases fringeHasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          have ih := fringeMat_fringeDrop laws ltr κ ℓ h₃ (fun g hg => hok g (List.mem_cons_of_mem _ hg)) hbr
          simp only [fringeMat] at ih
          simp only [fringeMat, fringeDrop, fringeGhost, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.prod_cons, ih, mul_smul_comm]

end FringeMat

/-! ### The state with the first ghost of a fringe removed -/

section FringeState

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

/-- The first dart of a black face whose fringes hold a ghost. -/
def ghostEdge (st : OState D) : Option D :=
  st.blacks.flatten.find? fun e => (st.fringes e).any fringeHasGhost

/-- **The outer map capped at the legs `gl`** (the first sides carrying `Y`), read on the outer reading with them
removed. -/
def ghostOuterAt (Kt : OpenKit) (st : OState D) (gl : List ℕ) (Y : Word) : List ℕ → ℂ :=
  match st.pieces with
  | [.face ds] =>
      rotMap (ghostCap Kt.dim Y gl (itemLegs (st.deco.reading ds))
          (rotMap st.outerMap 0 (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1))))
        (legShift ((st.deco.reading ds).filter (ghostKeep gl))
          (((st.deco.reading ds).filter (ghostKeep gl)).idxOf (Sum.inr markOne) + 1)) 0
  | _ => st.outerMap

/-- **The state with the first ghost of the fringes of `e` removed**: the ghost leaves the fringes, its legs leave the
summed legs, and the region map reading them is capped at them. -/
def dropFringe₁ (Kt : OpenKit) (st : OState D) (e : D) : OState D :=
  { st with
    fringes := Function.update st.fringes e (fringeDrop (st.fringes e))
    whites := st.whites.map fun w => ⟨w.ds, ghostCap Kt.dim (fringeGhost (st.fringes e)).ghostWord
      (fringeGhost (st.fringes e)).legs (itemLegs (st.deco.reading w.ds)) w.R⟩
    outerMap := st.ghostOuterAt Kt (fringeGhost (st.fringes e)).legs (fringeGhost (st.fringes e)).ghostWord
    legs := st.legs.filter fun n => !decide (n ∈ (fringeGhost (st.fringes e)).legs) }

end OState

theorem map_inl_filter_ghostKeep (gl a : List ℕ) :
    (a.map (Sum.inl : ℕ → Item)).filter (ghostKeep gl) = (a.filter fun n => !decide (n ∈ gl)).map Sum.inl := by
  induction a with
  | nil => rfl
  | cons n a ih =>
      by_cases hn : n ∈ gl
      · simp [List.filter_cons, ghostKeep, hn, ih]
      · simp [List.filter_cons, ghostKeep, hn, ih]

/-- **The reading with the fringes of `e` replaced** by fringes whose legs are those of `e` without `gl`, when the other
fringes and the corners read carry none of `gl`. -/
theorem Deco.chain_updFringe (dc : Deco D) (e : D) (fs' : List (Bool × CTree)) {gl : List ℕ}
    (hfs : fs'.flatMap (fun f => f.2.legs) = (dc.fringeLegs e).filter fun n => !decide (n ∈ gl)) (p : D) :
    ∀ ds : List D, (∀ w' ∈ p :: ds, ∀ n ∈ itemLegs (dc.seg (dc.right w')), n ∉ gl) →
      (∀ w ∈ ds, dc.right w ≠ e → ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ gl) →
      (⟨dc.right, dc.shore, dc.cname, dc.seg, Function.update dc.fringes e fs'⟩ : Deco D).chain p ds =
        (dc.chain p ds).filter (ghostKeep gl)
  | [], _, _ => rfl
  | w :: ws, hs, hf => by
      show (⟨dc.right, dc.shore, dc.cname, dc.seg, Function.update dc.fringes e fs'⟩ : Deco D).chain w ws ++
        (⟨dc.right, dc.shore, dc.cname, dc.seg, Function.update dc.fringes e fs'⟩ : Deco D).entry w p = _
      rw [Deco.chain_updFringe dc e fs' hfs w ws (fun w' hw' => hs w' (by
        rcases List.mem_cons.mp hw' with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) (fun w' hw' => hf w' (List.mem_cons_of_mem _ hw'))]
      show _ ++ (((Function.update dc.fringes e fs' (dc.right w)).flatMap fun f => f.2.legs).map Sum.inl ++
        dc.seg (dc.right p)) = (dc.chain w ws ++ ((dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right p))).filter
          (ghostKeep gl)
      rw [List.filter_append, List.filter_append,
        filter_ghostKeep_of_free (hs p List.mem_cons_self)]
      congr 2
      by_cases he : dc.right w = e
      · rw [he, Function.update_self, hfs, map_inl_filter_ghostKeep]
      · rw [Function.update_of_ne he]
        exact (ghostKeep_map_inl (hf w List.mem_cons_self he)).symm

theorem Deco.reading_updFringe (dc : Deco D) (e : D) (fs' : List (Bool × CTree)) {gl : List ℕ}
    (hfs : fs'.flatMap (fun f => f.2.legs) = (dc.fringeLegs e).filter fun n => !decide (n ∈ gl)) {ds : List D}
    (hs : ∀ w' ∈ ds, ∀ n ∈ itemLegs (dc.seg (dc.right w')), n ∉ gl)
    (hf : ∀ w ∈ ds, dc.right w ≠ e → ∀ n ∈ dc.fringeLegs (dc.right w), n ∉ gl) :
    (⟨dc.right, dc.shore, dc.cname, dc.seg, Function.update dc.fringes e fs'⟩ : Deco D).reading ds =
      (dc.reading ds).filter (ghostKeep gl) := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none => rfl
  | some g =>
      have hgm : g ∈ ds := List.mem_of_getLast? hg
      exact dc.chain_updFringe e fs' hfs g ds (fun w' hw' => by
        rcases List.mem_cons.mp hw' with rfl | h
        · exact hs w' hgm
        · exact hs w' h) hf

/-- **A face reading the fringes of `e`** reads them as one block of its reading; around it every item comes from the
fringes of another dart of the face or from the contents of a white corner it reads. -/
theorem Deco.chain_split_fringe (dc : Deco D) {w : D} (p : D) : ∀ (ds : List D), ds.Nodup → w ∈ ds →
    ∃ A B, dc.chain p ds = A ++ (dc.fringeLegs (dc.right w)).map Sum.inl ++ B ∧
      ∀ x ∈ A ++ B, (∃ w' ∈ ds, w' ≠ w ∧ x ∈ (dc.fringeLegs (dc.right w')).map Sum.inl) ∨
        ∃ w', (w' = p ∨ w' ∈ ds) ∧ x ∈ dc.seg (dc.right w')
  | [], _, h => by simp at h
  | x :: rest, hnd, h => by
      have hx := (List.nodup_cons.mp hnd).1
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨dc.chain w rest, dc.seg (dc.right p), by simp [Deco.chain, Deco.entry], fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · rcases dc.mem_chain' w hy with ⟨w₁, hw₁, hy'⟩ | ⟨w', hw', hy'⟩
          · exact Or.inl ⟨w₁, List.mem_cons_of_mem _ hw₁, fun e => hx (e ▸ hw₁), hy'⟩
          · refine Or.inr ⟨w', ?_, hy'⟩
            rcases hw' with rfl | hw'
            · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ hw')
        · exact Or.inr ⟨p, Or.inl rfl, hy⟩
      · obtain ⟨A, B, e, hAB⟩ := Deco.chain_split_fringe dc x rest (List.nodup_cons.mp hnd).2 h
        have hxw : x ≠ w := fun e' => hx (e' ▸ h)
        refine ⟨A, B ++ ((dc.fringeLegs (dc.right x)).map Sum.inl ++ dc.seg (dc.right p)), ?_, fun y hy => ?_⟩
        · show dc.chain x rest ++ dc.entry x p = _
          rw [e]
          simp [Deco.entry, List.append_assoc]
        · rcases List.mem_append.mp hy with hy | hy
          · rcases hAB y (List.mem_append_left _ hy) with ⟨w', hw', hne, hy'⟩ | ⟨w', hw', hy'⟩
            · exact Or.inl ⟨w', List.mem_cons_of_mem _ hw', hne, hy'⟩
            · refine Or.inr ⟨w', ?_, hy'⟩
              rcases hw' with rfl | hw'
              · exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ hw')
          · rcases List.mem_append.mp hy with hy | hy
            · rcases hAB y (List.mem_append_right _ hy) with ⟨w', hw', hne, hy'⟩ | ⟨w', hw', hy'⟩
              · exact Or.inl ⟨w', List.mem_cons_of_mem _ hw', hne, hy'⟩
              · refine Or.inr ⟨w', ?_, hy'⟩
                rcases hw' with rfl | hw'
                · exact Or.inr List.mem_cons_self
                · exact Or.inr (List.mem_cons_of_mem _ hw')
            · rcases List.mem_append.mp hy with hy | hy
              · exact Or.inl ⟨x, List.mem_cons_self, hxw, hy⟩
              · exact Or.inr ⟨p, Or.inl rfl, hy⟩

theorem Deco.reading_split_fringe (dc : Deco D) {w : D} {ds : List D} (hnd : ds.Nodup) (hw : w ∈ ds) :
    ∃ A B, dc.reading ds = A ++ (dc.fringeLegs (dc.right w)).map Sum.inl ++ B ∧
      ∀ x ∈ A ++ B, (∃ w' ∈ ds, w' ≠ w ∧ x ∈ (dc.fringeLegs (dc.right w')).map Sum.inl) ∨
        ∃ w' ∈ ds, x ∈ dc.seg (dc.right w') := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp hg] at hw
  | some g =>
      have hgm : g ∈ ds := List.mem_of_getLast? hg
      obtain ⟨A, B, e, hAB⟩ := dc.chain_split_fringe g ds hnd hw
      refine ⟨A, B, e, fun x hx => ?_⟩
      rcases hAB x hx with h | ⟨w', hw', hx'⟩
      · exact Or.inl h
      · refine Or.inr ⟨w', ?_, hx'⟩
        rcases hw' with rfl | hw'
        · exact hgm
        · exact hw'

end FringeState

/-! ### Capping a reading at a block, for any reading -/

section FacesF

theorem face_keepF (dim : ℕ → ℕ) (Y : Word) {gl : List ℕ} {rd : List Item} (hfree : ∀ n ∈ itemLegs rd, n ∉ gl)
    (R : List ℕ → ℂ) {ℓ ℓ' : ℕ → ℕ} (hℓ : ∀ n, n ∉ gl → ℓ' n = ℓ n) :
    ghostCap dim Y gl (itemLegs rd) R ((itemLegs (rd.filter (ghostKeep gl))).map ℓ) = R ((itemLegs rd).map ℓ') := by
  rw [ghostCap_of_free dim Y hfree, filter_ghostKeep_of_free hfree]
  congr 1
  exact List.map_congr_left fun n hn => (hℓ n (hfree n hn)).symm

theorem face_shapeF {g : CTree} (hg : g.isGhost = true) {rd A B P Q : List Item}
    (hrd : rd = A ++ (P ++ g.items ++ Q) ++ B)
    (hfree : ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs) :
    itemLegs rd = (itemLegs A ++ itemLegs P) ++ g.ghostFirst ++ g.ghostSecond ++ (itemLegs Q ++ itemLegs B) ∧
      itemLegs (rd.filter (ghostKeep g.legs)) = (itemLegs A ++ itemLegs P) ++ (itemLegs Q ++ itemLegs B) ∧
      ∀ n ∈ (itemLegs A ++ itemLegs P) ++ (itemLegs Q ++ itemLegs B), n ∉ g.legs := by
  have hgl : g.legs = g.ghostFirst ++ g.ghostSecond := CTree.legs_ghost hg
  have hit : itemLegs g.items = g.ghostFirst ++ g.ghostSecond := by
    rw [CTree.items_ghost hg, itemLegs_map_inl]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrd]
    simp only [itemLegs_append, hit, List.append_assoc]
  · rw [hrd, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      CTree.items_ghost hg, ghostKeep_map_inl_all (fun n hn => by rw [hgl]; exact hn)]
    rw [filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_left _ (List.mem_append_left _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_left _ (List.mem_append_right _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_right _ (List.mem_append_left _ hn))),
      filter_ghostKeep_of_free (fun n hn => hfree n (List.mem_append_right _ (List.mem_append_right _ hn)))]
    simp only [itemLegs_append, List.append_nil, List.append_assoc]
  · intro n hn
    simp only [List.mem_append] at hn
    refine hfree n ?_
    simp only [List.mem_append]
    tauto

theorem ghostCap_shape (dim : ℕ → ℕ) {g : CTree} (hg : g.isGhost = true) (hne : g.legs ≠ []) {u w : List ℕ}
    (hu : ∀ n ∈ u, n ∉ g.legs) (R : List ℕ → ℂ) :
    ghostCap dim g.ghostWord g.legs (u ++ g.ghostFirst ++ g.ghostSecond ++ w) R =
      fun l => sumOver dim g.ghostWord fun a => R (l.take u.length ++ a ++ a.reverse ++ l.drop u.length) := by
  have hgl : g.legs = g.ghostFirst ++ g.ghostSecond := CTree.legs_ghost hg
  obtain ⟨x, rest, hxr⟩ : ∃ x rest, g.ghostFirst ++ g.ghostSecond = x :: rest := by
    cases h : g.ghostFirst ++ g.ghostSecond with
    | nil => exact absurd (hgl.trans h) hne
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hL : u ++ g.ghostFirst ++ g.ghostSecond ++ w = u ++ x :: rest ++ w := by
    rw [List.append_assoc u, hxr]
  have hk : (u ++ g.ghostFirst ++ g.ghostSecond ++ w).findIdx (fun n => decide (n ∈ g.legs)) = u.length := by
    rw [hL]
    exact findIdx_block hu (by rw [hgl, hxr]; exact List.mem_cons_self) rest
  have hany : g.legs.any (fun n => decide (n ∈ u ++ g.ghostFirst ++ g.ghostSecond ++ w)) = true := by
    rw [List.any_eq_true]
    refine ⟨x, by rw [hgl, hxr]; exact List.mem_cons_self, ?_⟩
    rw [hL]
    simp
  unfold ghostCap
  rw [if_pos hany, hk]

theorem face_capF (dim : ℕ → ℕ) (ltr : ℕ → Letter) {g : CTree} (hg : g.isGhost = true)
    (hnd : g.legs.Nodup) (h₁ : g.ghostFirst.map ltr = g.ghostWord)
    (h₂ : g.ghostSecond.map ltr = WordNode.dualWord g.ghostWord) (hne : g.legs ≠ []) {rd A B P Q : List Item}
    (hrd : rd = A ++ (P ++ g.items ++ Q) ++ B)
    (hfree : ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun n => dim (ltr n).1) g.legs (fun ℓ' => g.cupInd ℓ' * R ((itemLegs rd).map ℓ')) ℓ =
      ghostCap dim g.ghostWord g.legs (itemLegs rd) R ((itemLegs (rd.filter (ghostKeep g.legs))).map ℓ) := by
  have hgl : g.legs = g.ghostFirst ++ g.ghostSecond := CTree.legs_ghost hg
  obtain ⟨hL, hL', hfr⟩ := face_shapeF hg hrd hfree
  set u := itemLegs A ++ itemLegs P
  set w := itemLegs Q ++ itemLegs B
  have hfu : ∀ n ∈ u, n ∉ g.legs := fun n hn => hfr n (List.mem_append_left _ hn)
  have hfw : ∀ n ∈ w, n ∉ g.legs := fun n hn => hfr n (List.mem_append_right _ hn)
  rw [hL, ghostCap_shape dim hg hne hfu R, hL']
  simp only [List.map_append, List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]
  have hnd' : (g.ghostFirst ++ g.ghostSecond).Nodup := hgl ▸ hnd
  have := sumVars_cap dim ltr hnd' h₁ h₂ (u := u) (v := w)
    (fun n hn hn' => hfu n hn (hgl ▸ hn')) (fun n hn hn' => hfw n hn (hgl ▸ hn')) R ℓ
  rw [← this, hgl]
  congr 1
  funext ℓ'
  simp only [List.map_append]
  rfl

end FacesF

/-! ### The value and the invariant with the first ghost of a fringe removed -/

section FringeValue

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {e : D} (he : e ∈ st.blacks.flatten)
  (hg : (st.fringes e).any fringeHasGhost = true)

include hu in
theorem uinv_fringeLegs_nodup : (st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e).Nodup := by
  have h := uinv_objLegs_nodup hu
  unfold OState.objLegs at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

include hu he hg in
theorem fringe_ghost_legs : ∃ X Z : List ℕ, st.deco.fringeLegs e = X ++ (fringeGhost (st.fringes e)).legs ++ Z ∧
    intervalLegs (fringeDrop (st.fringes e)) = X ++ Z ∧ (X ++ (fringeGhost (st.fringes e)).legs ++ Z).Nodup := by
  obtain ⟨X, Z, e₁, e₂⟩ := intervalLegs_fringeDrop hg
  refine ⟨X, Z, e₁, e₂, ?_⟩
  rw [← e₁]
  exact (List.nodup_flatMap.mp (uinv_fringeLegs_nodup hu)).1 e he

include hu he hg in
theorem fringe_ghost_in : ∀ n ∈ (fringeGhost (st.fringes e)).legs, n ∈ st.deco.fringeLegs e := by
  obtain ⟨X, Z, e₁, -, -⟩ := fringe_ghost_legs hu he hg
  intro n hn
  rw [e₁]
  exact List.mem_append_left _ (List.mem_append_right _ hn)

include hu he hg in
theorem fringe_ghost_not_tree : ∀ v ∈ st.verts, ∀ n ∈ v.tree.legs, n ∉ (fringeGhost (st.fringes e)).legs :=
  fun v hv n hn hn' => (uinv_legs_split hu).2 n (List.mem_flatMap.mpr ⟨v, hv, hn⟩)
    (List.mem_flatMap.mpr ⟨e, he, fringe_ghost_in hu he hg n hn'⟩)

include hu he hg in
theorem fringe_ghost_not_seg : ∀ d, st.black d = false → ∀ n ∈ itemLegs (st.seg d),
    n ∉ (fringeGhost (st.fringes e)).legs := by
  intro d hd n hn
  obtain ⟨u, hu', hdu⟩ := uinv_white_mem hu hd
  exact fringe_ghost_not_tree hu he hg u hu' n (uinv_seg_legs hu hu' hdu hd n hn)

include hu he hg in
theorem fringe_ghost_not_other : ∀ e' ∈ st.blacks.flatten, e' ≠ e → ∀ n ∈ st.deco.fringeLegs e',
    n ∉ (fringeGhost (st.fringes e)).legs := by
  intro e' he' hne n hn hn'
  have hpw := (List.nodup_flatMap.mp (uinv_fringeLegs_nodup hu)).2
  have hbnd : st.blacks.flatten.Nodup := by
    have := hu.records.faceNodup
    simp only [List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  have : Std.Symm (fun x y : D => List.Disjoint (st.deco.fringeLegs x) (st.deco.fringeLegs y)) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hd : List.Disjoint (st.deco.fringeLegs e') (st.deco.fringeLegs e) := hpw.forall he' he hne
  exact hd hn (fringe_ghost_in hu he hg n hn')

include hu he hg in
theorem fringe_ghost_mem : ∀ n ∈ (fringeGhost (st.fringes e)).legs, n ∈ st.legs := fun n hn =>
  hu.legs_obj.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, he, fringe_ghost_in hu he hg n hn⟩)))

include hu he hg in
theorem fringe_ghost_nodup : (fringeGhost (st.fringes e)).legs.Nodup := by
  obtain ⟨X, Z, -, -, h⟩ := fringe_ghost_legs hu he hg
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

include hu he hg in
/-- The ghost of the fringes is a well-formed ghost reading its letters. -/
theorem fringe_ghost_read : ∃ sh : Bool, (fringeGhost (st.fringes e)).WF (Kt.strand sh) letters ∧
    (fringeGhost (st.fringes e)).NodesRead (Kt.strand sh) st.ltr := by
  obtain ⟨f, hf, hs | hs⟩ := fringeGhost_spec hg
  · obtain ⟨-, hwf, hword, -⟩ := hu.fringe_ok e f hf
    rw [hs.2]
    exact ⟨f.1, hwf, (CTree.nodesRead_iff st.ltr f.2 hwf).mp hword.symm⟩
  · obtain ⟨-, hwf, hword, -⟩ := hu.fringe_ok e f hf
    rw [hs.2]
    exact ⟨f.1, CTree.wf_theGhost hwf,
      CTree.nodesRead_theGhost ((CTree.nodesRead_iff st.ltr f.2 hwf).mp hword.symm)⟩

end FringeValue

section FacesGeneric

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds₀ : List D} (hp : st.pieces = [.face ds₀])

include hu hp in
/-- **The faces capped at a block read once**: when every face reads the legs of the ghost `g` only in the face
holding the dart `q`, as one block there, summing them against the cups of `g` caps that face and keeps the others. -/
theorem faces_cap_generic {g : CTree} (hgg : g.isGhost = true) (hnd : g.legs.Nodup)
    (h₁ : g.ghostFirst.map st.ltr = g.ghostWord) (h₂ : g.ghostSecond.map st.ltr = WordNode.dualWord g.ghostWord)
    {q : D} (hqc : st.C.faceColour q = false)
    (free : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, q ∉ L →
      ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs)
    (block : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, q ∈ L → ∃ A B P Q : List Item,
      st.deco.reading L = A ++ (P ++ g.items ++ Q) ++ B ∧
        ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs)
    (R₀ : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (st.frame.ldim Kt) g.legs (fun ℓ' => g.cupInd ℓ' *
        ((st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod *
          R₀ ((itemLegs (st.deco.reading ds₀)).map ℓ'))) ℓ =
      (st.whites.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
          ((itemLegs ((st.deco.reading w.ds).filter (ghostKeep g.legs))).map ℓ)).prod *
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading ds₀)) R₀
          ((itemLegs ((st.deco.reading ds₀).filter (ghostKeep g.legs))).map ℓ) := by
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hFw : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  have keepL : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, q ∉ L → ∀ (R : List ℕ → ℂ) (ℓ' : ℕ → ℕ),
      (∀ n, n ∉ g.legs → ℓ' n = ℓ n) →
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
            ((itemLegs ((st.deco.reading L).filter (ghostKeep g.legs))).map ℓ) =
          R ((itemLegs (st.deco.reading L)).map ℓ') := fun L hL hq R ℓ' hℓ =>
    face_keepF Kt.dim g.ghostWord (free L hL hq) R hℓ
  by_cases hne : g.legs = []
  · have hfree' : ∀ L : List D, ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs := fun L n _ => by simp [hne]
    have hcup : g.cupInd ℓ = 1 := by
      have e := CTree.legs_ghost hgg
      rw [hne] at e
      have e₁ : g.ghostFirst = [] := (List.append_eq_nil_iff.mp e.symm).1
      have e₂ : g.ghostSecond = [] := (List.append_eq_nil_iff.mp e.symm).2
      simp [CTree.cupInd, e₁, e₂]
    rw [hne]
    show g.cupInd ℓ * _ = _
    rw [hcup, one_mul, ← hne, face_keepF Kt.dim g.ghostWord (hfree' ds₀) R₀ (ℓ' := ℓ) fun _ _ => rfl]
    congr 1
    congr 1
    exact List.map_congr_left fun w _ =>
      (face_keepF Kt.dim g.ghostWord (hfree' w.ds) w.R (ℓ' := ℓ) fun _ _ => rfl).symm
  have capL : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, q ∈ L → ∀ R : List ℕ → ℂ,
      sumVars (st.frame.ldim Kt) g.legs (fun ℓ' => g.cupInd ℓ' * R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ =
        ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
          ((itemLegs ((st.deco.reading L).filter (ghostKeep g.legs))).map ℓ) := by
    intro L hL hq R
    obtain ⟨A, B, P, Q, hrd, hfree⟩ := block L hL hq
    exact face_capF Kt.dim st.ltr hgg hnd h₁ h₂ hne hrd hfree R ℓ
  have hnodup := hu.records.faceNodup
  have cover := hu.records.face_cover q
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (hb | hw) | hq₀
  · obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hb
    rw [(hu.records.blackCycle L hL).2 _ hqL] at hqc
    exact absurd hqc (by decide)
  · obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hL
    obtain ⟨W₁, W₂, hW⟩ := List.append_of_mem hw₀
    have hLs : st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces =
        (st.blacks ++ W₁.map (·.ds)) ++ w₀.ds :: (W₂.map (·.ds) ++ [ds₀]) := by
      rw [hW, hp]; simp [facePieces]
    have hnot := not_mem_of_flatten_nodup hnodup hLs hqL
    have hnotW : ∀ w ∈ W₁ ++ W₂, q ∉ w.ds := fun w hw' hq => by
      rcases List.mem_append.mp hw' with h | h
      · exact hnot w.ds (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))) hq
      · exact hnot w.ds (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))) hq
    have hnot₀ : q ∉ ds₀ := hnot ds₀ (by simp)
    have hwW : ∀ w ∈ W₁ ++ W₂, w ∈ st.whites := fun w hw' => by
      rw [hW]
      rcases List.mem_append.mp hw' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rw [hW]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    set C₁ := (W₁.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.reading w.ds).filter (ghostKeep g.legs))).map ℓ)).prod
    set C₂ := (W₂.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.reading w.ds).filter (ghostKeep g.legs))).map ℓ)).prod
    set C₀ := ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading ds₀)) R₀
      ((itemLegs ((st.deco.reading ds₀).filter (ghostKeep g.legs))).map ℓ)
    rw [sumVars_congr_on _ g.legs _ (fun ℓ' => (C₁ * C₂ * C₀) *
      (g.cupInd ℓ' * w₀.R ((itemLegs (st.deco.reading w₀.ds)).map ℓ'))) ℓ fun ℓ' hv' => by
        have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
        have e₁ : (W₁.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C₁ := by
          congr 1
          exact List.map_congr_left fun w hw' =>
            (keepL w.ds (hFw w (hwW w (List.mem_append_left _ hw'))) (hnotW w (List.mem_append_left _ hw'))
              w.R ℓ' hℓ).symm
        have e₂ : (W₂.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C₂ := by
          congr 1
          exact List.map_congr_left fun w hw' =>
            (keepL w.ds (hFw w (hwW w (List.mem_append_right _ hw'))) (hnotW w (List.mem_append_right _ hw'))
              w.R ℓ' hℓ).symm
        rw [e₁, e₂, ← keepL ds₀ hds hnot₀ R₀ ℓ' hℓ]
        ring]
    rw [sumVars_mul_left, capL w₀.ds (hFw w₀ hw₀) hqL w₀.R]
    ring
  · rw [hp] at hq₀
    simp only [facePieces, List.flatten_cons, List.flatten_nil, List.append_nil] at hq₀
    have hLs : st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces =
        (st.blacks ++ st.whites.map (·.ds)) ++ ds₀ :: [] := by
      rw [hp]; simp [facePieces]
    have hnot := not_mem_of_flatten_nodup hnodup hLs hq₀
    have hnotW : ∀ w ∈ st.whites, q ∉ w.ds := fun w hw' hq =>
      hnot w.ds (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hw'))) hq
    set C := (st.whites.map fun w => ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.deco.reading w.ds).filter (ghostKeep g.legs))).map ℓ)).prod
    rw [sumVars_congr_on _ g.legs _ (fun ℓ' => C *
      (g.cupInd ℓ' * R₀ ((itemLegs (st.deco.reading ds₀)).map ℓ'))) ℓ fun ℓ' hv' => by
        have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
        have e₁ : (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod = C := by
          congr 1
          exact List.map_congr_left fun w hw' => (keepL w.ds (hFw w hw') (hnotW w hw') w.R ℓ' hℓ).symm
        rw [e₁]
        ring]
    rw [sumVars_mul_left, capL ds₀ hds hq₀ R₀]

end FacesGeneric

section FringeDrop

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds₀ : List D} (hp : st.pieces = [.face ds₀]) {e : D}
  (he : e ∈ st.blacks.flatten) (hg : (st.fringes e).any fringeHasGhost = true)

theorem dropFringe₁_deco (Kt : OpenKit) (st : OState D) (e : D) :
    (st.dropFringe₁ Kt e).deco =
      ⟨st.deco.right, st.deco.shore, st.deco.cname, st.deco.seg,
        Function.update st.deco.fringes e (fringeDrop (st.fringes e))⟩ := rfl

include hu he hg in
/-- **The readings with the first ghost of the fringes removed** are the readings without its legs. -/
theorem dropFringe₁_reading {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (st.dropFringe₁ Kt e).deco.reading L = (st.deco.reading L).filter (ghostKeep (fringeGhost (st.fringes e)).legs) := by
  obtain ⟨X, Z, e₁, e₂, hnd⟩ := fringe_ghost_legs hu he hg
  rw [dropFringe₁_deco]
  refine st.deco.reading_updFringe e _ ?_ (fun w' hw' => ?_) (fun w hw hne => ?_)
  · show intervalLegs (fringeDrop (st.fringes e)) = _
    rw [e₂, e₁, List.filter_append, List.filter_append]
    have h₁ : X.filter (fun n => !decide (n ∈ (fringeGhost (st.fringes e)).legs)) = X :=
      List.filter_eq_self.mpr fun n hn => by
        have : n ∉ (fringeGhost (st.fringes e)).legs := fun h =>
          (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 n hn n h rfl
        simp [this]
    have h₂ : Z.filter (fun n => !decide (n ∈ (fringeGhost (st.fringes e)).legs)) = Z :=
      List.filter_eq_self.mpr fun n hn => by
        have : n ∉ (fringeGhost (st.fringes e)).legs := fun h =>
          (List.nodup_append.mp hnd).2.2 n (List.mem_append_right _ h) n hn rfl
        simp [this]
    have h₃ : (fringeGhost (st.fringes e)).legs.filter
        (fun n => !decide (n ∈ (fringeGhost (st.fringes e)).legs)) = [] :=
      List.filter_eq_nil_iff.mpr fun n hn => by simp [hn]
    rw [h₁, h₂, h₃, List.append_nil]
  · have hw := uinv_face_white hu hL w' hw'
    exact fringe_ghost_not_seg hu he hg _ (by show st.black (st.S.right _) = false; rw [OState.black_right]; exact hw)
  · exact fringe_ghost_not_other hu he hg _ (uinv_right_black hu hL hw) hne

include hu he hg in
theorem fringe_face_free : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.right e ∉ L →
    ∀ n ∈ itemLegs (st.deco.reading L), n ∉ (fringeGhost (st.fringes e)).legs := by
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  intro L hL hq n hn hng
  rcases st.deco.mem_reading' (mem_itemLegs'.mp hn) with ⟨w, hw, hx⟩ | ⟨w', hw', hx⟩
  · obtain ⟨m, hm, e'⟩ := List.mem_map.mp hx
    have hmn : m = n := Sum.inl.inj e'
    subst hmn
    have hne : st.deco.right w ≠ e := fun h => hq (by
      have := congrArg st.S.right h
      rw [show st.S.right (st.deco.right w) = w from hinv w] at this
      rw [← this]; exact hw)
    exact fringe_ghost_not_other hu he hg _ (uinv_right_black hu hL hw) hne m hm hng
  · exact fringe_ghost_not_seg hu he hg _ (by
        show st.black (st.S.right _) = false; rw [OState.black_right]; exact uinv_face_white hu hL w' hw')
      n (mem_itemLegs'.mpr hx) hng

include hu he hg in
theorem fringe_face_block : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.right e ∈ L →
    ∃ A B P Q : List Item, st.deco.reading L = A ++ (P ++ (fringeGhost (st.fringes e)).items ++ Q) ++ B ∧
      ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ (fringeGhost (st.fringes e)).legs := by
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  set g := fringeGhost (st.fringes e) with hgdef
  have hgg : g.isGhost = true := fringeGhost_isGhost hg
  intro L hL hq
  obtain ⟨X, Z, e₁, -, hnd⟩ := fringe_ghost_legs hu he hg
  rw [← hgdef] at e₁ hnd
  obtain ⟨A, B, hrd, hAB⟩ := st.deco.reading_split_fringe (uinv_face_nodup hu hL) hq
  have hgi : g.items = g.legs.map Sum.inl := by rw [CTree.items_ghost hgg, CTree.legs_ghost hgg]
  refine ⟨A, B, X.map Sum.inl, Z.map Sum.inl, ?_, ?_⟩
  · rw [hrd]
    show A ++ (st.deco.fringeLegs (st.S.right (st.S.right e))).map Sum.inl ++ B = _
    rw [hinv, e₁, hgi]
    simp [List.append_assoc]
  · intro n hn hng
    rcases List.mem_append.mp hn with hn | hn
    · rw [← itemLegs_append] at hn
      rcases hAB _ (mem_itemLegs'.mp hn) with ⟨w', hw', hne, hx⟩ | ⟨w', hw', hx⟩
      · obtain ⟨m, hm, e'⟩ := List.mem_map.mp hx
        have hmn : m = n := Sum.inl.inj e'
        subst hmn
        have hne' : st.deco.right w' ≠ e := fun h => hne (by
          have := congrArg st.S.right h
          rw [show st.S.right (st.deco.right w') = w' from hinv w'] at this
          exact this)
        exact fringe_ghost_not_other hu he hg _ (uinv_right_black hu hL hw') hne' m hm hng
      · exact fringe_ghost_not_seg hu he hg _ (by show st.black (st.S.right _) = false; rw [OState.black_right]; exact uinv_face_white hu hL w' hw')
          n (mem_itemLegs'.mpr hx) hng
    · rw [itemLegs_map_inl, itemLegs_map_inl] at hn
      rcases List.mem_append.mp hn with hn | hn
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 n hn n hng rfl
      · exact (List.nodup_append.mp hnd).2.2 n (List.mem_append_right _ hng) n hn rfl

include hu hp he hg in
/-- **The faces with the first ghost of the fringes removed.** -/
theorem faces_dropFringe (κ ℓ : ℕ → ℕ) :
    sumVars (st.frame.ldim Kt) (fringeGhost (st.fringes e)).legs
        (fun ℓ' => (fringeGhost (st.fringes e)).cupInd ℓ' * (st.frame.regionProd ℓ' * st.frame.outerVal Kt κ ℓ')) ℓ =
      (st.dropFringe₁ Kt e).frame.regionProd ℓ * (st.dropFringe₁ Kt e).frame.outerVal Kt κ ℓ := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hgg : g.isGhost = true := fringeGhost_isGhost hg
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hFw : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨sh, hwf, hread⟩ := fringe_ghost_read hu he hg
  obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg hread
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  have hqc : st.C.faceColour (st.S.right e) = false := by
    have hb : st.C.faceColour e = true := by
      obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
      exact (hu.records.blackCycle L hL).2 e heL
    rw [st.C.colourAcrossEdge, hb]; rfl
  have hreg' : (st.dropFringe₁ Kt e).frame.regionProd ℓ = (st.whites.map fun w => ghostCap Kt.dim g.ghostWord g.legs
      (itemLegs (st.deco.reading w.ds)) w.R ((itemLegs ((st.deco.reading w.ds).filter (ghostKeep g.legs))).map ℓ)).prod := by
    show ((st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds))
      w.R⟩ : WRec D)).map fun w => w.R ((itemLegs ((st.dropFringe₁ Kt e).deco.reading w.ds)).map ℓ)).prod = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    show ghostCap _ _ _ _ w.R ((itemLegs ((st.dropFringe₁ Kt e).deco.reading w.ds)).map ℓ) = _
    rw [dropFringe₁_reading hu he hg (hFw w hw)]
  have hout' : (st.dropFringe₁ Kt e).frame.outerVal Kt κ ℓ = ghostCap Kt.dim g.ghostWord g.legs
      (itemLegs (st.deco.reading ds₀)) (rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
        ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1)))
      ((itemLegs ((st.deco.reading ds₀).filter (ghostKeep g.legs))).map ℓ) := by
    have hp' : (st.dropFringe₁ Kt e).pieces = [.face ds₀] := hp
    rw [outerVal_face hp', dropFringe₁_reading hu he hg hds]
    show rotMap (st.ghostOuterAt Kt g.legs g.ghostWord) 0 _ _ = _
    unfold OState.ghostOuterAt
    rw [hp]
    exact rotMap_rotMap_cancel _ (legShift_le _ _) ℓ
  rw [hreg', hout']
  have hlhs : ∀ ℓ' : ℕ → ℕ, st.frame.regionProd ℓ' * st.frame.outerVal Kt κ ℓ' =
      (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod *
        rotMap st.outerMap 0 (legShift (st.deco.reading ds₀) ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1))
          ((itemLegs (st.deco.reading ds₀)).map ℓ') := fun ℓ' => by
    rw [outerVal_face hp]
    rfl
  simp only [hlhs]
  exact faces_cap_generic hu hp hgg (fringe_ghost_nodup hu he hg) h₁ h₂ hqc (fringe_face_free hu he hg)
    (fringe_face_block hu he hg) _ ℓ

end FringeDrop

section FringeDrop₂

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds₀ : List D} (hp : st.pieces = [.face ds₀]) {e : D}
  (he : e ∈ st.blacks.flatten) (hg : (st.fringes e).any fringeHasGhost = true)

theorem list_prod_smul_mid {n : ℕ} (A B : List (Matrix (Fin n) (Fin n) ℂ)) (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (A ++ (c • M) :: B).prod = c • (A ++ M :: B).prod := by
  simp only [List.prod_append, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul]

include hu he hg in
/-- **The host traces split off the cups of the first ghost of the fringes.** -/
theorem hostProd_dropFringe (laws : KitLaws Kt letters decs) (κ ℓ ℓ' : ℕ → ℕ)
    (hb : ∀ n ∈ st.legs, ℓ' n < Kt.dim (st.ltr n).1)
    (hℓ : ∀ n, n ∉ (fringeGhost (st.fringes e)).legs → ℓ' n = ℓ n) :
    st.frame.hostProd Kt κ ℓ' =
      (fringeGhost (st.fringes e)).cupInd ℓ' * (st.dropFringe₁ Kt e).frame.hostProd Kt κ ℓ := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hbnd : st.blacks.flatten.Nodup := by
    have := hu.records.faceNodup
    simp only [List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  obtain ⟨L₀, hL₀, heL⟩ := List.mem_flatten.mp he
  obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hL₀
  have hnotB := not_mem_of_flatten_nodup hbnd hB heL
  have hL₀nd : L₀.Nodup := (hu.records.blackCycle L₀ hL₀).1.nodup
  obtain ⟨C₁, C₂, hC⟩ := List.append_of_mem heL
  have hnotC : ∀ x ∈ C₁ ++ C₂, x ≠ e := by
    intro x hx hxe
    subst hxe
    rw [hC] at hL₀nd
    rcases List.mem_append.mp hx with h | h
    · exact (List.nodup_append.mp hL₀nd).2.2 x h x List.mem_cons_self rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hL₀nd).2.1).1 h
  -- a dart other than `e` keeps its fringe matrix
  have hother : ∀ x ∈ st.blacks.flatten, x ≠ e → fringeMat Kt (st.fringes x) κ ℓ' =
      fringeMat Kt ((st.dropFringe₁ Kt e).fringes x) κ ℓ := fun x hx hxe => by
    show _ = fringeMat Kt (Function.update st.fringes e (fringeDrop (st.fringes e)) x) κ ℓ
    rw [Function.update_of_ne hxe]
    exact fringeMat_congr_legs _ _ fun n hn => hℓ n (fringe_ghost_not_other hu he hg x hx hxe n hn)
  -- the dart `e`
  obtain ⟨X, Z, e₁, e₂, hnd⟩ := fringe_ghost_legs hu he hg
  have hok : ∀ f ∈ st.fringes e, f.2.WF (Kt.strand f.1) letters ∧ f.2.NodesRead (Kt.strand f.1) st.ltr :=
    fun f hf => by
      obtain ⟨-, hwf, hword, -⟩ := hu.fringe_ok e f hf
      exact ⟨hwf, (CTree.nodesRead_iff st.ltr f.2 hwf).mp hword.symm⟩
  have hbe : ∀ n ∈ intervalLegs (st.fringes e), ℓ' n < Kt.dim (st.ltr n).1 := fun n hn =>
    hb n (hu.legs_obj.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, he, hn⟩))))
  have hfe : fringeMat Kt (st.fringes e) κ ℓ' = g.cupInd ℓ' • fringeMat Kt ((st.dropFringe₁ Kt e).fringes e) κ ℓ := by
    rw [fringeMat_fringeDrop laws st.ltr κ ℓ' hg hok hbe]
    show _ = _ • fringeMat Kt (Function.update st.fringes e (fringeDrop (st.fringes e)) e) κ ℓ
    rw [Function.update_self]
    congr 1
    refine fringeMat_congr_legs _ _ fun n hn => hℓ n ?_
    change n ∈ intervalLegs (fringeDrop (st.fringes e)) at hn
    rw [e₂] at hn
    intro hng
    rcases List.mem_append.mp hn with hn | hn
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 n hn n hng rfl
    · exact (List.nodup_append.mp hnd).2.2 n (List.mem_append_right _ hng) n hn rfl
  -- the host words
  have hword : ∀ L ∈ st.blacks, e ∉ L →
      st.deco.hostWord Kt L κ ℓ' = (st.dropFringe₁ Kt e).deco.hostWord Kt L κ ℓ := fun L hL heL' =>
    Deco.hostWord_congr _ _ L _ _ _ _ fun x hx => ⟨hother x (List.mem_flatten.mpr ⟨L, hL, hx⟩)
      (fun h => heL' (h ▸ hx)), rfl, rfl⟩
  have hword₀ : st.deco.hostWord Kt L₀ κ ℓ' = g.cupInd ℓ' • (st.dropFringe₁ Kt e).deco.hostWord Kt L₀ κ ℓ := by
    set F := fun x => fringeMat Kt (st.deco.fringes x) κ ℓ' *
      cornerAt Kt (st.deco.shore (st.deco.right x)) (κ (st.deco.cname (st.deco.right x))) with hFdef
    set G := fun x => fringeMat Kt ((st.dropFringe₁ Kt e).deco.fringes x) κ ℓ *
      cornerAt Kt (st.deco.shore (st.deco.right x)) (κ (st.deco.cname (st.deco.right x))) with hGdef
    have e₃ : st.deco.hostWord Kt L₀ κ ℓ' = (L₀.map F).prod := rfl
    have e₄ : (st.dropFringe₁ Kt e).deco.hostWord Kt L₀ κ ℓ = (L₀.map G).prod := rfl
    have hFG : ∀ x ∈ C₁ ++ C₂, F x = G x := fun x hx => by
      have hxm : x ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L₀, hL₀, by
        rw [hC]
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩
      show fringeMat Kt (st.fringes x) κ ℓ' * _ = fringeMat Kt ((st.dropFringe₁ Kt e).fringes x) κ ℓ * _
      rw [hother x hxm (hnotC x hx)]
    have hFe : F e = g.cupInd ℓ' • G e := by
      show fringeMat Kt (st.fringes e) κ ℓ' * _ = _ • (fringeMat Kt ((st.dropFringe₁ Kt e).fringes e) κ ℓ * _)
      rw [hfe, Matrix.smul_mul]
    rw [e₃, e₄, hC, List.map_append, List.map_cons, List.map_append, List.map_cons,
      List.map_congr_left fun x hx => hFG x (List.mem_append_left _ hx),
      List.map_congr_left fun x hx => hFG x (List.mem_append_right _ hx), hFe, list_prod_smul_mid]
  show (st.blacks.map fun L => Matrix.trace (st.deco.hostWord Kt L κ ℓ')).prod =
    g.cupInd ℓ' * (st.blacks.map fun L => Matrix.trace ((st.dropFringe₁ Kt e).deco.hostWord Kt L κ ℓ)).prod
  rw [hB, List.map_append, List.map_cons, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.prod_append, List.prod_cons, hword₀, Matrix.trace_smul, smul_eq_mul]
  rw [List.map_congr_left (l := B₁) fun L hL => by
      rw [hword L (by rw [hB]; exact List.mem_append_left _ hL) (hnotB L (List.mem_append_left _ hL))],
    List.map_congr_left (l := B₂) fun L hL => by
      rw [hword L (by rw [hB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hL))
        (hnotB L (List.mem_append_right _ hL))]]
  ring

include hu hp he hg in
/-- **The value is kept when the first ghost of the fringes is removed.** -/
theorem value_dropFringe₁ (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.dropFringe₁ Kt e).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hnd := hu.legs_nodup
  have hgnd := fringe_ghost_nodup hu he hg
  have hgsub := fringe_ghost_mem hu he hg
  have hperm : st.legs.Perm ((st.legs.filter fun n => !decide (n ∈ g.legs)) ++ g.legs) := by
    have h₁ := List.filter_append_perm (fun n => !decide (n ∈ g.legs)) st.legs
    refine h₁.symm.trans (List.Perm.append_left _ ?_)
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) hgnd).mpr fun n => ?_
    simp only [List.mem_filter, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hgsub n h, h⟩⟩
  unfold OState.value Frame.value
  refine sumVars_congr_on _ _ _ _ _ fun κ hκ => ?_
  show sumVars (st.frame.ldim Kt) (st.legs.filter fun n => !decide (n ∈ g.legs))
      (fun ℓ => (st.dropFringe₁ Kt e).frame.integrand Kt κ ℓ) (fun _ => 0) =
    sumVars (st.frame.ldim Kt) st.legs (fun ℓ => st.frame.integrand Kt κ ℓ) (fun _ => 0)
  rw [sumVars_perm _ hperm hnd, sumVars_append]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ hℓv => ?_
  rw [sumVars_congr_on _ g.legs _ (fun ℓ' => ((st.dropFringe₁ Kt e).frame.vertexProd Kt κ ℓ *
      (st.dropFringe₁ Kt e).frame.hostProd Kt κ ℓ) * (g.cupInd ℓ' * (st.frame.regionProd ℓ' *
        st.frame.outerVal Kt κ ℓ'))) ℓ fun ℓ' hv' => by
      have hℓ : ∀ n, n ∉ g.legs → ℓ' n = ℓ n := hv'.2
      have hb : ∀ n ∈ st.legs, ℓ' n < Kt.dim (st.ltr n).1 := fun n hn => by
        by_cases h : n ∈ g.legs
        · exact hv'.1 n h
        · rw [hℓ n h]
          exact hℓv.1 n (List.mem_filter.mpr ⟨hn, by simp [h]⟩)
      have hvert : st.frame.vertexProd Kt κ ℓ' = (st.dropFringe₁ Kt e).frame.vertexProd Kt κ ℓ := by
        show (st.verts.map fun u => st.deco.vertexVal Kt u κ ℓ').prod =
          (st.verts.map fun u => (st.dropFringe₁ Kt e).deco.vertexVal Kt u κ ℓ).prod
        congr 1
        refine List.map_congr_left fun u hu' => ?_
        exact CTree.val_congr_legs _ _ _ fun n hn => hℓ n (fringe_ghost_not_tree hu he hg u hu' n hn)
      unfold Frame.integrand
      rw [hvert, hostProd_dropFringe hu he hg laws κ ℓ ℓ' hb hℓ]
      ring]
  rw [sumVars_mul_left, faces_dropFringe hu hp he hg κ ℓ]
  unfold Frame.integrand
  ring

include hu he hg in
/-- **Planarity of a face capped at the first ghost of the fringes.** -/
theorem plane_dropFringe {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (R : List ℕ → ℂ)
    (hR : PM.mem (st.legWord (itemLegs (st.deco.reading L))) R) :
    PM.mem (st.legWord (itemLegs ((st.deco.reading L).filter (ghostKeep (fringeGhost (st.fringes e)).legs))))
      (ghostCap Kt.dim (fringeGhost (st.fringes e)).ghostWord (fringeGhost (st.fringes e)).legs
        (itemLegs (st.deco.reading L)) R) := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hgg : g.isGhost = true := fringeGhost_isGhost hg
  by_cases hq : st.S.right e ∈ L
  · by_cases hne : g.legs = []
    · have hfree : ∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs := fun n _ => by simp [hne]
      rw [ghostCap_of_free _ _ hfree, filter_ghostKeep_of_free hfree]
      exact hR
    obtain ⟨A, B, P, Q, hrd, hfree⟩ := fringe_face_block hu he hg L hL hq
    obtain ⟨hL₁, hL₂, hfr⟩ := face_shapeF hgg hrd hfree
    obtain ⟨sh, hwf, hread⟩ := fringe_ghost_read hu he hg
    obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg hread
    rw [hL₁, ghostCap_shape Kt.dim hgg hne (fun n hn => hfr n (List.mem_append_left _ hn)) R, hL₂]
    rw [hL₁] at hR
    have hw : st.legWord ((itemLegs A ++ itemLegs P) ++ g.ghostFirst ++ g.ghostSecond ++ (itemLegs Q ++ itemLegs B)) =
        st.legWord (itemLegs A ++ itemLegs P) ++ g.ghostWord ++ WordNode.dualWord g.ghostWord ++
          st.legWord (itemLegs Q ++ itemLegs B) := by
      simp only [OState.legWord, List.map_append, h₁, h₂]
    rw [hw] at hR
    have := PM.cap hR
    have hlu : (st.legWord (itemLegs A ++ itemLegs P)).length = (itemLegs A ++ itemLegs P).length :=
      List.length_map _
    rw [hlu] at this
    show PM.mem (((itemLegs A ++ itemLegs P) ++ (itemLegs Q ++ itemLegs B)).map st.ltr) _
    rw [List.map_append]
    exact this
  · have hfree := fringe_face_free hu he hg L hL hq
    rw [ghostCap_of_free _ _ hfree, filter_ghostKeep_of_free hfree]
    exact hR

include hu hp he hg in
/-- **The state with the first ghost of the fringes removed keeps the invariant.** -/
theorem uinv_dropFringe₁ : UInv Kt letters decs PM (st.dropFringe₁ Kt e) := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hFw : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨X, Z, e₁, e₂, hXnd⟩ := fringe_ghost_legs hu he hg
  have hbnd : st.blacks.flatten.Nodup := by
    have := hu.records.faceNodup
    simp only [List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  refine
    { records := ?_
      cname_inj := hu.cname_inj
      cname_mark := hu.cname_mark
      corners := hu.corners
      items := hu.items
      seg_legs := hu.seg_legs
      tree_ok := hu.tree_ok
      leaves_nodup := hu.leaves_nodup
      fringe_ok := ?_
      legs_nodup := hu.legs_nodup.filter _
      legs_obj := ?_
      region_mem := ?_
      pieces_face := hu.pieces_face
      outer_plane := ?_
      sel := hu.sel
      supply := hu.supply }
  · have e₂' : (st.dropFringe₁ Kt e).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map _).map _ = _
      rw [List.map_map]
      rfl
    rw [show (st.dropFringe₁ Kt e).verts = st.verts from rfl, e₂']
    exact hu.records
  · intro d f hf
    by_cases hde : d = e
    · subst hde
      change f ∈ Function.update st.fringes d (fringeDrop (st.fringes d)) d at hf
      rw [Function.update_self] at hf
      obtain ⟨f₀, hf₀, rfl | rfl⟩ := mem_fringeDrop hf
      · exact hu.fringe_ok d f hf₀
      · obtain ⟨hl, hwf, hword, hdecs⟩ := hu.fringe_ok d f₀ hf₀
        have hread := (CTree.nodesRead_iff st.ltr f₀.2 hwf).mp hword.symm
        have hwf' := CTree.wf_dropGhost hwf
        exact ⟨by rw [CTree.leaves_dropGhost]; exact hl, hwf',
          ((CTree.nodesRead_iff st.ltr _ hwf').mpr (CTree.nodesRead_dropGhost hread)).symm,
          CTree.decsIn_dropGhost hdecs⟩
    · change f ∈ Function.update st.fringes e (fringeDrop (st.fringes e)) d at hf
      rw [Function.update_of_ne hde] at hf
      exact hu.fringe_ok d f hf
  · have hT : treePieces st.pieces = [] := by rw [hp]; rfl
    have hfreeL : ∀ {l : List ℕ}, (∀ n ∈ l, n ∉ g.legs) → l.filter (fun n => !decide (n ∈ g.legs)) = l :=
      fun h => List.filter_eq_self.mpr fun n hn => by simp [h n hn]
    obtain ⟨F₁, F₂, hF⟩ := List.append_of_mem he
    have hnotF : ∀ x ∈ F₁ ++ F₂, x ≠ e := by
      intro x hx hxe
      subst hxe
      rw [hF] at hbnd
      rcases List.mem_append.mp hx with h | h
      · exact (List.nodup_append.mp hbnd).2.2 x h x List.mem_cons_self rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp hbnd).2.1).1 h
    have hfl : ∀ x, x ≠ e → (st.dropFringe₁ Kt e).deco.fringeLegs x = st.deco.fringeLegs x := fun x hx => by
      show (Function.update st.fringes e (fringeDrop (st.fringes e)) x).flatMap _ = _
      rw [Function.update_of_ne hx]
      rfl
    have hfle : (st.dropFringe₁ Kt e).deco.fringeLegs e = X ++ Z := by
      show (Function.update st.fringes e (fringeDrop (st.fringes e)) e).flatMap _ = _
      rw [Function.update_self]
      exact e₂
    have hobj : (st.dropFringe₁ Kt e).objLegs = st.objLegs.filter fun n => !decide (n ∈ g.legs) := by
      unfold OState.objLegs
      rw [show (st.dropFringe₁ Kt e).pieces = st.pieces from rfl, hT,
        show (st.dropFringe₁ Kt e).verts = st.verts from rfl, show (st.dropFringe₁ Kt e).blacks = st.blacks from rfl,
        hF]
      simp only [List.flatMap_append, List.flatMap_cons, List.filter_append, List.flatMap_nil, List.filter_nil]
      have hv : (st.verts.flatMap fun u => u.tree.legs).filter (fun n => !decide (n ∈ g.legs)) =
          st.verts.flatMap fun u => u.tree.legs := hfreeL fun n hn => by
        obtain ⟨u, hu', hn'⟩ := List.mem_flatMap.mp hn
        exact fringe_ghost_not_tree hu he hg u hu' n hn'
      have hF₁ : (F₁.flatMap fun x => (st.dropFringe₁ Kt e).deco.fringeLegs x) =
          F₁.flatMap fun x => st.deco.fringeLegs x :=
        List.flatMap_congr fun x hx => hfl x (hnotF x (List.mem_append_left _ hx))
      have hF₂ : (F₂.flatMap fun x => (st.dropFringe₁ Kt e).deco.fringeLegs x) =
          F₂.flatMap fun x => st.deco.fringeLegs x :=
        List.flatMap_congr fun x hx => hfl x (hnotF x (List.mem_append_right _ hx))
      have hfree₁ : (F₁.flatMap fun x => st.deco.fringeLegs x).filter (fun n => !decide (n ∈ g.legs)) =
          F₁.flatMap fun x => st.deco.fringeLegs x := hfreeL fun n hn => by
        obtain ⟨x, hx, hn'⟩ := List.mem_flatMap.mp hn
        exact fringe_ghost_not_other hu he hg x (by rw [hF]; exact List.mem_append_left _ hx)
          (hnotF x (List.mem_append_left _ hx)) n hn'
      have hfree₂ : (F₂.flatMap fun x => st.deco.fringeLegs x).filter (fun n => !decide (n ∈ g.legs)) =
          F₂.flatMap fun x => st.deco.fringeLegs x := hfreeL fun n hn => by
        obtain ⟨x, hx, hn'⟩ := List.mem_flatMap.mp hn
        exact fringe_ghost_not_other hu he hg x (by rw [hF]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
          (hnotF x (List.mem_append_right _ hx)) n hn'
      have hee : (st.deco.fringeLegs e).filter (fun n => !decide (n ∈ g.legs)) = X ++ Z := by
        rw [e₁, List.filter_append, List.filter_append]
        have h₁ : X.filter (fun n => !decide (n ∈ g.legs)) = X := hfreeL fun n hn hn' =>
          (List.nodup_append.mp (List.nodup_append.mp hXnd).1).2.2 n hn n hn' rfl
        have h₂ : Z.filter (fun n => !decide (n ∈ g.legs)) = Z := hfreeL fun n hn hn' =>
          (List.nodup_append.mp hXnd).2.2 n (List.mem_append_right _ hn') n hn rfl
        have h₃ : g.legs.filter (fun n => !decide (n ∈ g.legs)) = [] := List.filter_eq_nil_iff.mpr fun n hn => by
          simp [hn]
        rw [h₁, h₂, h₃, List.append_nil]
      rw [hv, hF₁, hF₂, hfree₁, hfree₂, hfle, hee]
    rw [hobj]
    exact hu.legs_obj.filter _
  · intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    show PM.mem ((st.dropFringe₁ Kt e).legWord (itemLegs ((st.dropFringe₁ Kt e).deco.reading w₀.ds))) _
    rw [dropFringe₁_reading hu he hg (hFw w₀ hw₀)]
    exact plane_dropFringe hu he hg (hFw w₀ hw₀) w₀.R (hu.region_mem w₀ hw₀)
  · intro hne
    have hpl := hu.outer_plane (by rw [hp]; simp)
    rw [OState.outerReading_face hp] at hpl
    rw [OState.outerReading_face (show (st.dropFringe₁ Kt e).pieces = [.face ds₀] from hp)]
    unfold afterMark at hpl ⊢
    rw [itemLegs_rotate] at hpl ⊢
    rw [dropFringe₁_reading hu he hg hds]
    have hgo' : (st.dropFringe₁ Kt e).outerMap = rotMap (ghostCap Kt.dim g.ghostWord g.legs
        (itemLegs (st.deco.reading ds₀)) (rotMap st.outerMap 0 (legShift (st.deco.reading ds₀)
          ((st.deco.reading ds₀).idxOf (Sum.inr markOne) + 1))))
        (legShift ((st.deco.reading ds₀).filter (ghostKeep g.legs))
          (((st.deco.reading ds₀).filter (ghostKeep g.legs)).idxOf (Sum.inr markOne) + 1)) 0 := by
      show st.ghostOuterAt Kt g.legs g.ghostWord = _
      unfold OState.ghostOuterAt
      rw [hp]
    rw [hgo']
    have h₀ := PlaneMaps.mem_rotMap PM (N := itemLegs (st.deco.reading ds₀)) (i := 0) (Nat.zero_le _)
      (legShift_le _ _) hpl
    rw [List.rotate_zero] at h₀
    have hG := plane_dropFringe hu he hg hds _ h₀
    exact PlaneMaps.mem_rotMap PM (legShift_le _ _) (Nat.zero_le _) (by rw [List.rotate_zero]; exact hG)

end FringeDrop₂

/-! ### All ghosts removed, in the trees and in the fringes -/

theorem fringeDrop_size : ∀ {fs : List (Bool × CTree)}, fs.any fringeHasGhost = true →
    ((fringeDrop fs).map fun f => f.2.size).sum < (fs.map fun f => f.2.size).sum
  | [], h => by simp at h
  | f :: fs, h => by
      by_cases h₁ : f.2.isGhost = true
      · have := CTree.size_pos f.2
        simp only [fringeDrop, h₁, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · by_cases h₂ : f.2.hasGhost = true
        · have := CTree.size_dropGhost h₂
          simp only [fringeDrop, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · have h₃ : fs.any fringeHasGhost = true := by
            rcases fringeHasGhost_cons.mp h with h | h | h
            · exact absurd h h₁
            · exact absurd h h₂
            · exact h
          have := fringeDrop_size h₃
          simp only [fringeDrop, h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega

section Iterate

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The number of nodes of the vertex trees. -/
def vertsSize (vs : List (VRec D)) : ℕ := (vs.map fun v => v.tree.size).sum

/-- The number of nodes of the fringe trees along the black faces. -/
def fringesSize (st : OState D) : ℕ :=
  (st.blacks.flatten.map fun e => ((st.fringes e).map fun f => f.2.size).sum).sum

/-- The number of nodes of all trees of the state. -/
def ghostSize (st : OState D) : ℕ := vertsSize st.verts + fringesSize st

theorem vertsSize_ghostVerts : ∀ {vs : List (VRec D)}, (∃ v ∈ vs, v.tree.hasGhost = true) →
    vertsSize (ghostVerts vs) < vertsSize vs
  | [], h => by simp at h
  | v :: vs, h => by
      by_cases hv : v.tree.hasGhost = true
      · have := CTree.size_dropGhost hv
        simp only [vertsSize, ghostVerts, hv, ↓reduceIte, List.map_cons, List.sum_cons] at this ⊢
        omega
      · have h' : ∃ u ∈ vs, u.tree.hasGhost = true := by
          obtain ⟨u, hu, hg⟩ := h
          rcases List.mem_cons.mp hu with rfl | hu
          · exact absurd hg hv
          · exact ⟨u, hu, hg⟩
        have := vertsSize_ghostVerts h'
        simp only [vertsSize, ghostVerts, hv, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at this ⊢
        omega

theorem ghostEdge_some {st : OState D} {e : D} (h : st.ghostEdge = some e) :
    e ∈ st.blacks.flatten ∧ (st.fringes e).any fringeHasGhost = true := by
  unfold OState.ghostEdge at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem ghostEdge_none {st : OState D} (h : st.ghostEdge = none) :
    ∀ e ∈ st.blacks.flatten, (st.fringes e).any fringeHasGhost = false := by
  unfold OState.ghostEdge at h
  intro e he
  simpa using List.find?_eq_none.mp h e he

namespace OState

/-- **The state with its first ghost removed**: the first ghost of the vertex trees, or else the first ghost of the
fringes along the black faces, when there is one. -/
def dropGhost (Kt : OpenKit) (st : OState D) : OState D :=
  if st.verts.any (fun v => v.tree.hasGhost) then st.dropGhost₁ Kt
  else match st.ghostEdge with
    | some e => st.dropFringe₁ Kt e
    | none => st

/-- **The state with every ghost removed**: the first ghost removed as many times as the trees have nodes. -/
def dropGhosts (Kt : OpenKit) (st : OState D) : OState D :=
  (OState.dropGhost Kt)^[ghostSize st] st

end OState

/-- A state has no ghost: none in its vertex trees, none in the fringes along its black faces. -/
def NoGhost (st : OState D) : Prop :=
  (∀ v ∈ st.verts, v.tree.hasGhost = false) ∧ ∀ e ∈ st.blacks.flatten, (st.fringes e).any fringeHasGhost = false

theorem dropGhost_of_noGhost (Kt : OpenKit) {st : OState D} (h : NoGhost st) : st.dropGhost Kt = st := by
  unfold OState.dropGhost
  rw [if_neg (by simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]; exact h.1)]
  cases hge : st.ghostEdge with
  | none => rfl
  | some e =>
      obtain ⟨he, hg⟩ := ghostEdge_some hge
      rw [h.2 e he] at hg
      exact absurd hg (by decide)

theorem noGhost_of_not (st : OState D) (hv : ¬ st.verts.any (fun v => v.tree.hasGhost) = true)
    (he : st.ghostEdge = none) : NoGhost st :=
  ⟨by simpa using hv, ghostEdge_none he⟩

theorem dropGhost_size (Kt : OpenKit) (st : OState D) (h : ¬ NoGhost st) :
    ghostSize (st.dropGhost Kt) < ghostSize st := by
  unfold OState.dropGhost
  split
  · rename_i hv
    have := vertsSize_ghostVerts (List.any_eq_true.mp hv)
    show vertsSize (ghostVerts st.verts) + fringesSize (st.dropGhost₁ Kt) < vertsSize st.verts + fringesSize st
    have : fringesSize (st.dropGhost₁ Kt) = fringesSize st := rfl
    omega
  · rename_i hv
    cases hge : st.ghostEdge with
    | none => exact absurd (noGhost_of_not st hv hge) h
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        show vertsSize st.verts + fringesSize (st.dropFringe₁ Kt e) < vertsSize st.verts + fringesSize st
        have hlt : fringesSize (st.dropFringe₁ Kt e) < fringesSize st := by
          unfold fringesSize
          refine List.sum_lt_sum _ _ (fun x _ => ?_) ⟨e, he, ?_⟩
          · show ((Function.update st.fringes e (fringeDrop (st.fringes e)) x).map fun f => f.2.size).sum ≤ _
            by_cases hx : x = e
            · subst hx
              rw [Function.update_self]
              exact (fringeDrop_size hg).le
            · rw [Function.update_of_ne hx]
          · show ((Function.update st.fringes e (fringeDrop (st.fringes e)) e).map fun f => f.2.size).sum < _
            rw [Function.update_self]
            exact fringeDrop_size hg
        omega

theorem noGhost_iterate (Kt : OpenKit) : ∀ (n : ℕ) (st : OState D), ghostSize st ≤ n →
    NoGhost ((OState.dropGhost Kt)^[n] st)
  | 0, st, h => by
      refine ⟨fun v hv => ?_, fun e he => ?_⟩
      · have hpos := CTree.size_pos v.tree
        have : v.tree.size ≤ vertsSize st.verts :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : VRec D => v.tree.size) hv)
        unfold ghostSize at h
        omega
      · show (st.fringes e).any fringeHasGhost = false
        cases hfs : st.fringes e with
        | nil => rfl
        | cons f fs =>
            have h₁ : ((st.fringes e).map fun f => f.2.size).sum ≤ fringesSize st :=
              List.le_sum_of_mem (List.mem_map_of_mem
                (f := fun e => ((st.fringes e).map fun f => f.2.size).sum) he)
            rw [hfs] at h₁
            have := CTree.size_pos f.2
            simp only [List.map_cons, List.sum_cons] at h₁
            unfold ghostSize at h
            omega
  | n + 1, st, h => by
      rw [Function.iterate_succ_apply]
      by_cases hg : NoGhost st
      · rw [dropGhost_of_noGhost Kt hg]
        have key : ∀ m : ℕ, (OState.dropGhost Kt)^[m] st = st := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply, dropGhost_of_noGhost Kt hg, ih]
        rw [key]
        exact hg
      · exact noGhost_iterate Kt n _ (by have := dropGhost_size Kt st hg; omega)

/-- **No ghost is left** in the state with every ghost removed. -/
theorem dropGhosts_noGhost (Kt : OpenKit) (st : OState D) : NoGhost (st.dropGhosts Kt) :=
  noGhost_iterate Kt _ st le_rfl

/-- The fields kept by a removal of a ghost: the map, the black faces, the pieces, the corner names, the corners and
the letters. -/
theorem dropGhost_kept (Kt : OpenKit) (st : OState D) : (st.dropGhost Kt).S = st.S ∧
    (st.dropGhost Kt).blacks = st.blacks ∧ (st.dropGhost Kt).pieces = st.pieces ∧
    (st.dropGhost Kt).cname = st.cname ∧ (st.dropGhost Kt).corners = st.corners ∧
    (st.dropGhost Kt).ltr = st.ltr := by
  unfold OState.dropGhost
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases st.ghostEdge with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some e => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fields kept by the removal of every ghost. -/
theorem dropGhosts_kept (Kt : OpenKit) (st : OState D) : (st.dropGhosts Kt).S = st.S ∧
    (st.dropGhosts Kt).blacks = st.blacks ∧ (st.dropGhosts Kt).pieces = st.pieces ∧
    (st.dropGhosts Kt).cname = st.cname ∧ (st.dropGhosts Kt).corners = st.corners ∧
    (st.dropGhosts Kt).ltr = st.ltr := by
  unfold OState.dropGhosts
  induction ghostSize st generalizing st with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨a₁, c₁, d₁, e₁, f₁, g₁⟩ := ih (st.dropGhost Kt)
      obtain ⟨a₂, c₂, d₂, e₂, f₂, g₂⟩ := dropGhost_kept Kt st
      exact ⟨a₁.trans a₂, c₁.trans c₂, d₁.trans d₂, e₁.trans e₂, f₁.trans f₂, g₁.trans g₂⟩

theorem dropGhosts_pieces (Kt : OpenKit) (st : OState D) : (st.dropGhosts Kt).pieces = st.pieces :=
  (dropGhosts_kept Kt st).2.2.1

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **Removing the first ghost keeps the invariant and the value.** -/
theorem uinv_dropGhost (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    UInv Kt letters decs PM (st.dropGhost Kt) ∧ ∀ m₁ m₂, (st.dropGhost Kt).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.dropGhost
  split
  · rename_i h
    obtain ⟨pre, post, v, hv, hg, hgv, hgo⟩ := ghostVerts_split (List.any_eq_true.mp h)
    exact ⟨uinv_dropGhost₁ hu hv hg hgv hgo hp, value_dropGhost₁ hu hv hg hgv hgo hp laws⟩
  · cases hge : st.ghostEdge with
    | none => exact ⟨hu, fun _ _ => rfl⟩
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        exact ⟨uinv_dropFringe₁ hu hp he hg, value_dropFringe₁ hu hp he hg laws⟩

/-- **Removing every ghost keeps the invariant and the value.** -/
theorem uinv_dropGhosts (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    UInv Kt letters decs PM (st.dropGhosts Kt) ∧ ∀ m₁ m₂, (st.dropGhosts Kt).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.dropGhosts
  induction ghostSize st generalizing st with
  | zero => exact ⟨hu, fun _ _ => rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨hu₁, hv₁⟩ := uinv_dropGhost laws hu hp
      obtain ⟨hu₂, hv₂⟩ := ih hu₁ (by rw [(dropGhost_kept Kt st).2.2.1]; exact hp)
      exact ⟨hu₂, fun m₁ m₂ => (hv₂ m₁ m₂).trans (hv₁ m₁ m₂)⟩

end Iterate

/-! ### The unshaded bigon for one term, cleaned -/

section WBOne

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}

/-- **The unshaded bigon for one term, on the unmarked state** (Theorem 14.10): for a white bigon of the lift at a
spot of the outer face and a one-term expansion of the map of its cleared disk, the state after that term, stripped of
the marks and of every ghost, keeps the invariant, and the value is `q⁻¹` times its value. -/
theorem wbOneTerm_clean (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM bank vac GenMap)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt) (τ : NFTerm)
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (h : WBAt (st.liftAt c) d)
    (hτ : NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
      (((st.liftAt c).wbClear Kt d).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
      ((st.liftAt c).wbClearR Kt d) [τ]) :
    UInv Kt letters decs PM (((st.liftAt c).wbUNext Kt vac d h τ).strip.dropGhosts Kt) ∧
      st.value Kt 0 0 =
        (Kt.q : ℂ)⁻¹ * (((st.liftAt c).wbUNext Kt vac d h τ).strip.dropGhosts Kt).value Kt 0 0 := by
  have hL : OpenInv Kt letters decs PM (st.liftAt c) := OState.openInv_liftAt hu hp spot
  obtain ⟨hc, valc, basec, blacksc, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hL
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  have hS : ((st.liftAt c).wbClear Kt d).S = (st.liftAt c).S := OState.S_of_base basec
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt ((st.liftAt c).wbClear Kt d) d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  obtain ⟨hsum, hterms⟩ := hτ
  obtain ⟨hB, hA, hgen, hnat⟩ := hterms τ (List.mem_singleton.mpr rfl)
  obtain ⟨hs, -, hval⟩ := h.wbTermNext_spec laws wl hc basec hwc hxc hyc fr₁ fr₂ hB hA hgen hnat
  have hsplit := OState.value_split_disk hc.inv hwc [τ.state Kt.dim vac] fun y hy => by
    rw [hread, itemLegs_map_inl] at hy
    rw [hsum y hy]
    simp
  have hvalL : ∀ m₁ m₂, (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 1 * ((st.liftAt c).wbUNext Kt vac d h τ).value Kt m₁ m₂ := fun m₁ m₂ => by
    rw [← valc m₁ m₂, hsplit m₁ m₂, pow_one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hval m₁ m₂
  -- the outer face of the state after the term
  have hcp := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  obtain ⟨dsc, hdsc⟩ := hcp
  have hps : ∃ ds', ((st.liftAt c).wbUNext Kt vac d h τ).pieces = [.face ds'] := by
    by_cases hout : ¬ (OState.wbVisitState Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
        ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ).OuterP d
    · show ∃ ds', ((st.liftAt c).wbTermNext Kt vac _ d _ _ _ _ τ _ h).pieces = _
      rw [OState.wbTermNext_eq _ _ _ _ _ _ _ _ _ _ _ _ hout]
      exact wbTermMerge_pieces Kt vac _ _ d _ _ _ _ τ _ h hout (wbVisitState_pieces Kt vac d _ _ _ _ τ hdsc)
    · exfalso
      have hnil : ((st.liftAt c).wbUNext Kt vac d h τ).pieces = [] := by
        show ((st.liftAt c).wbTermNext Kt vac _ d _ _ _ _ τ _ h).pieces = []
        unfold OState.wbTermNext
        rw [dif_neg hout]
        dsimp only [OState.wbTermMerge, OState.wbMergeNext, OState.mgNext, OState.onCut, OState.mgData,
          OState.mgPre, OState.withRecords, OState.rebase]
        rfl
      rcases hs.inv.pieces_shape with ⟨P, hP, -⟩ | ⟨P₁, P₂, hP, -⟩
      · exact absurd (hP.symm.trans hnil) (by simp)
      · exact absurd (hP.symm.trans hnil) (by simp)
  obtain ⟨ds', hds'⟩ := hps
  obtain ⟨hus, hvs⟩ := OState.step_strip hu hp spot hs hds' 1 fun m₁ m₂ _ _ => hvalL m₁ m₂
  obtain ⟨huc, hvc⟩ := uinv_dropGhosts laws hus (show ((st.liftAt c).wbUNext Kt vac d h τ).strip.pieces = _ from hds')
  refine ⟨huc, ?_⟩
  rw [hvs 0 0, pow_one]
  congr 1
  exact (hvc 0 0).symm

end WBOne

end SymPlGH.Decision.Even.Open
