module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesGraft

/-!
# The strings and names of the grafts of the shaded bigon on records (Lemma 14.9, proof of Lemma 14.23)

The nodes of the strings of the trees of the left side (`leftNodes`) read the strings of their contours and only grow
the program (`leftNodes_words`). The graft at `Q_y` reads the right names (`YgOK`) when each crossing of a tree of the
left side has its node with the string of the tree, and the chunks of `zs` and of `zLs` at its place as its names, and
each tree of the right side reads its legs renamed to its chunk of `zs` (`ygOK_intro`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Renamings that agree on the legs -/

mutual
theorem CTree.mapLegs_congr {σ τ : ℕ → ℕ} : ∀ t : CTree, (∀ x ∈ t.legs, σ x = τ x) → t.mapLegs σ = t.mapLegs τ
  | .copy cs, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, CForest.mapLegs_congr cs h]
  | .strip W a b c, h => by
    simp only [CTree.legs, List.mem_append] at h
    simp only [CTree.mapLegs, List.map_inj_left.mpr fun x hx => h x (Or.inl hx),
      List.map_inj_left.mpr fun x hx => h x (Or.inr (Or.inr hx)),
      CTree.mapLegs_congr c fun x hx => h x (Or.inr (Or.inl hx))]
  | .decoder d a, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, List.map_inj_left.mpr h]
  | .leaf _, _ => rfl

theorem CForest.mapLegs_congr {σ τ : ℕ → ℕ} : ∀ cs : CForest, (∀ x ∈ cs.legs, σ x = τ x) →
    cs.mapLegs σ = cs.mapLegs τ
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, List.mem_append] at h
    simp only [CForest.mapLegs, CTree.mapLegs_congr t fun x hx => h x (Or.inl hx),
      CForest.mapLegs_congr rest fun x hx => h x (Or.inr hx)]
end

/-! ## Contours on the program -/

mutual
theorem RTree.contour_lt {n : ℕ} : ∀ t : RTree, t.NodesBelow n → ∀ x ∈ t.contour, x.1 < n
  | .equality cs, h, x, hx => RForest.contour_lt cs h x hx
  | .crossing _ p _ c, h, x, hx => by
    simp only [RTree.contour, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h.1
    · exact RTree.contour_lt c h.2 x hx
    · exact h.1
  | .readout _ _ p _, h, x, hx => by
    simp only [RTree.contour, List.mem_singleton] at hx
    subst hx; exact h
  | .corner _, _, x, hx => by simp [RTree.contour] at hx

theorem RForest.contour_lt {n : ℕ} : ∀ cs : RForest, cs.NodesBelow n → ∀ x ∈ cs.contour, x.1 < n
  | .nil, _, x, hx => by simp [RForest.contour] at hx
  | .cons t rest, h, x, hx => by
    simp only [RForest.contour, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.contour_lt t h.1 x hx
    · exact RForest.contour_lt rest h.2 x hx
end

theorem itemsString_append (ws more : WordProgram) (l : List (ℕ × Bool)) (h : ∀ x ∈ l, x.1 < ws.length) :
    itemsString (ws ++ more) l = itemsString ws l := by
  unfold itemsString
  refine List.flatMap_congr fun x hx => ?_
  simp only [crossWord, WordProgram.word_append ws more (h x hx)]

theorem stretchContour_cons (f : Bool × RTree) (fs : List (Bool × RTree)) :
    stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := by
  simp [stretchContour]

theorem itemsString_flatMap (ws : WordProgram) (fs : List (Bool × RTree)) :
    itemsString ws (stretchContour fs) = fs.flatMap fun f => itemsString ws f.2.contour := by
  simp [itemsString, stretchContour, List.flatMap_assoc]

/-! ## The nodes of the strings of the trees of the left side -/

/-- The trees of the left side of a stretch. -/
def leftTrees (fs : List (Bool × RTree)) : List (Bool × RTree) := fs.filter fun f => !f.1

theorem pushAll_some (ws : WordProgram) : ∀ {l : List (ℕ × Bool)}, l ≠ [] → ∃ P, (pushAll ws l).1 = some P
  | [], h => absurd rfl h
  | _ :: _, _ => ⟨_, rfl⟩

/-- **The nodes of the strings of the trees of the left side**: the program grows and stays backward, one node for
each tree of the left side, each below the program, reading the string of the contour of its tree. -/
theorem leftNodes_words {ws : WordProgram} (hB : Backward ws) :
    ∀ fs : List (Bool × RTree), (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws.length) →
      (∀ f ∈ fs, f.1 = false → f.2.contour ≠ []) →
      (∃ more, (leftNodes ws fs).2 = ws ++ more) ∧ Backward (leftNodes ws fs).2 ∧
      (leftNodes ws fs).1.length = (leftTrees fs).length ∧
      ∀ j < (leftTrees fs).length, ∃ P, (leftNodes ws fs).1.getD j none = some P ∧
        P < (leftNodes ws fs).2.length ∧
        (leftNodes ws fs).2.word P = itemsString ws ((leftTrees fs).getD j (false, .equality .nil)).2.contour
  | [], _, _ => ⟨⟨[], by simp [leftNodes]⟩, hB, by simp [leftNodes, leftTrees], fun j hj => by
      simp [leftTrees] at hj⟩
  | f :: fs, hl, hc => by
    by_cases hf : f.1 = true
    · have ih := leftNodes_words hB fs (fun g hg => hl g (List.mem_cons_of_mem _ hg))
        (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      have e' : leftTrees (f :: fs) = leftTrees fs := by simp [leftTrees, hf]
      rw [e, e']
      exact ih
    · have hf' : f.1 = false := by simpa using hf
      have hl₀ : ∀ x ∈ f.2.contour, x.1 < ws.length := hl f List.mem_cons_self
      obtain ⟨⟨m₀, hm₀⟩, hB₀, hP₀, hw₀, -⟩ := pushAll_spec hB f.2.contour hl₀
      obtain ⟨P₀, hP⟩ := pushAll_some ws (hc f List.mem_cons_self hf')
      have hl' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < (pushAll ws f.2.contour).2.length := by
        intro g hg x hx; rw [hm₀, List.length_append]; have := hl g (List.mem_cons_of_mem _ hg) x hx; omega
      obtain ⟨⟨m₁, hm₁⟩, hB₁, hlen, hj⟩ := leftNodes_words hB₀ fs hl' (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      have e : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
          (leftNodes (pushAll ws f.2.contour).2 fs).2) := by simp [leftNodes, hf, stringNode]
      have e' : leftTrees (f :: fs) = f :: leftTrees fs := by simp [leftTrees, hf']
      rw [e, e']
      refine ⟨⟨m₀ ++ m₁, by rw [hm₁, hm₀, List.append_assoc]⟩, hB₁, by simp [hlen], fun j hjl => ?_⟩
      cases j with
      | zero =>
        refine ⟨P₀, by simp [hP], ?_, ?_⟩
        · have := hP₀ P₀ hP; rw [hm₁, List.length_append]; omega
        · have hw : (pushAll ws f.2.contour).2.word P₀ = itemsString ws f.2.contour := by
            have := hw₀; rw [hP] at this; exact this
          rw [hm₁, WordProgram.word_append _ _ (hP₀ P₀ hP), hw]
          rfl
      | succ j =>
        simp only [List.length_cons] at hjl
        obtain ⟨P, h₁, h₂, h₃⟩ := hj j (by omega)
        refine ⟨P, by simpa using h₁, h₂, ?_⟩
        rw [h₃]
        simp only [List.getD_cons_succ]
        refine itemsString_append ws m₀ _ ?_ ▸ ?_
        · intro x hx
          have hm : ((leftTrees fs).getD j (false, .equality .nil)) ∈ fs := by
            have : j < (leftTrees fs).length := by omega
            rw [List.getD_eq_getElem _ _ this]
            exact (List.mem_filter.mp (List.getElem_mem this)).1
          exact hl _ (List.mem_cons_of_mem _ hm) x hx
        · rw [← hm₀]

/-! ## Lists read by index -/

theorem map_range_getD (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

theorem names_of_getD (nm : Naming) (key side : ℕ) (l : List ℕ) (n : ℕ) (hn : n = l.length)
    (h : ∀ i, nm key side i = l.getD i 0) : names nm key side 0 n = l := by
  subst hn
  simp only [names, Nat.zero_add, h]
  exact map_range_getD l

theorem headD_eq_getD₀ {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by cases l <;> rfl

theorem getD_tail₁ {α : Type} (l : List α) (j : ℕ) (d : α) : l.tail.getD j d = l.getD (j + 1) d := by
  cases l <;> simp

/-! ## The names of the graft at `Q_y` -/

/-- **The trees of the right side read their chunks of `zs`.** -/
def RightOK (ws : WordProgram) (nm nm' : Naming) : List (Bool × RTree) → List ℕ → Prop
  | [], _ => True
  | f :: fs, zs => (f.1 = true → f.2.toCTree ws nm' = (f.2.toCTree ws nm).mapLegs
      (renameTo (f.2.toCTree ws nm).legs (zs.take (f.2.toCTree ws nm).legs.length))) ∧
      RightOK ws nm nm' fs (zs.drop (f.2.toCTree ws nm).legs.length)

/-- **The graft at `Q_y` reads the right names** when the crossing of the `j`-th tree of the left side has a node
with the string of the tree and the chunks of `zs`, `zLs` at its place as its names, and the trees of the right side
read their chunks. -/
theorem ygOK_intro (Kt : OpenKit) (ws : WordProgram) (nm nm' : Naming) :
    ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) (zs zLs : List ℕ),
    (∀ j < (leftTrees fs).length, ∃ P, nodes.getD j none = some P ∧
      ws.word P = (((leftTrees fs).getD j (false, .equality .nil)).2.toCTree ws nm).word (Kt.strand false) ∧
      names nm' (keys.getD j 0) nearSide 0 (ws.word P).length = leftChunk ws nm fs zs j ∧
      names nm' (keys.getD j 0) farSide 0 (ws.word P).length = (leftChunkL ws nm fs zLs j).reverse) →
    RightOK ws nm nm' fs zs → YgOK Kt ws nm nm' fs keys nodes zs zLs
  | [], _, _, _, _, _, _ => trivial
  | f :: fs, keys, nodes, zs, zLs, hL, hR => by
    by_cases hf : f.1 = true
    · simp only [YgOK, hf, ite_true]
      refine ⟨hR.1 hf, ygOK_intro Kt ws nm nm' fs keys nodes _ zLs (fun j hj => ?_) hR.2⟩
      have e' : leftTrees (f :: fs) = leftTrees fs := by simp [leftTrees, hf]
      obtain ⟨P, h₁, h₂, h₃, h₄⟩ := hL j (by rw [e']; exact hj)
      rw [e'] at h₂
      simp only [leftChunk, leftChunkL, hf, ite_true] at h₃ h₄
      exact ⟨P, h₁, h₂, h₃, h₄⟩
    · have hf' : f.1 = false := by simpa using hf
      have e' : leftTrees (f :: fs) = f :: leftTrees fs := by simp [leftTrees, hf']
      simp only [YgOK, hf', Bool.false_eq_true, ite_false]
      obtain ⟨P, h₁, h₂, h₃, h₄⟩ := hL 0 (by rw [e']; simp)
      rw [e'] at h₂
      simp only [leftChunk, leftChunkL, hf', Bool.false_eq_true, ite_false, ite_true] at h₃ h₄
      rw [headD_eq_getD₀, headD_eq_getD₀]
      refine ⟨P, h₁, h₂, h₃, h₄, ?_⟩
      · refine ygOK_intro Kt ws nm nm' fs keys.tail nodes.tail _ _ (fun j hj => ?_) ?_
        · obtain ⟨Q, g₁, g₂, g₃, g₄⟩ := hL (j + 1) (by rw [e']; simp; omega)
          rw [e'] at g₂
          simp only [leftChunk, leftChunkL, hf', Bool.false_eq_true, ite_false, Nat.add_one_ne_zero,
            Nat.add_sub_cancel] at g₃ g₄
          rw [getD_tail₁, getD_tail₁]
          exact ⟨Q, g₁, g₂, g₃, g₄⟩
        · have := hR.2
          exact this

end SymPlGH.Paper.Section14Record
