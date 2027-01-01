module

public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The record after the shaded bigon extends the record before it (proof of Lemma 14.23)

The shaded bigon only appends: its program is the old program with the nodes of the strings of `I` and of the trees
of the left side and the nodes of the two normal forms appended, and its expressions are the old ones with the merged
content and the closings appended (`Record.sb_extends`). On the way, the two new trees satisfy what their normal forms
need (`Record.sb_pre_x`, `Record.sb_pre_y`): their nodes lie on the program they are normalised on, their keys lie
below the fresh key, and their readout leaves fit their strings (`RTree.Fine`).

* `RTree.Fine`: the conditions of `RTree.norm_spec` on a tree.
* `Record.sb_pre_x`, `Record.sb_pre_y`: the two new trees are fine.
* `Record.sb_extends`: the record after the shaded bigon extends the record before it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A tree fit for the normal form on a program**: its nodes lie on the program, its keys below `B`, its readout
leaves fit their strings. -/
def RTree.Fine (ws : WordProgram) (B : ℕ) (t : RTree) : Prop :=
  t.NodesBelow ws.length ∧ (∀ κ ∈ t.keys, κ < B) ∧ t.ReadoutsFit ws

theorem RTree.Fine.mono {ws more : WordProgram} {B B' : ℕ} {t : RTree} (h : t.Fine ws B) (hB : Backward ws)
    (hBB : B ≤ B') : t.Fine (ws ++ more) B' :=
  ⟨RTree.nodesBelow_le (by simp) t h.1, fun κ hκ => by have := h.2.1 κ hκ; omega,
    RTree.readoutsFit_of_append ws more hB t h.1 h.2.2⟩

theorem RTree.Fine.mono' {ws ws' : WordProgram} {B B' : ℕ} {t : RTree} (h : t.Fine ws B) (hB : Backward ws)
    (hw : ∃ more, ws' = ws ++ more) (hBB : B ≤ B') : t.Fine ws' B' := by
  obtain ⟨more, rfl⟩ := hw
  exact h.mono hB hBB

/-! ## Lookups and the key bound -/

theorem mem_of_lookup' {β : Type} : ∀ {l : List (ℕ × β)} {i : ℕ} {b : β}, l.lookup i = some b → (i, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, c) :: l, i, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : i = k := by simpa using hk
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

/-- The hanging trees of a stretch looked up are trees of the record. -/
theorem Record.mem_trees_lookup (r : Record) (e : ℕ) :
    ∀ f ∈ (r.stretches.lookup e).getD [], f.2 ∈ r.trees := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some l =>
    rw [h] at hf
    have hm := mem_of_lookup' h
    simp only [Option.getD_some] at hf
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e, l), hm, List.mem_map.mpr ⟨f, hf, rfl⟩⟩)

theorem le_foldr_max_sh : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_sh l x h) (le_max_right _ _)

/-- **The keys of the trees lie below the key bound.** -/
theorem Record.keys_lt_sbKeyBound (r : Record) : ∀ t ∈ r.trees, ∀ κ ∈ t.keys, κ < r.sbKeyBound := by
  intro t ht κ hκ
  have := le_foldr_max_sh ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)) κ
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩))
  unfold Record.sbKeyBound
  omega

/-! ## Re-rooting -/

theorem mem_ofTrees_rest' {P : RTree → Prop} (rest : RForest) (H : RTree) (pre : List RTree)
    (hr : ∀ u ∈ rest.trees, P u) (hH : P H) (hp : ∀ u ∈ pre, P u) : ∀ u ∈ rest.trees ++ H :: pre.reverse, P u := by
  intro u hu
  simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
  rcases hu with hu | rfl | hu
  · exact hr u hu
  · exact hH
  · exact hp u hu

theorem RForest.fine_ofTrees {ws : WordProgram} {B : ℕ} (ts : List RTree) (h : ∀ u ∈ ts, u.Fine ws B) :
    (RTree.equality (RForest.ofTrees ts)).Fine ws B :=
  ⟨RForest.nodesBelow_ofTrees ts fun u hu => (h u hu).1, fun κ hκ => by
    simp only [RTree.keys, RForest.keys_ofTrees, List.mem_flatMap] at hκ
    obtain ⟨u, hu, hκ⟩ := hκ
    exact (h u hu).2.1 κ hκ, RForest.fit_ofTrees ts fun u hu => (h u hu).2.2⟩

theorem RForest.fine_of_mem_trees {ws : WordProgram} {B : ℕ} {cs : RForest} (h : (RTree.equality cs).Fine ws B)
    {u : RTree} (hu : u ∈ cs.trees) : u.Fine ws B :=
  ⟨(RForest.mem_trees hu).1 _ h.1, fun κ hκ => h.2.1 κ ((RForest.mem_trees hu).2.1 κ hκ),
    (RForest.mem_trees hu).2.2.1 ws h.2.2⟩

mutual
/-- **Re-rooting a fine tree** (keys below `b`) with a fine attached tree (keys below `B ≥ b + b`) gives a fine tree. -/
theorem RTree.fine_rerootIn {ws : WordProgram} {b B : ℕ} (k : ℕ) (hb : b + b ≤ B) : ∀ t H : RTree, t.Fine ws b →
    H.Fine ws B → (t.rerootIn b k H).Fine ws B
  | .equality cs, H, ht, hH => RForest.fine_rerootIn k hb cs H [] ht hH (by simp)
  | .crossing key p inv c, H, ht, hH =>
    RTree.fine_rerootIn k hb c _ ⟨ht.1.2, fun κ hκ => ht.2.1 κ (by simp [RTree.keys, hκ]), ht.2.2⟩
      ⟨⟨ht.1.1, hH.1⟩, by
        intro κ hκ
        simp only [RTree.keys, List.mem_cons] at hκ
        rcases hκ with rfl | hκ
        · have := ht.2.1 key (by simp [RTree.keys]); omega
        · exact hH.2.1 κ hκ, hH.2.2⟩
  | .readout _ _ _ _, H, _, hH => hH
  | .corner _, H, _, hH => hH

theorem RForest.fine_rerootIn {ws : WordProgram} {b B : ℕ} (k : ℕ) (hb : b + b ≤ B) : ∀ (cs : RForest) (H : RTree)
    (pre : List RTree), (RTree.equality cs).Fine ws b → H.Fine ws B → (∀ u ∈ pre, u.Fine ws b) →
      (RForest.rerootIn b k cs H pre).Fine ws B
  | .nil, H, _, _, hH, _ => hH
  | .cons t rest, H, pre, hc, hH, hp => by
    have ht : t.Fine ws b := ⟨hc.1.1, fun κ hκ => hc.2.1 κ (by simp [RTree.keys, RForest.keys, hκ]), hc.2.2.1⟩
    have hr : (RTree.equality rest).Fine ws b := ⟨hc.1.2, fun κ hκ => hc.2.1 κ (by
      simp only [RTree.keys, RForest.keys, List.mem_append] at hκ ⊢; exact .inr hκ), hc.2.2.2⟩
    simp only [RForest.rerootIn]
    split
    · refine RTree.fine_rerootIn k hb t _ ht (RForest.fine_ofTrees _ (mem_ofTrees_rest' rest H pre ?_ hH ?_))
      · intro u hu
        have := RForest.fine_of_mem_trees hr hu
        exact ⟨this.1, fun κ hκ => by have := this.2.1 κ hκ; omega, this.2.2⟩
      · intro u hu
        have := hp u hu
        exact ⟨this.1, fun κ hκ => by have := this.2.1 κ hκ; omega, this.2.2⟩
    · refine RForest.fine_rerootIn k hb rest H (t :: pre) hr hH ?_
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact hp u hu
end

/-- **A vertex tree seen from another corner is fine** on the same program, its keys below `b + b`. -/
theorem rerootAt_fine (c : DartCode) {ws : WordProgram} {b : ℕ} (v : ℕ × RTree) (r' : ℕ) (hv : v.2.Fine ws b) :
    (sbRerootAt c b v r').1.2.Fine ws (b + b) := by
  unfold sbRerootAt
  split
  · exact ⟨hv.1, fun κ hκ => by have := hv.2.1 κ hκ; omega, hv.2.2⟩
  · exact RTree.fine_rerootIn _ le_rfl v.2 _ hv ⟨trivial, by simp [RTree.keys], trivial⟩

/-! ## Contours and strings -/

mutual
theorem RTree.contour_below {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ x ∈ t.contour, x.1 < b
  | .equality cs, h => RForest.contour_below cs h
  | .crossing _ p _ c, h => by
    intro x hx
    simp only [RTree.contour, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h.1
    · exact RTree.contour_below c h.2 x hx
    · exact h.1
  | .readout _ _ p _, h => by
    intro x hx
    simp only [RTree.contour, List.mem_singleton] at hx
    subst hx
    exact h
  | .corner _, _ => by simp [RTree.contour]

theorem RForest.contour_below {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ x ∈ cs.contour, x.1 < b
  | .nil, _ => by simp [RForest.contour]
  | .cons t rest, h => by
    intro x hx
    simp only [RForest.contour, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.contour_below t h.1 x hx
    · exact RForest.contour_below rest h.2 x hx
end

/-- **The nodes of the strings of the trees of the left side**: the program grows and stays backward, and every node
written lies on it. -/
theorem leftNodes_spec : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), Backward ws →
    (∀ f ∈ fs, f.2.NodesBelow ws.length) →
    (∃ more, (leftNodes ws fs).2 = ws ++ more) ∧ Backward (leftNodes ws fs).2 ∧
      ∀ p, some p ∈ (leftNodes ws fs).1 → p < (leftNodes ws fs).2.length
  | ws, [], hB, _ => ⟨⟨[], by simp [leftNodes]⟩, hB, by simp [leftNodes]⟩
  | ws, f :: fs, hB, hf => by
    by_cases h1 : f.1 = true
    · simp only [leftNodes, h1, ite_true]
      exact leftNodes_spec ws fs hB fun g hg => hf g (List.mem_cons_of_mem _ hg)
    · have h1' : f.1 = false := by simpa using h1
      obtain ⟨⟨m₁, e₁⟩, hB₁, hlt₁, -, -⟩ := pushAll_spec hB f.2.contour
        (RTree.contour_below f.2 (hf f List.mem_cons_self))
      have hf' : ∀ g ∈ fs, g.2.NodesBelow (stringNode ws f.2.contour).2.length := fun g hg =>
        RTree.nodesBelow_le (by simp [stringNode, e₁]) g.2 (hf g (List.mem_cons_of_mem _ hg))
      obtain ⟨⟨m₂, e₂⟩, hB₂, hlt₂⟩ := leftNodes_spec (stringNode ws f.2.contour).2 fs hB₁ hf'
      simp only [leftNodes, h1', Bool.false_eq_true, ite_false]
      refine ⟨⟨m₁ ++ m₂, by rw [e₂]; simp [stringNode, e₁]⟩, hB₂, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · have := hlt₁ p hp.symm
        rw [e₂, List.length_append]
        simp only [stringNode] at this ⊢
        omega
      · exact hlt₂ p hp

/-! ## The grafts and the substitution -/

theorem RForest.fine_ofListS {ws : WordProgram} {B : ℕ} : ∀ ts : List RTree, (∀ u ∈ ts, u.Fine ws B) →
    (RTree.equality (RForest.ofListS ts)).Fine ws B
  | [], _ => ⟨trivial, by simp [RTree.keys, RForest.ofListS, RForest.keys], trivial⟩
  | t :: ts, h => by
    obtain ⟨a₁, a₂, a₃⟩ := RForest.fine_ofListS ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨b₁, b₂, b₃⟩ := h t List.mem_cons_self
    refine ⟨⟨b₁, a₁⟩, ?_, ⟨b₃, a₃⟩⟩
    intro κ hκ
    simp only [RTree.keys, RForest.ofListS, RForest.keys, List.mem_append] at hκ a₂
    rcases hκ with hκ | hκ
    · exact b₂ κ hκ
    · exact a₂ κ hκ

/-- **The graft at `P_x` is fine.** -/
theorem xgR_fine {ws : WordProgram} {B : ℕ} (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree))
    (hk : key < B) (hp : ∀ P, p = some P → P < ws.length) (hf : ∀ f ∈ fs, f.2.Fine ws B) :
    (xgR key p fs).Fine ws B := by
  have hl : (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).Fine ws B :=
    RForest.fine_ofListS _ fun u hu => by
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hu
      exact hf f (List.mem_filter.mp hf').1
  cases p with
  | none => exact hl
  | some P =>
    refine ⟨⟨hp P rfl, hl.1⟩, ?_, hl.2.2⟩
    intro κ hκ
    simp only [xgR, RTree.keys, List.mem_cons] at hκ
    rcases hκ with rfl | hκ
    · exact hk
    · exact hl.2.1 κ hκ

/-- **The graft at `Q_y` is fine.** -/
theorem ygR_fine {ws : WordProgram} {B : ℕ} (hB0 : 0 < B) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ)
    (nodes : List (Option ℕ)), (∀ κ ∈ keys, κ < B) → (∀ P, some P ∈ nodes → P < ws.length) →
    (∀ f ∈ fs, f.2.Fine ws B) → (ygR fs keys nodes).Fine ws B
  | [], _, _, _, _, _ => ⟨trivial, by simp [ygR, RTree.keys, RForest.keys], trivial⟩
  | f :: fs, keys, nodes, hk, hn, hf => by
    have hft : ∀ g ∈ fs, g.2.Fine ws B := fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have hkt : ∀ κ ∈ keys.tail, κ < B := fun κ hκ => hk κ (List.mem_of_mem_tail hκ)
    have hnt : ∀ P, some P ∈ nodes.tail → P < ws.length := fun P hP => hn P (List.mem_of_mem_tail hP)
    by_cases h1 : f.1 = true
    · obtain ⟨a₁, a₂, a₃⟩ := ygR_fine hB0 fs keys nodes hk hn hft
      obtain ⟨b₁, b₂, b₃⟩ := hf f List.mem_cons_self
      simp only [ygR, h1, ite_true]
      refine ⟨⟨b₁, a₁, trivial⟩, ?_, ⟨b₃, a₃, trivial⟩⟩
      intro κ hκ
      simp only [RTree.keys, RForest.keys, List.mem_append, List.append_nil] at hκ
      rcases hκ with hκ | hκ
      · exact b₂ κ hκ
      · exact a₂ κ hκ
    · have h1' : f.1 = false := by simpa using h1
      obtain ⟨a₁, a₂, a₃⟩ := ygR_fine hB0 fs keys.tail nodes.tail hkt hnt hft
      simp only [ygR, h1', Bool.false_eq_true, ite_false]
      split
      · rename_i P hP
        have hPm : some P ∈ nodes := by
          cases nodes with
          | nil => simp at hP
          | cons x xs => simp only [List.headD_cons] at hP; rw [← hP]; exact List.mem_cons_self
        refine ⟨⟨hn P hPm, a₁⟩, ?_, a₃⟩
        intro κ hκ
        simp only [RTree.keys, List.mem_cons] at hκ
        rcases hκ with rfl | hκ
        · cases keys with
          | nil => exact hB0
          | cons x xs => exact hk x List.mem_cons_self
        · exact a₂ κ hκ
      · exact ⟨a₁, a₂, a₃⟩

mutual
/-- **A fine tree in place of a corner leaf of a fine tree** gives a fine tree. -/
theorem RTree.fine_substCorner {ws : WordProgram} {B : ℕ} (k : ℕ) (s : RTree) (hs : s.Fine ws B) :
    ∀ t : RTree, t.Fine ws B → (RTree.sbSubstCorner k s t).Fine ws B
  | .equality cs, h => RForest.fine_substCorner k s hs cs h
  | .crossing key p inv c, h => by
    obtain ⟨a₁, a₂, a₃⟩ := RTree.fine_substCorner k s hs c
      ⟨h.1.2, fun κ hκ => h.2.1 κ (by simp [RTree.keys, hκ]), h.2.2⟩
    refine ⟨⟨h.1.1, a₁⟩, ?_, a₃⟩
    intro κ hκ
    simp only [RTree.sbSubstCorner, RTree.keys, List.mem_cons] at hκ
    rcases hκ with rfl | hκ
    · exact h.2.1 _ (by simp [RTree.keys])
    · exact a₂ κ hκ
  | .readout _ _ _ _, h => h
  | .corner c, h => by
    simp only [RTree.sbSubstCorner]
    split
    · exact hs
    · exact h

theorem RForest.fine_substCorner {ws : WordProgram} {B : ℕ} (k : ℕ) (s : RTree) (hs : s.Fine ws B) :
    ∀ cs : RForest, (RTree.equality cs).Fine ws B → (RTree.equality (cs.sbSubstCorner k s)).Fine ws B
  | .nil, h => h
  | .cons t rest, h => by
    obtain ⟨a₁, a₂, a₃⟩ := RTree.fine_substCorner k s hs t
      ⟨h.1.1, fun κ hκ => h.2.1 κ (by simp [RTree.keys, RForest.keys, hκ]), h.2.2.1⟩
    obtain ⟨b₁, b₂, b₃⟩ := RForest.fine_substCorner k s hs rest
      ⟨h.1.2, fun κ hκ => h.2.1 κ (by simp only [RTree.keys, RForest.keys, List.mem_append] at hκ ⊢; exact .inr hκ),
        h.2.2.2⟩
    refine ⟨⟨a₁, b₁⟩, ?_, ⟨a₃, b₃⟩⟩
    intro κ hκ
    simp only [RForest.sbSubstCorner, RTree.keys, RForest.keys, List.mem_append] at hκ b₂ ⊢
    rcases hκ with hκ | hκ
    · exact a₂ κ hκ
    · exact b₂ κ hκ
end

/-! ## The two new trees -/

/-- A kit used only to read the program and keys of a normal form, which do not depend on it. -/
def shadedKit₀ : OpenKit := ⟨0, fun _ => 0, fun _ _ _ _ _ _ => 0, fun _ _ => [], fun _ _ _ _ => 0, 0⟩

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem Record.fine_tree {t : RTree} (ht : t ∈ r.trees) : t.Fine r.program r.sbKeyBound :=
  ⟨hI.treesBelow t ht, r.keys_lt_sbKeyBound t ht, hI.fit t ht⟩

theorem Record.fine_vertex (i : ℕ) : (r.vertexTrees.getD i (0, .equality .nil)).2.Fine r.program r.sbKeyBound := by
  by_cases h : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ h]
    exact Record.fine_tree hI (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨trivial, by simp [RTree.keys, RForest.keys], trivial⟩

theorem Record.fine_stretch (e : ℕ) : ∀ f ∈ (r.stretches.lookup e).getD [], f.2.Fine r.program r.sbKeyBound :=
  fun f hf => Record.fine_tree hI (r.mem_trees_lookup e f hf)

/-- The program after the string of `I`: grown, backward, the node on it. -/
theorem Record.sb_sI_spec :
    (∃ more, (r.sbParts d).sI.2 = r.program ++ more) ∧ Backward (r.sbParts d).sI.2 ∧
      ∀ P, (r.sbParts d).sI.1 = some P → P < (r.sbParts d).sI.2.length := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := pushAll_spec hI.backward (stretchContour (r.sbParts d).I) (by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx)
  exact ⟨h₁, h₂, h₃⟩

theorem Record.sb_JI_fine : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.Fine r.program r.sbKeyBound := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact Record.fine_stretch hI _ f hf
  · exact Record.fine_stretch hI _ f hf

/-- The program after the strings of the left trees. -/
theorem Record.sb_sL_spec :
    (∃ more, (r.sbParts d).sL.2 = (r.sbParts d).sI.2 ++ more) ∧ Backward (r.sbParts d).sL.2 ∧
      ∀ P, some P ∈ (r.sbParts d).sL.1 → P < (r.sbParts d).sL.2.length := by
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  exact leftNodes_spec (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) hB₁
    fun f hf => RTree.nodesBelow_le (by rw [e₁]; simp) f.2 (Record.sb_JI_fine hI d f hf).1

/-- The program after the string of all the left trees. -/
theorem Record.sb_sLL_spec :
    (∃ more, (r.sbParts d).sLL.2 = r.program ++ more) ∧ Backward (r.sbParts d).sLL.2 ∧
      (∃ more, (r.sbParts d).sLL.2 = (r.sbParts d).sI.2 ++ more) ∧
      (∃ more, (r.sbParts d).sLL.2 = (r.sbParts d).sL.2 ++ more) := by
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hB₂, h₂⟩ := Record.sb_sL_spec hI d
  obtain ⟨⟨m₃, e₃⟩, hB₃, -, -, -⟩ := pushAll_spec hB₂
    (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.mp hp
      simp only [id] at ho'
      subst ho'
      exact h₂ p ho)
  have e : (r.sbParts d).sLL.2 = (r.sbParts d).sL.2 ++ m₃ := e₃
  exact ⟨⟨m₁ ++ m₂ ++ m₃, by rw [e, e₂, e₁]; simp⟩, hB₃, ⟨m₂ ++ m₃, by rw [e, e₂, List.append_assoc]⟩, ⟨m₃, e⟩⟩

/-- **The new tree at `x` is fine** for its normal form. -/
theorem Record.sb_pre_x :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).Fine
      (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  obtain ⟨hext, -, hextI, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, hBI, hP⟩ := Record.sb_sI_spec hI d
  have hv : (r.sbParts d).vx.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hx : (r.sbParts d).xg.Fine (r.sbParts d).sI.2 (2 * r.sbKeyBound + 1) := by
    refine xgR_fine (2 * r.sbKeyBound) (r.sbParts d).sI.1 _ (by omega) hP fun f hf => ?_
    rw [e₁]
    exact (Record.sb_JI_fine hI d f hf).mono hI.backward (by omega)
  refine RTree.fine_substCorner _ _ (hx.mono' hBI hextI (by omega)) _ ?_
  exact hv.mono' hI.backward hext (by omega)

/-- The normal form at `x`: what `RTree.norm_spec` gives for the new tree at `x`. -/
theorem Record.sb_norm_x (Kt : OpenKit) (sd : Bool) :
    NormOK ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (r.sbParts d).nx.2.1
      (r.sbParts d).nx.2.2 := by
  have h := Record.sb_pre_x hI d
  exact (RTree.norm_spec Kt sd _ _ (Record.sb_sLL_spec hI d).2.1 h.1 h.2.1 h.2.2).1

/-- **The new tree at `y` is fine** for its normal form. -/
theorem Record.sb_pre_y :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).Fine
      (r.sbParts d).nx.2.1.1 (r.sbParts d).nx.2.1.2 := by
  have hok := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hextLn : ∃ more, (r.sbParts d).nx.2.1.1 = (r.sbParts d).sL.2 ++ more := by
    obtain ⟨a, ea⟩ := hok.grow
    obtain ⟨b', eb⟩ := hextL
    exact ⟨b' ++ a, by rw [ea, eb, List.append_assoc]⟩
  have hextPn : ∃ more, (r.sbParts d).nx.2.1.1 = r.program ++ more := by
    obtain ⟨a, ea⟩ := hok.grow
    obtain ⟨b', eb⟩ := hextP
    exact ⟨b' ++ a, by rw [ea, eb, List.append_assoc]⟩
  have hkey : 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length ≤ (r.sbParts d).nx.2.1.2 := hok.keys
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  exact RTree.fine_substCorner _ _ (hy.mono' hBL hextLn hkey) _ (hv.mono' hI.backward hextPn (by omega))

/-- The normal form at `y`: what `RTree.norm_spec` gives for the new tree at `y`. -/
theorem Record.sb_norm_y (Kt : OpenKit) (sd : Bool) :
    NormOK (r.sbParts d).nx.2.1 (r.sbParts d).ny.2.1 (r.sbParts d).ny.2.2 := by
  have h := Record.sb_pre_y hI d
  exact (RTree.norm_spec Kt sd _ _ (Record.sb_norm_x hI d Kt sd).backward h.1 h.2.1 h.2.2).1

/-- **The record after the shaded bigon extends the record before it**: its program and its expressions are the
old ones with nodes appended. -/
theorem Record.sb_extends : r.Extends (r.sb d) := by
  obtain ⟨hext, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨a, ea⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b', eb⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  obtain ⟨c, ec⟩ := hext
  refine ⟨⟨c ++ a ++ b', ?_⟩, ?_⟩
  rotate_left
  · simp only [Record.sb, Record.shadedBigon, Option.get_some]
    exact ⟨_, List.append_assoc _ _ _⟩
  show (r.sbParts d).ny.2.1.1 = _
  rw [eb, ea, ec]
  simp

/-- The program after the shaded bigon is backward. -/
theorem Record.sb_backward : Backward (r.sb d).program := by
  exact (Record.sb_norm_y hI d shadedKit₀ false).backward

end Parts

end SymPlGH.Paper.Section14Record
