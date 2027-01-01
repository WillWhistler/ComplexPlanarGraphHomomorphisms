module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# The unshaded bigon on records: the trees, stretches and darts after the merge (Theorem 14.10, `The diagram`)

After the merge on records (`Record.mergeOp`) the trees refer to the program and their readout leaves fit, their keys
are distinct, every vertex tree has a leaf or is the empty equality tensor, the stretches are keyed by distinct
surviving darts on shaded faces, and the darts of the faces are distinct surviving darts, each with its entry
(`Record.mergeOp_stageTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-! ## Dropping a chain keeps the properties of the subtrees -/

theorem RTree.dropEq_nodesBelow {b : ℕ} (k : ℕ) : ∀ t : RTree, t.NodesBelow b → (t.dropEq k).NodesBelow b
  | .equality (.cons a rest), h => by
    simp only [RTree.dropEq]
    split
    · match rest, h with
      | .nil, _ => trivial
      | .cons t .nil, h => exact h.2.1
      | .cons t (.cons u rs), h => exact h.2
    · exact h
  | .equality .nil, h => by simp only [RTree.dropEq]; split <;> trivial
  | .crossing _ _ _ _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h
  | .readout _ _ _ _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h
  | .corner _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h

theorem RTree.dropEq_fit (ws : WordProgram) (k : ℕ) : ∀ t : RTree, t.ReadoutsFit ws → (t.dropEq k).ReadoutsFit ws
  | .equality (.cons a rest), h => by
    simp only [RTree.dropEq]
    split
    · match rest, h with
      | .nil, _ => trivial
      | .cons t .nil, h => exact h.2.1
      | .cons t (.cons u rs), h => exact h.2
    · exact h
  | .equality .nil, h => by simp only [RTree.dropEq]; split <;> trivial
  | .crossing _ _ _ _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h
  | .readout _ _ _ _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h
  | .corner _, h => by simp only [RTree.dropEq]; split <;> first | trivial | exact h

theorem RTree.dropEq_keys (k : ℕ) : ∀ t : RTree, List.Sublist (t.dropEq k).keys t.keys
  | .equality (.cons a rest) => by
    simp only [RTree.dropEq]
    split
    · have e : (rest.collapseR).keys = rest.keys := by
        match rest with
        | .nil => rfl
        | .cons t .nil => simp [RForest.collapseR, RForest.keys]
        | .cons t (.cons u rs) => rfl
      rw [e]
      exact List.sublist_append_right _ _
    · exact List.Sublist.refl _
  | .equality .nil => by simp only [RTree.dropEq]; split <;> exact List.Sublist.refl _
  | .crossing _ _ _ _ => by simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _
  | .readout _ _ _ _ => by simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _
  | .corner _ => by simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _

theorem RTree.dropAt_prop (P : RTree → Prop)
    (hc : ∀ κ p i c c', P (.crossing κ p i c) → (P c → P c') → P (.crossing κ p i c'))
    (hs : ∀ κ p i c, P (.crossing κ p i c) → P c)
    (hd : ∀ k t, P t → P (t.dropEq k)) (root : Bool) (k : ℕ) (t : RTree) (h : P t) : P (t.dropAt root k) := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c => exact hc κ p i c _ h (hd k c)
    · exact hd k _ h
  · exact hd k t h

theorem RTree.dropAt_keys_mg (root : Bool) (k : ℕ) (t : RTree) : List.Sublist (t.dropAt root k).keys t.keys := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c => exact (RTree.dropEq_keys k c).cons₂ κ
    · exact RTree.dropEq_keys k _
  · exact RTree.dropEq_keys k t

theorem Record.mgVertex_prop (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (P : RTree → Prop)
    (hd : ∀ root k t, P t → P (t.dropAt root k)) (v : ℕ × RTree) (h : P v.2) : P (r.mgVertex i ρ v).2 := by
  simp only [Record.mgVertex]
  split
  · exact hd ρ.isSome (r.mgKzN i) v.2 h
  · split
    · exact hd false (r.mgKbN i) v.2 h
    · exact h

theorem flatMap_sublist_pointwise {α β : Type} {f g : α → List β} :
    ∀ l : List α, (∀ x ∈ l, List.Sublist (f x) (g x)) → List.Sublist (l.flatMap f) (l.flatMap g)
  | [], _ => List.Sublist.refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (flatMap_sublist_pointwise l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem flatMap_filter_sublist {α β : Type} (p : α → Bool) (g : α → List β) :
    ∀ l : List α, List.Sublist ((l.filter p).flatMap g) (l.flatMap g)
  | [] => List.Sublist.refl _
  | x :: l => by
    simp only [List.filter_cons, List.flatMap_cons]
    split
    · simp only [List.flatMap_cons]; exact (List.Sublist.refl _).append (flatMap_filter_sublist p g l)
    · exact (flatMap_filter_sublist p g l).trans (List.sublist_append_right _ _)

theorem RTree.dropAt_nodesBelow {b : ℕ} (root : Bool) (k : ℕ) (t : RTree) (h : t.NodesBelow b) :
    (t.dropAt root k).NodesBelow b :=
  RTree.dropAt_prop (fun t => t.NodesBelow b) (fun _ _ _ _ _ h f => ⟨h.1, f h.2⟩) (fun _ _ _ _ h => h.2)
    (RTree.dropEq_nodesBelow) root k t h

theorem RTree.dropAt_fit (ws : WordProgram) (root : Bool) (k : ℕ) (t : RTree) (h : t.ReadoutsFit ws) :
    (t.dropAt root k).ReadoutsFit ws :=
  RTree.dropAt_prop (fun t => t.ReadoutsFit ws) (fun _ _ _ _ _ h f => f h) (fun _ _ _ _ h => h)
    (RTree.dropEq_fit ws) root k t h

/-! ## The trees after the merge -/

/-- **The trees after the merge**: those of the vertices without the chains of the deleted corners, then the hanging
trees of the surviving stretches. -/
theorem Record.mergeOp_trees_eq (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
    (fun v => K.gen v.src v.tgt v.f)) {r : Record} {i : ℕ} {vis : Bool} (hg : (r.mgContent i vis ops).graph = r.graph)
    (hvt : (r.mgContent i vis ops).vertexTrees = r.vertexTrees) (hst : (r.mgContent i vis ops).stretches = r.stretches) :
    (r.mergeOp i vis ops).vertexTrees = r.vertexTrees.map (fun v =>
        (rankBelow (ubKeep r.graph i) (r.mgVertex i (r.mgRoot i vis) v).1, (r.mgVertex i (r.mgRoot i vis) v).2)) ∧
      (r.mergeOp i vis ops).stretches = (r.stretches.filter fun s => ubKeep r.graph i s.1).map
        (fun s => (rankBelow (ubKeep r.graph i) s.1, s.2)) ∧
      (r.mergeOp i vis ops).graph = wbCode r.graph i := by
  refine ⟨?_, ?_, ?_⟩
  · show (r.mgContent i vis ops).vertexTrees.map (fun v => (rankBelow (ubKeep (r.mgContent i vis ops).graph i)
      ((r.mgContent i vis ops).mgVertex i (r.mgRoot i vis) v).1, ((r.mgContent i vis ops).mgVertex i (r.mgRoot i vis) v).2)) = _
    rw [hvt, hg]
    simp only [Record.mgVertex_graph hg]
  · show ((r.mgContent i vis ops).stretches.filter fun s => ubKeep (r.mgContent i vis ops).graph i s.1).map
      (fun s => (rankBelow (ubKeep (r.mgContent i vis ops).graph i) s.1, s.2)) = _
    rw [hst, hg]
  · show wbCode (r.mgContent i vis ops).graph i = _; rw [hg]

/-- **The trees, the stretches and the vertex trees after the merge** (`Record.mergeOp`). -/
theorem Record.mergeOp_stageTrees (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) (ht : MergeTreeShape r i vis) :
    (∀ t ∈ (r.mergeOp i vis ops).trees, t.NodesBelow (r.mergeOp i vis ops).program.length) ∧
      (∀ t ∈ (r.mergeOp i vis ops).trees, t.ReadoutsFit (r.mergeOp i vis ops).program) ∧
      ((r.mergeOp i vis ops).rtrees.flatMap RTree.keys).Nodup ∧
      (∀ v ∈ (r.mergeOp i vis ops).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil ∨
        ((r.mgRoot i vis).isSome = true ∧ v.2.leaves = 0 ∧ v.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i))) ∧
      (((r.mergeOp i vis ops).stretches.map Prod.fst).Nodup ∧
        ∀ s ∈ (r.mergeOp i vis ops).stretches, s.1 < (r.mergeOp i vis ops).graph.count) ∧
      (∀ s ∈ (r.mergeOp i vis ops).stretches, (r.mergeOp i vis ops).graph.shaded.getD s.1 false = true) := by
  obtain ⟨fm, more, es, hp, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hV, hSt, hG⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  set keep := ubKeep r.graph i with hkeep
  set ρ := r.mgRoot i vis with hρ
  have hpr : (r.mergeOp i vis ops).program = r.program ++ more := hp
  have htr : (r.mergeOp i vis ops).trees = (r.vertexTrees.map fun v => (r.mgVertex i ρ v).2) ++
      (r.stretches.filter fun s => keep s.1).flatMap (fun s => s.2.map Prod.snd) := by
    show (r.mergeOp i vis ops).vertexTrees.map Prod.snd ++ (r.mergeOp i vis ops).stretches.flatMap
      (fun s => s.2.map Prod.snd) = _
    rw [hV, hSt]
    simp only [List.map_map, Function.comp_def, List.flatMap_map]
  have hmem : ∀ t ∈ (r.mergeOp i vis ops).trees, (∃ v ∈ r.vertexTrees, t = (r.mgVertex i ρ v).2) ∨ t ∈ r.trees := by
    intro t ht'
    rw [htr] at ht'
    rcases List.mem_append.mp ht' with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨v, hv, rfl⟩
    · right
      obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs).1, hts⟩)
  have hvmem : ∀ v ∈ r.vertexTrees, v.2 ∈ r.trees := fun v hv =>
    List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hbelow : ∀ t ∈ (r.mergeOp i vis ops).trees, t.NodesBelow r.program.length := by
    intro t ht'
    rcases hmem t ht' with ⟨v, hv, rfl⟩ | h
    · exact r.mgVertex_prop i ρ _ (fun root k t h => RTree.dropAt_nodesBelow root k t h) v
        (hS.treesBelow _ (hvmem v hv))
    · exact hS.treesBelow t h
  have hfit : ∀ t ∈ (r.mergeOp i vis ops).trees, t.ReadoutsFit r.program := by
    intro t ht'
    rcases hmem t ht' with ⟨v, hv, rfl⟩ | h
    · exact r.mgVertex_prop i ρ _ (fun root k t h => RTree.dropAt_fit _ root k t h) v (hS.fit _ (hvmem v hv))
    · exact hS.fit t h
  refine ⟨fun t ht' => ?_, fun t ht' => ?_, ?_, fun v hv => ?_, ⟨?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · rw [hpr]; exact RTree.nodesBelow_mono (by simp) t (hbelow t ht')
  · rw [hpr]; exact RTree.readoutsFit_append _ _ hS.backward t (hbelow t ht') (hfit t ht')
  · refine hS.keysNodup.sublist ?_
    show List.Sublist ((r.mergeOp i vis ops).trees.flatMap RTree.keys) (r.trees.flatMap RTree.keys)
    rw [htr]
    show List.Sublist _ ((r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.keys)
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine List.Sublist.append (flatMap_sublist_pointwise _ fun v _ => ?_)
      (flatMap_filter_sublist (fun s : ℕ × List (Bool × RTree) => keep s.1)
        (fun s => (s.2.map Prod.snd).flatMap RTree.keys) r.stretches)
    simp only [Record.mgVertex]
    split
    · exact RTree.dropAt_keys_mg ρ.isSome (r.mgKzN i) v.2
    · split
      · exact RTree.dropAt_keys_mg false (r.mgKbN i) v.2
      · exact List.Sublist.refl _
  · rw [hV] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    simp only [Record.mgVertex]
    by_cases h₁ : w.1 = i
    · simp only [h₁, if_true]
      rcases ht.vleaf w hw h₁ with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, by rw [h1]; exact h2, trivial⟩)
    · by_cases h₂ : w.1 = r.graph.F i
      · simp only [h₁, h₂, if_true, if_false, ht.F_ne]; exact Or.imp_right Or.inl (ht.vleafF w hw h₂)
      · simp only [h₁, h₂, if_false]; exact Or.imp_right Or.inl (hS.vertexLeaves w hw)
  · rw [hSt, List.map_map]
    have hnd : ((r.stretches.filter fun s => keep s.1).map Prod.fst).Nodup :=
      hS.stretchesKeyed.1.sublist ((List.filter_sublist (l := r.stretches)).map _)
    have e : ((r.stretches.filter fun s => keep s.1).map (Prod.fst ∘ fun s => (rankBelow keep s.1, s.2))) =
        ((r.stretches.filter fun s => keep s.1).map Prod.fst).map (rankBelow keep) := by
      simp [List.map_map, Function.comp_def]
    rw [e]
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨sy, hsy, rfl⟩ := List.mem_map.mp hy
    exact rankBelow_injective keep (List.mem_filter.mp hsx).2 (List.mem_filter.mp hsy).2 hxy
  · rw [hSt] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    rw [hG]
    exact rankBelow_lt keep (hS.stretchesKeyed.2 s₀ (List.mem_filter.mp hs₀).1) (List.mem_filter.mp hs₀).2
  · rw [hSt] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    rw [hG]
    have hlt := hS.stretchesKeyed.2 s₀ (List.mem_filter.mp hs₀).1
    show (r.graph.restrict keep (firstKept keep r.graph.L r.graph.count) r.graph.R).shaded.getD
      (rankBelow keep s₀.1) false = true
    rw [(DartCode.restrict_getD r.graph keep _ _ hlt (List.mem_filter.mp hs₀).2).2.2.2]
    exact hS.stretchesShaded s₀ (List.mem_filter.mp hs₀).1

end SymPlGH.Paper.Section14Record
