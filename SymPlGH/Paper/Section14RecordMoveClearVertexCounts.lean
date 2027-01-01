module

public import SymPlGH.Paper.Section14RecordMoveClearVertex
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# The counts of the clearing of one vertex of a record (proof of Lemma 14.23)

The clearing of the tree of a vertex (`Record.clearVertex`) keeps the dart code and the exponent. Re-rooting moves the
crossings of the path into the tree attached at the old root and writes no node (`RTree.rerootIn_counts`); the
clearing writes at most two program nodes for each crossing and three for each readout leaf (`RTree.bare_counts`);
each cup writes two expression nodes (`placeCups_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem Record.clearVertex_graph (r : Record) (x : ℕ) : (r.clearVertex x).graph = r.graph := by
  unfold Record.clearVertex
  split <;> rfl

theorem Record.clearVertex_q (r : Record) (x : ℕ) : (r.clearVertex x).q = r.q := by
  unfold Record.clearVertex
  split <;> rfl

/-! ## Forests from lists -/

theorem RForest.ofTrees_counts : ∀ L : List RTree,
    (RForest.ofTrees L).crossingKeys.length = (L.map fun t => t.crossingKeys.length).sum ∧
      (RForest.ofTrees L).readoutKeys.length = (L.map fun t => t.readoutKeys.length).sum ∧
      (RForest.ofTrees L).corners = (L.map RTree.corners).sum ∧
      (RForest.ofTrees L).equalities = (L.map RTree.equalities).sum
  | [] => by simp [RForest.ofTrees, RForest.crossingKeys, RForest.readoutKeys, RForest.corners, RForest.equalities]
  | t :: L => by
    have := RForest.ofTrees_counts L
    simp only [RForest.ofTrees, RForest.crossingKeys, RForest.readoutKeys, RForest.corners, RForest.equalities,
      List.length_append, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem RForest.trees_counts : ∀ cs : RForest,
    cs.crossingKeys.length = (cs.trees.map fun t => t.crossingKeys.length).sum ∧
      cs.readoutKeys.length = (cs.trees.map fun t => t.readoutKeys.length).sum ∧
      cs.corners = (cs.trees.map RTree.corners).sum ∧
      cs.equalities = (cs.trees.map RTree.equalities).sum
  | .nil => by simp [RForest.trees, RForest.crossingKeys, RForest.readoutKeys, RForest.corners, RForest.equalities]
  | .cons t rest => by
    have := RForest.trees_counts rest
    simp only [RForest.trees, RForest.crossingKeys, RForest.readoutKeys, RForest.corners, RForest.equalities,
      List.length_append, List.map_cons, List.sum_cons] at this ⊢
    omega

/-! ## Re-rooting -/

mutual
/-- **Re-rooting keeps the crossings, the readout leaves and the corner leaves**: those of the tree and of the tree
attached at the old root, less the leaf of the new root. -/
theorem RTree.rerootIn_counts (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (t.rerootIn b k H).crossingKeys.length = t.crossingKeys.length + H.crossingKeys.length ∧
      (t.rerootIn b k H).readoutKeys.length = t.readoutKeys.length + H.readoutKeys.length ∧
      (t.rerootIn b k H).corners + 1 = t.corners + H.corners ∧
      (t.rerootIn b k H).equalities = t.equalities + H.equalities
  | .equality cs, H, hk => by
    have := RForest.rerootIn_counts b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simp only [RTree.rerootIn, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RTree.equalities,
      List.map_nil, List.sum_nil] at this ⊢
    omega
  | .crossing key p inv c, H, hk => by
    have := RTree.rerootIn_counts b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simp only [RTree.rerootIn, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RTree.equalities,
      List.length_cons] at this ⊢
    omega
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => by
    simp only [RTree.rerootIn, RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RTree.equalities,
      List.length_nil]
    omega

/-- Re-rooting at an equality tensor, with the legs already passed. -/
theorem RForest.rerootIn_counts (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    (RForest.rerootIn b k cs H pre).crossingKeys.length =
        cs.crossingKeys.length + H.crossingKeys.length + (pre.map fun t => t.crossingKeys.length).sum ∧
      (RForest.rerootIn b k cs H pre).readoutKeys.length =
        cs.readoutKeys.length + H.readoutKeys.length + (pre.map fun t => t.readoutKeys.length).sum ∧
      (RForest.rerootIn b k cs H pre).corners + 1 = cs.corners + H.corners + (pre.map RTree.corners).sum ∧
      (RForest.rerootIn b k cs H pre).equalities =
        cs.equalities + H.equalities + (pre.map RTree.equalities).sum + 1
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · have h₁ := RTree.rerootIn_counts b k t (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt
      have e₁ := RForest.ofTrees_counts (rest.trees ++ H :: pre.reverse)
      have e₂ := RForest.trees_counts rest
      simp only [RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RTree.equalities, RForest.crossingKeys,
        RForest.readoutKeys, RForest.corners, RForest.equalities, List.length_append] at h₁ e₁ e₂ ⊢
      simp only [List.map_append, List.map_cons, List.map_reverse, List.sum_append, List.sum_cons,
        List.sum_reverse] at e₁
      omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      have h₁ := RForest.rerootIn_counts b k rest H (t :: pre) hkr
      simp only [RForest.crossingKeys, RForest.readoutKeys, RForest.corners, RForest.equalities,
        List.length_append, List.map_cons, List.sum_cons] at h₁ ⊢
      omega
end


/-! ## Empty equality tensors -/

mutual
/-- The equality tensors without further legs of a tree. -/
def RTree.emptyEqs : RTree → ℕ
  | .equality .nil => 1
  | .equality (.cons t rest) => RForest.emptyEqs (.cons t rest)
  | .crossing _ _ _ c => c.emptyEqs
  | .readout _ _ _ _ => 0
  | .corner _ => 0

/-- The equality tensors without further legs of a forest. -/
def RForest.emptyEqs : RForest → ℕ
  | .nil => 0
  | .cons t rest => t.emptyEqs + rest.emptyEqs
end

mutual
theorem RTree.Normal.emptyEqs : ∀ {t : RTree}, t.Normal → t.emptyEqs = 0
  | .equality .nil, h => by simp [RTree.Normal, RForest.length] at h
  | .equality (.cons t rest), h => RForest.Normal.emptyEqs h.2.2
  | .crossing _ _ _ c, h => by simp only [RTree.emptyEqs]; exact RTree.Normal.emptyEqs h.2
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.Normal.emptyEqs : ∀ {cs : RForest}, cs.Normal → cs.emptyEqs = 0
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.emptyEqs, RTree.Normal.emptyEqs h.1, RForest.Normal.emptyEqs h.2]
end

theorem RForest.ofTrees_emptyEqs : ∀ L : List RTree, (RForest.ofTrees L).emptyEqs = (L.map RTree.emptyEqs).sum
  | [] => rfl
  | t :: L => by simp [RForest.ofTrees, RForest.emptyEqs, RForest.ofTrees_emptyEqs L]

theorem RForest.trees_emptyEqs : ∀ cs : RForest, cs.emptyEqs = (cs.trees.map RTree.emptyEqs).sum
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.emptyEqs, RForest.trees_emptyEqs rest]

theorem RTree.emptyEqs_equality_ofTrees_cons (L M : List RTree) (H : RTree) :
    (RTree.equality (RForest.ofTrees (L ++ H :: M))).emptyEqs = ((L ++ H :: M).map RTree.emptyEqs).sum := by
  rcases L with _ | ⟨u, L⟩
  · simp only [List.nil_append, RForest.ofTrees, RTree.emptyEqs]
    rw [← RForest.ofTrees.eq_2, RForest.ofTrees_emptyEqs]
  · simp only [List.cons_append, RForest.ofTrees, RTree.emptyEqs]
    rw [← RForest.ofTrees.eq_2, RForest.ofTrees_emptyEqs]

mutual
/-- Re-rooting keeps the empty equality tensors. -/
theorem RTree.rerootIn_emptyEqs (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (t.rerootIn b k H).emptyEqs = t.emptyEqs + H.emptyEqs
  | .equality .nil, H, hk => by simp [RTree.cornerNames, RForest.cornerNames] at hk
  | .equality (.cons t rest), H, hk => by
    have := RForest.rerootIn_emptyEqs b k (.cons t rest) H [] (by simpa [RTree.cornerNames] using hk)
    simp only [RTree.rerootIn, RTree.emptyEqs, List.map_nil, List.sum_nil] at this ⊢
    omega
  | .crossing key p inv c, H, hk => by
    have := RTree.rerootIn_emptyEqs b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simp only [RTree.rerootIn, RTree.emptyEqs] at this ⊢
    omega
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => by simp [RTree.rerootIn, RTree.emptyEqs]

theorem RForest.rerootIn_emptyEqs (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    (RForest.rerootIn b k cs H pre).emptyEqs = cs.emptyEqs + H.emptyEqs + (pre.map RTree.emptyEqs).sum
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · rw [RTree.rerootIn_emptyEqs b k t _ hkt, RTree.emptyEqs_equality_ofTrees_cons, RForest.emptyEqs,
        RForest.trees_emptyEqs rest]
      simp only [List.map_append, List.map_cons, List.map_reverse, List.sum_append, List.sum_cons, List.sum_reverse]
      omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      rw [RForest.rerootIn_emptyEqs b k rest H (t :: pre) hkr]
      simp only [RForest.emptyEqs, List.map_cons, List.sum_cons]
      omega
end

/-! ## The chains of the clearing -/

mutual
/-- **The chains of the clearing have at most one crossing for each corner leaf and each empty equality tensor**: a
readout leaf absorbs its stack. -/
theorem RTree.bare_crossings : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    ((t.bare acc s).1.map fun c => c.crossingKeys.length).sum ≤ t.corners + t.emptyEqs
  | .equality .nil, none, s => by simp [RTree.bare, RTree.crossingKeys, RTree.emptyEqs, RForest.crossingKeys]
  | .equality .nil, some P, s => by
    simp [RTree.bare, RTree.crossingKeys, RTree.emptyEqs, RForest.crossingKeys]
  | .equality (.cons t rest), acc, s => by
    have := RForest.bare_crossings (.cons t rest) acc s
    simpa only [RTree.bare, RTree.corners, RTree.emptyEqs] using this
  | .crossing _ p inv c, acc, s => by
    have := RTree.bare_crossings c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    simpa only [RTree.bare, RTree.corners, RTree.emptyEqs] using this
  | .readout _ _ _ _, none, s => by simp [RTree.bare, RTree.crossingKeys]
  | .readout _ _ _ _, some P, s => by simp [RTree.bare, RTree.crossingKeys]
  | .corner _, none, s => by simp [RTree.bare, RTree.crossingKeys]
  | .corner _, some P, s => by simp [RTree.bare, RTree.crossingKeys, RTree.corners]

theorem RForest.bare_crossings : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ((cs.bare acc s).1.map fun c => c.crossingKeys.length).sum ≤ cs.corners + cs.emptyEqs
  | .nil, acc, s => by simp [RForest.bare]
  | .cons t rest, acc, s => by
    have h₁ := RTree.bare_crossings t acc s
    have h₂ := RForest.bare_crossings rest acc (t.bare acc s).2
    rw [RForest.bare_cons]
    simp only [List.map_append, List.sum_append, RForest.corners, RForest.emptyEqs] at h₁ h₂ ⊢
    omega
end


/-! ## Sums over the trees of the record -/

theorem sum_map_set {α : Type} (f : α → ℕ) : ∀ (l : List α) (i : ℕ) (a : α) (h : i < l.length),
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a
  | [], _, _, h => by simp at h
  | b :: l, 0, a, _ => by simp; omega
  | b :: l, i + 1, a, h => by
    have := sum_map_set f l i a (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem sum_flatMap_modify (g : RTree → ℕ) (more : List (Bool × RTree)) :
    ∀ (ss : List (ℕ × List (Bool × RTree))) (j : ℕ), j < ss.length →
      (((ss.modify j fun s => (s.1, s.2 ++ more)).flatMap fun s => s.2.map Prod.snd).map g).sum =
        ((ss.flatMap fun s => s.2.map Prod.snd).map g).sum + ((more.map Prod.snd).map g).sum
  | [], _, h => by simp at h
  | s :: ss, 0, _ => by
    simp only [List.modify_zero_cons, List.flatMap_cons, List.map_append, List.sum_append]
    omega
  | s :: ss, j + 1, h => by
    have := sum_flatMap_modify g more ss j (by simpa using h)
    simp only [List.modify_succ_cons, List.flatMap_cons, List.map_append, List.sum_append]
    omega

theorem sum_appendStretch (g : RTree → ℕ) (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) :
    (((appendStretch ss i more).flatMap fun s => s.2.map Prod.snd).map g).sum =
      ((ss.flatMap fun s => s.2.map Prod.snd).map g).sum + ((more.map Prod.snd).map g).sum := by
  unfold appendStretch
  split_ifs with h₁ h₂
  · exact sum_flatMap_modify g more ss _ h₁
  · subst h₂; simp
  · simp [List.flatMap_append]

theorem Record.trees_sum (r : Record) (g : RTree → ℕ) :
    (r.trees.map g).sum = ((r.vertexTrees.map Prod.snd).map g).sum +
      ((r.stretches.flatMap fun s => s.2.map Prod.snd).map g).sum := by
  simp [Record.trees, List.map_append, List.sum_append]

/-- The data of the clearing, unfolded. -/
theorem Record.clearData_some {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) : ∃ hi : r.hubIndex x < r.vertexTrees.length,
      ρ = (r.vertexTrees[r.hubIndex x]).1 ∧
      ch = ((rerootAt r.graph r.freshKey x ρ (r.vertexTrees[r.hubIndex x]).2).bare none
        (r.program, r.freshKey + r.freshKey)).1 ∧
      ws = ((rerootAt r.graph r.freshKey x ρ (r.vertexTrees[r.hubIndex x]).2).bare none
        (r.program, r.freshKey + r.freshKey)).2.1 := by
  unfold Record.clearData at h
  split_ifs at h with hi
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl⟩ := h
  exact ⟨hi, rfl, rfl, rfl⟩

/-- **Re-rooting at the corner keeps the counts** of the tree. -/
theorem rerootAt_counts (c : DartCode) (b x ρ : ℕ) (t : RTree) :
    (rerootAt c b x ρ t).crossingKeys.length = t.crossingKeys.length ∧
      (rerootAt c b x ρ t).readoutKeys.length = t.readoutKeys.length ∧
      (rerootAt c b x ρ t).corners = t.corners ∧ (rerootAt c b x ρ t).emptyEqs = t.emptyEqs := by
  unfold rerootAt
  split_ifs with h
  · have h₁ := RTree.rerootIn_counts b (c.cname x) t (.corner (c.cname ρ)) h.2
    have h₂ := RTree.rerootIn_emptyEqs b (c.cname x) t (.corner (c.cname ρ)) h.2
    simp only [RTree.crossingKeys, RTree.readoutKeys, RTree.corners, RTree.emptyEqs, List.length_nil] at h₁ h₂
    exact ⟨by omega, by omega, by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leaves_equality_ofTrees (L : List RTree) :
    (RTree.equality (RForest.ofTrees L)).leaves = (L.map RTree.leaves).sum := by
  have h := RForest.ofTrees_counts L
  rw [RTree.leaves_eq]
  simp only [RTree.corners, RTree.readoutKeys, h.1, h.2.1, h.2.2.1]
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun t _ => (RTree.leaves_eq t).symm

/-- The fields of the cleared record. -/
theorem Record.clearVertex_some {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) :
    (r.clearVertex x).vertexTrees = r.vertexTrees.set (r.hubIndex x)
        (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)) ∧
      (r.clearVertex x).stretches = appendStretch r.stretches (r.graph.R x)
        ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g)) ∧
      (r.clearVertex x).faces = (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1 ∧
      (r.clearVertex x).program = ws ∧
      (r.clearVertex x).exprs = (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1 ∧
      (r.clearVertex x).forms = (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.2 := by
  unfold Record.clearVertex
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The sums over the trees after the clearing**: the hub tree replaced by its chains. -/
theorem Record.clearVertex_sum {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) (hi : r.hubIndex x < r.vertexTrees.length) (g : RTree → ℕ)
    (hg : ∀ L : List RTree, g (RTree.collapse L) = (L.map g).sum) :
    ((r.clearVertex x).trees.map g).sum + g (r.vertexTrees[r.hubIndex x]).2 = (r.trees.map g).sum + (ch.map g).sum := by
  obtain ⟨hv, hs, -⟩ := Record.clearVertex_some h
  rw [Record.trees_sum, Record.trees_sum, hv, hs, sum_appendStretch, List.map_set]
  have h₁ := sum_map_set g (r.vertexTrees.map Prod.snd) (r.hubIndex x)
    (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)).2 (by simpa using hi)
  simp only [List.getElem_map] at h₁
  rw [hg] at h₁
  have h₂ : (((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g)).map
      Prod.snd).map g = (ch.takeWhile fun t => t.cornerNames.isEmpty).map g := by
    simp [Function.comp_def]
  have hsplit := List.takeWhile_append_dropWhile (p := fun t : RTree => t.cornerNames.isEmpty) (l := ch)
  rw [h₂]
  dsimp only at h₁ ⊢
  conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
  omega

/-- A count that adds over the further legs of an equality tensor adds over `RTree.collapse`. -/
theorem collapse_sum (g : RTree → ℕ) (h₀ : g (.equality .nil) = 0)
    (h : ∀ L : List RTree, g (.equality (RForest.ofTrees L)) = (L.map g).sum) :
    ∀ L : List RTree, g (RTree.collapse L) = (L.map g).sum
  | [] => by simpa [RTree.collapse] using h₀
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by rw [RTree.collapse, h]

/-- **The counts of the clearing of a vertex**: the dart code, the exponent, the vertex trees, the corner leaves and
the readout leaves of the trees are kept, and the program nodes with three for each crossing of the trees grow by at
most three for each leaf of the trees (proof of Lemma 14.23, `The program of the strings`). -/
theorem Record.clearVertex_counts (r : Record) (x : ℕ) (hN : r.TreesNormal) :
    (r.clearVertex x).graph = r.graph ∧ (r.clearVertex x).q = r.q ∧
      (r.clearVertex x).vertexTrees.length = r.vertexTrees.length ∧
      (r.clearVertex x).treeCorners = r.treeCorners ∧ (r.clearVertex x).treeReadouts = r.treeReadouts ∧
      (r.clearVertex x).treeLeaves = r.treeLeaves ∧
      (r.clearVertex x).programNodes + 3 * (r.clearVertex x).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * r.treeLeaves := by
  refine ⟨Record.clearVertex_graph r x, Record.clearVertex_q r x, ?_⟩
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, by omega⟩
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hd
    obtain ⟨hvt, -, -, hpr, -⟩ := Record.clearVertex_some hd
    set v := r.vertexTrees[r.hubIndex x] with hv
    set t₁ := rerootAt r.graph r.freshKey x ρ v.2 with ht₁
    have hc := rerootAt_counts r.graph r.freshKey x ρ v.2
    have hb := RTree.bare_counts t₁ none (r.program, r.freshKey + r.freshKey)
    have hx := RTree.bare_crossings t₁ none (r.program, r.freshKey + r.freshKey)
    rw [← hch] at hb hx
    rw [← hws] at hb
    rw [← ht₁] at hc
    have hmem : v.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨v, List.getElem_mem hi, rfl⟩
    have hle : v.2.leaves ≤ r.treeLeaves := by
      unfold Record.treeLeaves
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have hcrs : v.2.crossings ≤ r.treeCrossings := by
      unfold Record.treeCrossings
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have kc := Record.clearVertex_sum hd hi RTree.crossings (collapse_sum RTree.crossings rfl fun L =>
      (RForest.ofTrees_counts L).1)
    have kr := Record.clearVertex_sum hd hi RTree.readouts (collapse_sum RTree.readouts rfl fun L =>
      (RForest.ofTrees_counts L).2.1)
    have kk := Record.clearVertex_sum hd hi RTree.corners (collapse_sum RTree.corners rfl fun L =>
      (RForest.ofTrees_counts L).2.2.1)
    have kl := Record.clearVertex_sum hd hi RTree.leaves (collapse_sum RTree.leaves rfl leaves_equality_ofTrees)
    rw [← hv] at kc kr kk kl
    have hcr : (ch.map fun t => t.readoutKeys.length).sum = v.2.readoutKeys.length := by
      rw [hb.2.2.2.1, hc.2.1]
    have hcc : (ch.map RTree.corners).sum = v.2.corners := by rw [hb.2.2.1, hc.2.2.1]
    have hcl : (ch.map RTree.leaves).sum = v.2.leaves := by
      rw [RTree.leaves_eq v.2, ← hcc, ← hcr, ← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun t _ => RTree.leaves_eq t
    have hcx : (ch.map RTree.crossings).sum ≤ v.2.corners := by
      rcases TreesNormal.mem hN v.2 hmem with hnv | hdead
      · unfold RTree.crossings; rw [hc.2.2.1, hc.2.2.2, hnv.emptyEqs] at hx; simpa using hx
      · have ht₁e : t₁ = .equality .nil := by
          rw [ht₁]
          unfold rerootAt
          rw [hdead]
          simp [RTree.cornerNames, RForest.cornerNames]
        rw [hch, ht₁e]
        simp [RTree.bare, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
    have hlv := RTree.leaves_eq v.2
    refine ⟨by rw [hvt, List.length_set], ?_, ?_, ?_, ?_⟩
    · unfold Record.treeCorners; omega
    · unfold Record.treeReadouts
      unfold RTree.readouts at kr ⊢
      omega
    · unfold Record.treeLeaves; omega
    · have hb1 : ws.length ≤ r.program.length + 2 * v.2.crossings + 3 * v.2.readouts := by
        have := hb.1
        simp only at this
        rw [hc.1, hc.2.1] at this
        exact this
      have hlv' : v.2.leaves = v.2.corners + v.2.readouts := hlv
      unfold Record.treeCrossings Record.programNodes
      rw [hpr]
      unfold Record.treeCrossings at hcrs
      omega

end SymPlGH.Paper.Section14Record
