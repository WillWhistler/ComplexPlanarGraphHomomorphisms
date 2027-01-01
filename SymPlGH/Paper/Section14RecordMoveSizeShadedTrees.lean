module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreStep
public import SymPlGH.Paper.Section14RecordMoveShadedBounds
public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensOld
public import SymPlGH.Paper.Section14RecordRunTokens

/-!
# The numbers of the trees after the shaded bigon (proof of Lemma 14.23)

A corner leaf replaced by a tree, a forest of trees and the two grafts of the shaded bigon keep the bounds of the
numbers of their trees (`RTree.payload_sbSubstCorner`, `xgR_payload`, `ygR_payload`), and the corner leaf replaced
multiplies the nodes by at most the nodes of the tree put in plus one (`RTree.nodes_sbSubstCorner_le`). On a record of
numbers at most `Y` and `T` nodes of trees, the two grafted trees have their numbers at most `3 Y + 2 T + S + 3`, `S`
the nodes of the program of the strings, and at most `(T + 1) (6 T + 3)` nodes; their normal forms, and so all trees
after the shaded bigon, have their numbers at most `6 Y + 6 S + 120 (T + 1) (6 T + 3) + 30` (`sb_trees_payload`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Trees -/

mutual
theorem RTree.payload_sbSubstCorner {P : ℕ} (k : ℕ) {s : RTree} (hs : s.Payload P) :
    ∀ t : RTree, t.Payload P → (RTree.sbSubstCorner k s t).Payload P
  | .equality cs, h => RForest.payload_sbSubstCorner k hs cs h
  | .crossing _ _ _ c, h => ⟨h.1, h.2.1, RTree.payload_sbSubstCorner k hs c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, h => by
      simp only [RTree.sbSubstCorner]
      split
      · exact hs
      · exact h

theorem RForest.payload_sbSubstCorner {P : ℕ} (k : ℕ) {s : RTree} (hs : s.Payload P) :
    ∀ cs : RForest, cs.Payload P → (RForest.sbSubstCorner k s cs).Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_sbSubstCorner k hs t h.1, RForest.payload_sbSubstCorner k hs rest h.2⟩
end

mutual
theorem RTree.nodes_sbSubstCorner_le (k : ℕ) (s : RTree) :
    ∀ t : RTree, (RTree.sbSubstCorner k s t).nodes ≤ t.nodes * (s.nodes + 1)
  | .equality cs => by
      have := RForest.nodes_sbSubstCorner_le k s cs
      simp only [RTree.sbSubstCorner, RTree.nodes]
      nlinarith
  | .crossing _ _ _ c => by
      have := RTree.nodes_sbSubstCorner_le k s c
      simp only [RTree.sbSubstCorner, RTree.nodes]
      nlinarith
  | .readout _ _ _ _ => by simp [RTree.sbSubstCorner, RTree.nodes]
  | .corner c => by
      simp only [RTree.sbSubstCorner]
      split <;> simp [RTree.nodes]

theorem RForest.nodes_sbSubstCorner_le (k : ℕ) (s : RTree) :
    ∀ cs : RForest, (RForest.sbSubstCorner k s cs).nodes ≤ cs.nodes * (s.nodes + 1)
  | .nil => by simp [RForest.sbSubstCorner, RForest.nodes]
  | .cons t rest => by
      have h₁ := RTree.nodes_sbSubstCorner_le k s t
      have h₂ := RForest.nodes_sbSubstCorner_le k s rest
      simp only [RForest.sbSubstCorner, RForest.nodes]
      nlinarith
end

theorem RForest.payload_ofListS {P : ℕ} : ∀ {ts : List RTree}, (∀ t ∈ ts, t.Payload P) →
    (RForest.ofListS ts).Payload P
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), RForest.payload_ofListS fun u hu => h u (by simp [hu])⟩

theorem RForest.nodes_ofListS : ∀ ts : List RTree, (RForest.ofListS ts).nodes = (ts.map RTree.nodes).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.nodes, RForest.nodes_ofListS ts]

theorem xgR_payload {P key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} (hk : key ≤ P) (hp : ∀ q ∈ p, q ≤ P)
    (hfs : ∀ f ∈ fs, f.2.Payload P) : (xgR key p fs).Payload P := by
  have hf : (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).Payload P :=
    RForest.payload_ofListS fun t ht => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht
      exact hfs f (List.mem_filter.1 hf).1
  rcases p with _ | p
  · exact hf
  · exact ⟨hk, hp p rfl, hf⟩

theorem sum_nodes_filter_le (fs : List (Bool × RTree)) (q : Bool × RTree → Bool) :
    (((fs.filter q).map Prod.snd).map RTree.nodes).sum ≤ (fs.map fun f => f.2.nodes).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.filter_cons]
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem xgR_nodes_le (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    (xgR key p fs).nodes ≤ (fs.map fun f => f.2.nodes).sum + 2 := by
  have := sum_nodes_filter_le fs fun f => !f.1
  rcases p with _ | p <;> simp only [xgR, RTree.nodes, RForest.nodes_ofListS] <;> omega

theorem ygR_payload {P : ℕ} : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ k ∈ keys, k ≤ P) → (∀ o ∈ nodes, ∀ q ∈ o, q ≤ P) → (∀ f ∈ fs, f.2.Payload P) → (ygR fs keys nodes).Payload P
  | [], _, _, _, _, _ => trivial
  | f :: fs, keys, nodes, hk, hn, hf => by
      have hk' : ∀ k ∈ keys.tail, k ≤ P := fun k hk₁ => hk k (List.mem_of_mem_tail hk₁)
      have hn' : ∀ o ∈ nodes.tail, ∀ q ∈ o, q ≤ P := fun o ho => hn o (List.mem_of_mem_tail ho)
      have hf' : ∀ g ∈ fs, g.2.Payload P := fun g hg => hf g (by simp [hg])
      simp only [ygR]
      split
      · exact ⟨hf f (by simp), ygR_payload fs keys nodes hk hn hf', trivial⟩
      · split
        · next p hp =>
            refine ⟨?_, ?_, ygR_payload fs keys.tail nodes.tail hk' hn' hf'⟩
            · rcases keys with _ | ⟨k, ks⟩
              · simp
              · exact hk k (by simp)
            · rcases nodes with _ | ⟨o, os⟩
              · simp at hp
              · simp only [List.headD_cons] at hp
                exact hn o (by simp) p (by simp [hp])
        · exact ygR_payload fs keys.tail nodes.tail hk' hn' hf'

theorem ygR_nodes_le : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (ygR fs keys nodes).nodes ≤ 3 * (fs.map fun f => f.2.nodes).sum + 1
  | [], _, _ => by simp [ygR, RTree.nodes, RForest.nodes]
  | f :: fs, keys, nodes => by
      have h₁ := ygR_nodes_le fs keys nodes
      have h₂ := ygR_nodes_le fs keys.tail nodes.tail
      have h₃ : 1 ≤ f.2.nodes := RTree.one_le_nodes f.2
      simp only [ygR]
      split
      · simp only [RTree.nodes, RForest.nodes, List.map_cons, List.sum_cons]; omega
      · split
        · simp only [RTree.nodes, List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega

theorem sbRerootAt_payload {P : ℕ} (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) (hv : v.2.Payload P)
    (hn : c.sbCname v.1 ≤ b + P) : (sbRerootAt c b v r').1.2.Payload (b + P) := by
  unfold sbRerootAt
  split
  · exact hv.mono (by omega)
  · exact rerootIn_payload v.2 _ hv hn

theorem sbRerootAt_nodes_le (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) :
    (sbRerootAt c b v r').1.2.nodes ≤ v.2.nodes + 1 := by
  unfold sbRerootAt
  split
  · simp
  · have := rerootIn_nodes_le b (c.sbCname r') v.2 (.corner (c.sbCname v.1))
    simp only [RTree.nodes] at this
    exact this

/-! ## The shaded bigon -/

variable {K : RecordKit} {r : Record} {Y : ℕ}

theorem sum_nodes_lookup_le (r : Record) (e : ℕ) :
    (((r.stretches.lookup e).getD []).map fun f => f.2.nodes).sum ≤ r.treeNodes := by
  unfold Record.treeNodes
  cases h : r.stretches.lookup e with
  | none => simp
  | some fs =>
      have hm := mem_of_lookup' h
      have := List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun s : ℕ × List (Bool × RTree) => (s.2.map fun t => t.2.nodes).sum) hm)
      simp only [Option.getD_some] at this ⊢
      omega

theorem payload_lookup (hY : r.Old Y) (e : ℕ) : ∀ f ∈ (r.stretches.lookup e).getD [], f.2.Payload Y := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some fs =>
      rw [h, Option.getD_some] at hf
      have hm := mem_of_lookup' h
      exact hY.tree_payload f.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨(e, fs), hm, List.mem_map_of_mem hf⟩))

theorem sbKeyBound_le (hY : r.Old Y) : r.sbKeyBound ≤ Y + 1 := by
  unfold Record.sbKeyBound
  have : ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)).foldr max 0 ≤ Y := by
    refine foldr_max_le fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, hk⟩ := List.mem_flatMap.1 hx
      exact keys_payload t (hY.tree_payload t ht) x hk
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
      obtain ⟨f, hf, hl⟩ := List.mem_flatMap.1 hit
      obtain ⟨l, hl', hit'⟩ := List.mem_flatten.1 hl
      exact ((hY.face f hf).2.2.2.1 l hl').2 it hit' |>.1
  omega

theorem vertex_payload_getD (hY : r.Old Y) (i : ℕ) : (r.vertexTrees.getD i (0, .equality .nil)).2.Payload Y := by
  by_cases h : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hY.tree_payload _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩))
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

theorem vertex_nodes_getD (i : ℕ) : (r.vertexTrees.getD i (0, .equality .nil)).2.nodes ≤ r.treeNodes + 1 := by
  by_cases h : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ h]
    have := tree_nodes_le_vertex (r := r) (List.getElem_mem h)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [RTree.nodes, RForest.nodes]

variable (hI : RunInv K r) (hY : r.Old Y) (d : ℕ)
include hI hY

/-- The bound of the numbers of the grafted trees. -/
abbrev sbP₁ (r : Record) (d : ℕ) (Y : ℕ) : ℕ := 3 * Y + 2 * r.treeNodes + (r.sbParts d).sLL.2.length + 3

omit hI hY in
theorem sb_JI_nodes : (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.nodes).sum ≤ 2 * r.treeNodes := by
  have h₁ := sum_nodes_lookup_le r (r.graph.sbE₂ d)
  have h₂ := sum_nodes_lookup_le r (r.graph.sbE₁ d)
  simp only [List.map_append, List.sum_append]
  show (((r.stretches.lookup (r.graph.sbE₂ d)).getD []).map fun f => f.2.nodes).sum +
    (((r.stretches.lookup (r.graph.sbE₁ d)).getD []).map fun f => f.2.nodes).sum ≤ _
  omega

omit hI hY in
theorem sb_sL_length : (r.sbParts d).sL.1.length ≤ 2 * r.treeNodes := by
  have h₁ := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
  have h₂ : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((r.sbParts d).J ++ (r.sbParts d).I).length := List.length_filter_le _ _
  have h₃ : ((r.sbParts d).J ++ (r.sbParts d).I).length ≤
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun f => f.2.nodes).sum := by
    generalize (r.sbParts d).J ++ (r.sbParts d).I = fs
    induction fs with
    | nil => simp
    | cons f fs ih => have := RTree.one_le_nodes f.2; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h₄ := sb_JI_nodes (r := r) d
  show (leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).1.length ≤ _
  omega

omit hI in
theorem sb_JI_payload : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.Payload Y := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact payload_lookup hY _ f hf
  · exact payload_lookup hY _ f hf

theorem sbTx_payload : (r.sbTx d).Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  obtain ⟨⟨m₁, e₁⟩, -, hP⟩ := Record.sb_sI_spec hI d
  obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
  have hl : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sLL.2.length := by rw [e₃]; simp
  have hx : (r.sbParts d).xg.Payload (sbP₁ r d Y) := by
    rw [show (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
      from rfl]
    refine xgR_payload (by unfold sbP₁; omega) (fun q hq => ?_) fun f hf => (sb_JI_payload hY d f hf).mono (by
      unfold sbP₁; omega)
    have := hP q hq; unfold sbP₁; omega
  have hv := sbRerootAt_payload r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
    (vertex_payload_getD hY _) (by
      have := hY.name_le (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1
      unfold DartCode.sbCname; omega)
  unfold Record.sbTx
  exact RTree.payload_sbSubstCorner _ hx _ (hv.mono (by unfold sbP₁; omega))

theorem sbTy_payload : (r.sbTy d).Payload (sbP₁ r d Y) := by
  have hb := sbKeyBound_le hY
  obtain ⟨⟨m₂, e₂⟩, -, hP⟩ := Record.sb_sL_spec hI d
  obtain ⟨-, -, -, ⟨m₃, e₃⟩⟩ := Record.sb_sLL_spec hI d
  have hl : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sLL.2.length := by rw [e₃]; simp
  have hL := sb_sL_length (r := r) d
  have hy : (r.sbParts d).yg.Payload (sbP₁ r d Y) := by
    rw [show (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 from rfl]
    refine ygR_payload _ _ _ (fun k hk => ?_) (fun o ho q hq => ?_)
      fun f hf => (sb_JI_payload hY d f hf).mono (by unfold sbP₁; omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      have := List.mem_range.1 hi
      unfold sbP₁; omega
    · cases hq
      have := hP q ho; unfold sbP₁; omega
  have hv := sbRerootAt_payload r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
    (vertex_payload_getD hY _) (by
      have := hY.name_le (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1
      unfold DartCode.sbCname; omega)
  unfold Record.sbTy
  exact RTree.payload_sbSubstCorner _ hy _ (hv.mono (by unfold sbP₁; omega))

omit hI hY in
/-- The bound of the nodes of the grafted trees. -/
abbrev sbN (r : Record) : ℕ := (r.treeNodes + 2) * (6 * r.treeNodes + 3)

omit hI hY in
theorem sbTx_nodes : (r.sbTx d).nodes ≤ sbN r := by
  have h₁ := RTree.nodes_sbSubstCorner_le (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
  have h₂ := sbRerootAt_nodes_le r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
  have h₃ := vertex_nodes_getD (r := r) (r.sbParts d).ix
  have h₄ := xgR_nodes_le (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have h₅ := sb_JI_nodes (r := r) d
  have hx : (r.sbParts d).xg.nodes ≤ 2 * r.treeNodes + 2 := by
    show (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).nodes ≤ _
    omega
  have hv : (r.sbParts d).vx.1.2.nodes ≤ r.treeNodes + 2 := by
    show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).1.2.nodes ≤ _
    omega
  unfold Record.sbTx
  calc _ ≤ (r.sbParts d).vx.1.2.nodes * ((r.sbParts d).xg.nodes + 1) := h₁
    _ ≤ (r.treeNodes + 2) * (6 * r.treeNodes + 3) := Nat.mul_le_mul hv (by omega)

omit hI hY in
theorem sbTy_nodes : (r.sbTy d).nodes ≤ sbN r := by
  have h₁ := RTree.nodes_sbSubstCorner_le (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
  have h₂ := sbRerootAt_nodes_le r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
  have h₃ := vertex_nodes_getD (r := r) (r.sbParts d).iy
  have h₄ := ygR_nodes_le ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  have h₅ := sb_JI_nodes (r := r) d
  have hy : (r.sbParts d).yg.nodes ≤ 6 * r.treeNodes + 1 := by
    show (ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1).nodes ≤ _
    omega
  have hv : (r.sbParts d).vy.1.2.nodes ≤ r.treeNodes + 2 := by
    show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).1.2.nodes ≤ _
    omega
  unfold Record.sbTy
  calc _ ≤ (r.sbParts d).vy.1.2.nodes * ((r.sbParts d).yg.nodes + 1) := h₁
    _ ≤ (r.treeNodes + 2) * (6 * r.treeNodes + 3) := Nat.mul_le_mul hv (by omega)

/-- **The numbers of the trees after the shaded bigon** (proof of Lemma 14.23). -/
theorem sb_trees_payload :
    ∀ t ∈ (r.sb d).rtrees, t.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) := by
  have hb := sbKeyBound_le hY
  have hL := sb_sL_length (r := r) d
  have hTN : r.treeNodes ≤ sbN r := by unfold sbN; nlinarith
  -- the normal form at `x`
  have cx := (r.sbTx d).code_length_le
  have nx := sbTx_nodes (r := r) d
  have Ax := allLe_code_of_payload (sbTx_payload hI hY d)
  obtain ⟨Vx, Sx⟩ := norm_bounds (r.sbTx d) (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (sbP₁ r d Y + 5 * (r.sbTx d).nodes + 3) (by omega) Ax
  -- the normal form at `y`
  have cy := (r.sbTy d).code_length_le
  have ny := sbTy_nodes (r := r) d
  have Ay := allLe_code_of_payload (sbTy_payload hI hY d)
  obtain ⟨Vy, -⟩ := norm_bounds (r.sbTy d) (r.sbParts d).nx.2.1.1 (r.sbParts d).nx.2.1.2
    (sbP₁ r d Y + 5 * (r.sbTy d).nodes + 3) (by omega) Ay
  obtain ⟨more, hm, hml, -, hk⟩ := Sx
  have ex : (r.sbParts d).nx = (r.sbTx d).norm ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 +
    (r.sbParts d).sL.1.length) := rfl
  have ey : (r.sbParts d).ny = (r.sbTy d).norm (r.sbParts d).nx.2.1 := rfl
  rw [← ex] at Vx hm hk
  rw [← ey] at Vy
  have hlen : (r.sbParts d).nx.2.1.1.length ≤ (r.sbParts d).sLL.2.length + 9 * (r.sbTx d).code.length := by
    rw [hm, List.length_append]; omega
  have px : (r.sbParts d).nx.1.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) :=
    Vx.1.mono (by unfold normP sbP₁; omega)
  have py : (r.sbParts d).ny.1.Payload (6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r + 30) :=
    Vy.1.mono (by unfold normP sbP₁; omega)
  intro t ht
  rw [Record.sb_rtrees] at ht
  rcases Record.sbTreesWith_mem d ht with rfl | rfl | ht
  · exact px
  · exact py
  · exact (hY.tree_payload t ht).mono (by omega)

end SymPlGH.Paper.Section14Record
