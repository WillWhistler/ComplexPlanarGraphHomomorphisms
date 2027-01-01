module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvForms
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordMoveWBTermStages

/-!
# The unshaded bigon on records: the counts of the merge (Theorem 14.10, `Bounds`)

The merge on records (`Record.mergeOp`) has the code `wbCode`, one exponent less, two corner leaves less (the deleted
corners of `P` and `Q`), the same readout leaves and vertex trees, at most the crossings of the record before it, at most
two program nodes for each item of the face beyond and of the disk and seven more, and at most twenty-two more
expression nodes (`Record.mergeOp_counts`). The shape of the trees of the two vertices (`MergeTreeShape`) is that of
`MergeShape`, with one tree for each root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The trees of the two vertices of the bigon** at the dart `i`, one tree for each root: the tree of the vertex of
`i` is the root crossing of the visit above a tree whose first child is the chain of the deleted `P` (or that chain
alone); the tree of the vertex of `F i` has the bare corner of the deleted `Q` as its first child (or is that corner);
the stretches that the merge drops are empty, and every face but the disk has surviving darts only; the trees of the vertices of `i` and `F i` keep a leaf,
unless they become the empty equality tensor or (at `i`) the root crossing alone, whose far item then follows its near
item in the merged face. -/
structure MergeTreeShape (r : Record) (i : ℕ) (vis : Bool) : Prop where
  treeX : ∀ w ∈ r.vertexTrees, w.1 = i → ∃ (body Ar : RTree) (rest : RForest), w.2 = wrapRoot (r.mgRoot i vis) body ∧
    (body = .equality (.cons Ar rest) ∨ body = Ar) ∧ Ar.chainTo (r.mgKzN i) = true
  treeY : ∀ w ∈ r.vertexTrees, w.1 = r.graph.F i → ∃ (body : RTree) (rest : RForest), w.2 = body ∧
    (body = .equality (.cons (.corner (r.mgKbN i)) rest) ∨ body = .corner (r.mgKbN i))
  roots_nodup : (r.vertexTrees.map Prod.fst).Nodup
  roots_kept : ubKeep r.graph i (r.graph.mgKz i) = true ∧ ubKeep r.graph i (r.graph.mgKb i) = true ∧
    r.graph.mgKz i ≠ r.graph.mgKb i ∧
    r.graph.mgKz i < r.graph.count ∧ r.graph.mgKb i < r.graph.count ∧
    ∀ w ∈ r.vertexTrees, w.1 ≠ i → w.1 ≠ r.graph.F i →
      ubKeep r.graph i w.1 = true ∧ w.1 < r.graph.count ∧ w.1 ≠ r.graph.mgKz i ∧ w.1 ≠ r.graph.mgKb i
  mem_i : i ∈ r.vertexTrees.map Prod.fst
  mem_F : r.graph.F i ∈ r.vertexTrees.map Prod.fst
  F_ne : r.graph.F i ≠ i
  dropped : ∀ s ∈ r.stretches, ubKeep r.graph i s.1 = false → s.2 = []
  kept : ∀ j (hj : j < r.faces.length), j ≠ r.faceIdx i → ∀ x ∈ (r.faces[j]'hj).1, ubKeep r.graph i x = true
  vleaf : ∀ w ∈ r.vertexTrees, w.1 = i → 0 < (w.2.dropAt (r.mgRoot i vis).isSome (r.mgKzN i)).leaves ∨
    w.2.dropAt (r.mgRoot i vis).isSome (r.mgKzN i) = .equality .nil ∨
    ((r.mgRoot i vis).isSome = true ∧ (w.2.dropAt true (r.mgKzN i)).leaves = 0)
  dead : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 →
    ((r.mgTreeX i).dropAt true (r.mgKzN i)).keys = [ρ.1] ∧ (r.mgV i vis).head? = some ⟨ρ.1, some true, ρ.2.1⟩
  vleafF : ∀ w ∈ r.vertexTrees, w.1 = r.graph.F i → 0 < (w.2.dropAt false (r.mgKbN i)).leaves ∨
    w.2.dropAt false (r.mgKbN i) = .equality .nil

/-! ## Dropping a chain -/

theorem RForest.collapseR_keys (cs : RForest) :
    (cs.collapseR).crossingKeys = cs.crossingKeys ∧ (cs.collapseR).readoutKeys = cs.readoutKeys ∧
      (cs.collapseR).corners = cs.corners := by
  match cs with
  | .nil => exact ⟨rfl, rfl, rfl⟩
  | .cons t .nil => simp [RForest.collapseR, RForest.crossingKeys, RForest.readoutKeys, RForest.corners]
  | .cons t (.cons u rest) => exact ⟨rfl, rfl, rfl⟩

theorem RTree.chainTo_keys {k : ℕ} {Ar : RTree} (h : Ar.chainTo k = true) :
    Ar.readoutKeys = [] ∧ Ar.corners = 1 ∧ Ar.crossingKeys.length ≤ 1 := by
  rcases RTree.chainTo_shape h with rfl | ⟨κ, p, i, rfl⟩
  · simp [RTree.readoutKeys, RTree.corners, RTree.crossingKeys]
  · simp [RTree.readoutKeys, RTree.corners, RTree.crossingKeys]

/-- Dropping a chain keeps the readout leaves and adds no crossing. -/
theorem RTree.dropEq_counts (k : ℕ) (t : RTree) :
    (t.dropEq k).readoutKeys.length = t.readoutKeys.length ∧
      (t.dropEq k).crossingKeys.length ≤ t.crossingKeys.length := by
  match t with
  | .equality (.cons a rest) =>
    simp only [RTree.dropEq]
    split
    · next h =>
      obtain ⟨c₁, c₂, -⟩ := RForest.collapseR_keys rest
      obtain ⟨d₁, -, -⟩ := RTree.chainTo_keys h
      simp only [c₁, c₂, RTree.readoutKeys, RTree.crossingKeys, RForest.readoutKeys, RForest.crossingKeys, d₁,
        List.nil_append, List.length_append]
      refine ⟨?_, ?_⟩ <;> simp <;> omega
    · exact ⟨rfl, le_refl _⟩
  | .equality .nil => simp [RTree.dropEq, RTree.chainTo]
  | .crossing κ p i c =>
    simp only [RTree.dropEq]
    split
    · next h =>
      have h1 := (RTree.chainTo_keys h).1
      simp only [RTree.readoutKeys] at h1
      simp [RTree.readoutKeys, RTree.crossingKeys, h1, RForest.readoutKeys, RForest.crossingKeys]
    · exact ⟨rfl, le_refl _⟩
  | .readout _ _ _ _ => simp [RTree.dropEq, RTree.chainTo]
  | .corner c =>
    simp only [RTree.dropEq]
    split
    · simp [RTree.readoutKeys, RTree.crossingKeys, RForest.readoutKeys, RForest.crossingKeys]
    · exact ⟨rfl, le_refl _⟩

theorem RTree.dropAt_counts (root : Bool) (k : ℕ) (t : RTree) :
    (t.dropAt root k).readoutKeys.length = t.readoutKeys.length ∧
      (t.dropAt root k).crossingKeys.length ≤ t.crossingKeys.length := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c =>
      obtain ⟨a, b⟩ := RTree.dropEq_counts k c
      simp only [RTree.readoutKeys, RTree.crossingKeys, List.length_cons]
      exact ⟨a, by omega⟩
    · exact RTree.dropEq_counts k _
  · exact RTree.dropEq_counts k t

theorem wrapRoot_corners (ρ : Option (ℕ × ℕ × Bool)) (t : RTree) : (wrapRoot ρ t).corners = t.corners := by
  cases ρ <;> rfl

/-- **Dropping the chain of a corner at the first child drops one corner leaf.** -/
theorem RTree.dropEq_corners_chain {k : ℕ} {body Ar : RTree} {rest : RForest}
    (hb : body = .equality (.cons Ar rest) ∨ body = Ar) (hA : Ar.chainTo k = true) :
    (body.dropEq k).corners + 1 = body.corners := by
  obtain ⟨-, h1, -⟩ := RTree.chainTo_keys hA
  rcases hb with rfl | rfl
  · simp only [RTree.dropEq, hA, if_true, (RForest.collapseR_keys rest).2.2, RTree.corners, RForest.corners, h1]
    omega
  · rw [RTree.dropEq_chain hA, h1]; rfl

/-! ## The trees after the merge -/

theorem Record.mgVertex_graph {r r' : Record} (hg : r'.graph = r.graph) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))
    (v : ℕ × RTree) : r'.mgVertex i ρ v = r.mgVertex i ρ v := by
  simp only [Record.mgVertex, Record.mgKzN, Record.mgKbN, hg]

theorem sum_ite_eq_count {α : Type} (L : List (ℕ × α)) (a : ℕ) :
    (L.map fun v => if v.1 = a then 1 else 0).sum = (L.map Prod.fst).count a := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : v.1 = a
    · simp [h]; omega
    · simp [h, Ne.symm h]

theorem two_le_sum (L : List ℕ) : ∀ (j k : ℕ) (hj : j < L.length) (hk : k < L.length), j ≠ k →
    L[j] + L[k] ≤ L.sum := by
  induction L with
  | nil => intro j k hj; simp at hj
  | cons a L ih =>
    intro j k hj hk hjk
    have hle : ∀ m (hm : m < L.length), L[m] ≤ L.sum := fun m hm => List.le_sum_of_mem (List.getElem_mem hm)
    rcases j with _ | j <;> rcases k with _ | k
    · exact absurd rfl hjk
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
      have := hle k (by simpa using hk); omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
      have := hle j (by simpa using hj); omega
    · simp only [List.getElem_cons_succ, List.sum_cons]
      have := ih j k (by simpa using hj) (by simpa using hk) (by omega); omega

theorem faceReading_length (f : List ℕ × List (List RItem) × ℕ) :
    (Record.faceReading f).length = f.2.1.flatten.length := by
  simp [Record.faceReading, List.length_flatten, List.map_reverse, List.sum_reverse]

/-- **The counts of the merge** (`Record.mergeOp`). -/
theorem Record.mergeOp_counts (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) (ht : MergeTreeShape r i vis)
    (hq : 0 < r.q) :
    (r.mergeOp i vis ops).graph = wbCode r.graph i ∧ (r.mergeOp i vis ops).q + 1 = r.q ∧
      (r.mergeOp i vis ops).treeCorners + 2 = r.treeCorners ∧
      (r.mergeOp i vis ops).treeReadouts = r.treeReadouts ∧
      (r.mergeOp i vis ops).vertexTrees.length = r.vertexTrees.length ∧
      (r.mergeOp i vis ops).treeCrossings ≤ r.treeCrossings ∧
      (r.mergeOp i vis ops).programNodes + 3 * (r.mergeOp i vis ops).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 7 + 2 * (2 * r.treeCrossings + r.treeReadouts) ∧
      (r.mergeOp i vis ops).exprNodes ≤ r.exprNodes + 22 ∧
      (r.mergeOp i vis ops).exprNodes ≤ r.exprNodes + mergeExprBound r.treeLeaves := by
  obtain ⟨fm, more, es, hp, hx, hm, he, -, -, -, -, -, -, -, -, -, hg, hvt, hst, hqC, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  set C := r.mgContent i vis ops with hC
  set ρ := r.mgRoot i vis with hρ
  -- the trees
  have htrees : (r.mergeOp i vis ops).trees = (r.vertexTrees.map fun v => (r.mgVertex i ρ v).2) ++
      (r.stretches.filter fun s => ubKeep r.graph i s.1).flatMap (fun s => s.2.map Prod.snd) := by
    show ((C.vertexTrees.map fun v => ((rankBelow (ubKeep C.graph i) (C.mgVertex i ρ v).1),
      (C.mgVertex i ρ v).2)).map Prod.snd ++ ((C.stretches.filter fun s => ubKeep C.graph i s.1).map
        fun s => (rankBelow (ubKeep C.graph i) s.1, s.2)).flatMap fun s => s.2.map Prod.snd) = _
    rw [hvt, hst, hg]
    simp only [List.map_map, Function.comp_def, Record.mgVertex_graph hg, List.flatMap_map]
  have hstr : ∀ f : RTree → ℕ, (((r.stretches.filter fun s => ubKeep r.graph i s.1).flatMap
      (fun s => s.2.map Prod.snd)).map f).sum = ((r.stretches.flatMap (fun s => s.2.map Prod.snd)).map f).sum := by
    intro f
    have key : ∀ L : List (ℕ × List (Bool × RTree)), (∀ s ∈ L, ubKeep r.graph i s.1 = false → s.2 = []) →
        (((L.filter fun s => ubKeep r.graph i s.1).flatMap (fun s => s.2.map Prod.snd)).map f).sum =
          ((L.flatMap (fun s => s.2.map Prod.snd)).map f).sum := by
      intro L hL
      induction L with
      | nil => rfl
      | cons s L ih =>
        have ih' := ih fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')
        by_cases h : ubKeep r.graph i s.1 = true
        · simp [List.filter_cons, h, List.flatMap_cons, List.map_append, List.sum_append, ih']
        · have h0 := hL s List.mem_cons_self (by simpa using h)
          simp [List.filter_cons, h, List.flatMap_cons, h0, ih']
    exact key _ ht.dropped
  have hrtrees : r.trees = r.vertexTrees.map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) := rfl
  -- per vertex
  have hv_ro : ∀ v : ℕ × RTree, (r.mgVertex i ρ v).2.readoutKeys.length = v.2.readoutKeys.length ∧
      (r.mgVertex i ρ v).2.crossingKeys.length ≤ v.2.crossingKeys.length := by
    intro v
    simp only [Record.mgVertex]
    split
    · exact RTree.dropAt_counts ρ.isSome (r.mgKzN i) v.2
    · split
      · exact RTree.dropAt_counts false (r.mgKbN i) v.2
      · exact ⟨rfl, le_refl _⟩
  have hv_co : ∀ v ∈ r.vertexTrees, (r.mgVertex i ρ v).2.corners + (if v.1 = i then 1 else 0) +
      (if v.1 = r.graph.F i then 1 else 0) = v.2.corners := by
    intro v hv
    simp only [Record.mgVertex]
    by_cases h₁ : v.1 = i
    · have h₂ : v.1 ≠ r.graph.F i := by rw [h₁]; exact Ne.symm ht.F_ne
      simp only [h₁, if_true, h₂, if_false, Nat.add_zero]
      obtain ⟨body, Ar, rest, hw, hb, hA⟩ := ht.treeX v hv h₁
      rw [hw, dropAt_wrapRoot, wrapRoot_corners, wrapRoot_corners, if_neg (fun h => ht.F_ne h.symm), Nat.add_zero]
      exact RTree.dropEq_corners_chain hb hA
    · simp only [h₁, if_false, Nat.add_zero]
      by_cases h₂ : v.1 = r.graph.F i
      · simp only [h₂, if_true]
        obtain ⟨body, rest, hw, hb⟩ := ht.treeY v hv h₂
        rw [hw]
        exact RTree.dropEq_corners_chain (Ar := .corner (r.mgKbN i)) (rest := rest) hb (by simp [RTree.chainTo])
      · simp [h₂]
  have hsumV : ∀ (f g : RTree → ℕ), (∀ v ∈ r.vertexTrees, f (r.mgVertex i ρ v).2 = g v.2) →
      ((r.vertexTrees.map fun v => (r.mgVertex i ρ v).2).map f).sum = ((r.vertexTrees.map Prod.snd).map g).sum := by
    intro f g h
    simp only [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v hv => h v hv)
  have hleV : ∀ (f g : RTree → ℕ), (∀ v ∈ r.vertexTrees, f (r.mgVertex i ρ v).2 ≤ g v.2) →
      ((r.vertexTrees.map fun v => (r.mgVertex i ρ v).2).map f).sum ≤ ((r.vertexTrees.map Prod.snd).map g).sum := by
    intro f g h
    simp only [List.map_map]
    exact List.sum_le_sum fun v hv => h v hv
  -- the items of the two faces
  have hitems : (r.mgU i).length + (r.mgS i vis).length + (r.mgDiskPre i vis).length + (r.mgV i vis).length ≤ r.items := by
    have hmemB : r.faces[r.faceIdx (r.graph.mgKz i)]'hsh.fB_lt ∈ r.faces := List.getElem_mem _
    have hFB : r.faces[r.faceIdx (r.graph.mgKz i)]'hsh.fB_lt = r.mgFB i := by
      simp only [Record.mgFB]; rw [List.getD_eq_getElem _ _ hsh.fB_lt]
    have hFD : r.faces[r.faceIdx i]'hsh.fD_lt = r.mgFD i := by
      simp only [Record.mgFD]; rw [List.getD_eq_getElem _ _ hsh.fD_lt]
    have hJ : r.mgJ i < (r.mgFB i).2.1.length := by
      have h1 := hS.facesNodup.2.2 _ hmemB
      rw [hFB] at h1
      rw [h1]
      exact List.idxOf_lt_length_of_mem hsh.kz_mem
    have hB := congrArg List.length (Record.reading_mgFB r i vis hJ)
    have hD := congrArg List.length (Record.reading_mgFD_split r i vis)
    simp only [List.length_append, faceReading_length] at hB hD
    have h2 := two_le_sum (r.faces.map fun f => f.2.1.flatten.length) _ _ (by simpa using hsh.fB_lt)
      (by simpa using hsh.fD_lt) hsh.fB_ne
    simp only [List.getElem_map, hFB, hFD] at h2
    unfold Record.items
    omega
  have hik := items_le r hS.keyed
  -- the counts
  have hro : (r.mergeOp i vis ops).treeReadouts = r.treeReadouts := by
    unfold Record.treeReadouts
    rw [htrees, hrtrees, List.map_append, List.map_append, List.sum_append, List.sum_append, hstr,
      hsumV RTree.readouts RTree.readouts fun v _ => (hv_ro v).1]
  have hcr : (r.mergeOp i vis ops).treeCrossings ≤ r.treeCrossings := by
    unfold Record.treeCrossings
    rw [htrees, hrtrees, List.map_append, List.map_append, List.sum_append, List.sum_append, hstr]
    have := hleV RTree.crossings RTree.crossings fun v _ => (hv_ro v).2
    omega
  have hco : (r.mergeOp i vis ops).treeCorners + 2 = r.treeCorners := by
    unfold Record.treeCorners
    rw [htrees, hrtrees, List.map_append, List.map_append, List.sum_append, List.sum_append, hstr]
    have e := congrArg List.sum (List.map_congr_left (l := r.vertexTrees) hv_co)
    simp only [List.map_map, Function.comp_def] at e ⊢
    rw [← e, List.sum_map_add, List.sum_map_add, sum_ite_eq_count, sum_ite_eq_count,
      List.count_eq_one_of_mem ht.roots_nodup ht.mem_i, List.count_eq_one_of_mem ht.roots_nodup ht.mem_F]
    omega
  have hpn : (r.mergeOp i vis ops).programNodes = r.programNodes + more.length := by
    show C.program.length = r.program.length + more.length
    rw [hp, List.length_append]
  have hen : (r.mergeOp i vis ops).exprNodes = r.exprNodes + es.length := by
    show C.exprs.length = r.exprs.length + es.length
    rw [hx, List.length_append]
  refine ⟨by show wbCode C.graph i = _; rw [hg], by show C.q - 1 + 1 = r.q; rw [hqC]; omega, hco, hro,
    by show (C.vertexTrees.map _).length = _; rw [List.length_map, hvt], hcr, ?_, by rw [hen]; omega, by rw [hen]; unfold mergeExprBound; omega⟩
  rw [hpn]
  omega
