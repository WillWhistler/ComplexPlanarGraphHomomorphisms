module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootCloseInv
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvTrees

/-!
# The unshaded bigon on records: the trees after closing the dead root (Theorem 14.10)

After the merge with the dead root closed (`Record.mergeCloseRoot`) the trees refer to nodes of the program, their
readout leaves fit, their keys are distinct, every vertex tree keeps a leaf or is the empty equality tensor, the
stretches are keyed and shaded, and the darts of the faces are distinct
(`Record.mergeCloseRoot_stageTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The vertex tree of the vertex of `i` is the tree of the list with that root. -/
theorem Record.mgTreeX_mem {r : Record} {i : ℕ} (hi : i ∈ r.vertexTrees.map Prod.fst) :
    ∃ w ∈ r.vertexTrees, w.1 = i ∧ r.mgTreeX i = w.2 := by
  cases hf : r.vertexTrees.find? (fun v => decide (v.1 = i)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    obtain ⟨w, hw, hwi⟩ := List.mem_map.mp hi
    exact hf w hw (by simpa using hwi)
  | some w =>
    refine ⟨w, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    simp [Record.mgTreeX, hf]

/-- **The dead root after the merge**: the vertex tree with root the surviving dart of `P` is the tree of the vertex of
`i` without the chain of `P`. -/
theorem Record.mergeOp_vertex_kz (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) :
    (rankBelow (ubKeep r.graph i) (r.graph.mgKz i), (r.mgTreeX i).dropAt (r.mgRoot i vis).isSome (r.mgKzN i)) ∈
        (r.mergeOp i vis ops).vertexTrees ∧
      ∀ v ∈ (r.mergeOp i vis ops).vertexTrees, v.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) →
        v.2 = (r.mgTreeX i).dropAt (r.mgRoot i vis).isSome (r.mgKzN i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hV, -, -⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  obtain ⟨w, hw, hwi, hwX⟩ := Record.mgTreeX_mem ht.mem_i
  have hmem : (rankBelow (ubKeep r.graph i) (r.graph.mgKz i), (r.mgTreeX i).dropAt (r.mgRoot i vis).isSome
      (r.mgKzN i)) ∈ (r.mergeOp i vis ops).vertexTrees := by
    rw [hV]
    refine List.mem_map.mpr ⟨w, hw, ?_⟩
    simp only [Record.mgVertex, hwi, if_true, hwX]
  refine ⟨hmem, fun v hv hv1 => ?_⟩
  have hnd := Record.mergeOp_roots_nodup hK hdim PL ops M hbl hS hF hsh ht
  have := List.inj_on_of_nodup_map hnd hv hmem hv1
  rw [this]

/-- **The record after the merge with the dead root closed**, in the dead case: the program and expressions extended,
the merged content set, the items of the key of the root removed, the vertex tree of the surviving dart of `P`
the empty equality tensor. -/
theorem Record.mergeCloseRoot_dead_shape (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ)
    (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0) :
    ∃ (more : WordProgram) (es : List ENode) (c : ℕ) (fs : List BVForm),
      r.mergeCloseRoot ops i vis = { r.mergeOp i vis ops with
          program := (r.mergeOp i vis ops).program ++ more
          exprs := (r.mergeOp i vis ops).exprs ++ es
          faces := ((r.mergeOp i vis ops).faces.modify
            (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
              else r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c))).map
              fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)
          forms := fs
          vertexTrees := (r.mergeOp i vis ops).vertexTrees.map fun w =>
            if w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) then (w.1, .equality .nil) else w } := by
  obtain ⟨-, -, fm, more, es, -, -, hshc, -⟩ := Record.mergeCloseRoot_content hK hdim PL ops M hbl hS hF hsh ht hρ hd
  exact ⟨more, es, _, _, hshc⟩

theorem RTree.nodesBelow_equality_nil (b : ℕ) : (RTree.equality .nil).NodesBelow b := by
  simp [RTree.NodesBelow, RForest.NodesBelow]

theorem RTree.readoutsFit_equality_nil (ws : WordProgram) : (RTree.equality .nil).ReadoutsFit ws := by
  simp [RTree.ReadoutsFit, RTree.ReadoutsFit.RForest.ReadoutsFit]

/-- The trees with one vertex tree replaced by the empty equality tensor. -/
theorem trees_replace_mem {s : Record} {v : ℕ} {t : RTree}
    (ht : t ∈ ({ s with vertexTrees := s.vertexTrees.map fun w =>
      if w.1 = v then (w.1, RTree.equality .nil) else w } : Record).trees) :
    t = .equality .nil ∨ t ∈ s.trees := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    by_cases e : w.1 = v
    · left; simp [e]
    · right; simp only [e, if_false]; exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  · exact Or.inr (List.mem_append_right _ h)

theorem keys_replace_sublist (s : Record) (v : ℕ) :
    List.Sublist (({ s with vertexTrees := s.vertexTrees.map fun w =>
      if w.1 = v then (w.1, RTree.equality .nil) else w } : Record).trees.flatMap RTree.keys)
      (s.trees.flatMap RTree.keys) := by
  show List.Sublist (((s.vertexTrees.map fun w => if w.1 = v then (w.1, RTree.equality .nil) else w).map Prod.snd ++
    s.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys) _
  show List.Sublist _ ((s.vertexTrees.map Prod.snd ++ s.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys)
  rw [List.flatMap_append, List.flatMap_append]
  refine List.Sublist.append ?_ (List.Sublist.refl _)
  rw [List.map_map, List.flatMap_map, List.flatMap_map]
  refine flatMap_sublist_pointwise _ fun w _ => ?_
  simp only [Function.comp_apply]
  split
  · simp [RTree.keys, RForest.keys]
  · exact List.Sublist.refl _

/-- The record `s` with its program and expressions extended, the content of the face `j` set, the items of the key `κ`
removed, the forms replaced and the vertex tree of the root `v` the empty equality tensor. -/
def closeShape (s : Record) (more : WordProgram) (es : List ENode) (j c κ : ℕ) (fs : List BVForm) (v : ℕ) : Record :=
  { s with
    program := s.program ++ more
    exprs := s.exprs ++ es
    faces := (s.faces.modify j (fun f => (f.1, f.2.1, c))).map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)
    forms := fs
    vertexTrees := s.vertexTrees.map fun w => if w.1 = v then (w.1, .equality .nil) else w }

theorem closeShape_faces_fst (l : List (List ℕ × List (List RItem) × ℕ)) (j c κ : ℕ) :
    ((l.modify j (fun f => (f.1, f.2.1, c))).map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)).map Prod.fst =
      l.map Prod.fst := by
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro m h₁ h₂
  simp only [List.getElem_map, List.getElem_modify, Function.comp_apply]
  split <;> rfl

theorem closeShape_mem_faces {l : List (List ℕ × List (List RItem) × ℕ)} {j c κ : ℕ}
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ (l.modify j (fun f => (f.1, f.2.1, c))).map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)) :
    ∃ g ∈ l, f.1 = g.1 ∧ f.2.1 = g.2.1.map (List.filter fun it => decide (it.key ≠ κ)) := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
  have hm' : m < l.length := by simpa using hm
  refine ⟨l[m], List.getElem_mem hm', ?_⟩
  simp only [List.getElem_modify]
  split <;> exact ⟨rfl, rfl⟩

/-- **The tree facts of the shaped record.** -/
theorem closeShape_stageTrees {s : Record} (more : WordProgram) (es : List ENode) (j c κ : ℕ) (fs : List BVForm)
    (v : ℕ) (hB : Backward s.program)
    (tB : ∀ t ∈ s.trees, t.NodesBelow s.program.length) (tF : ∀ t ∈ s.trees, t.ReadoutsFit s.program)
    (tK : (s.rtrees.flatMap RTree.keys).Nodup)
    (tV : ∀ w ∈ s.vertexTrees, w.1 ≠ v → 0 < w.2.leaves ∨ w.2 = .equality .nil)
    (tFa : (s.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ s.faces, ∀ x ∈ f.1, x < s.graph.count) ∧
      ∀ f ∈ s.faces, f.2.1.length = f.1.length) :
    (∀ t ∈ (closeShape s more es j c κ fs v).trees, t.NodesBelow (closeShape s more es j c κ fs v).program.length) ∧
      (∀ t ∈ (closeShape s more es j c κ fs v).trees, t.ReadoutsFit (closeShape s more es j c κ fs v).program) ∧
      ((closeShape s more es j c κ fs v).rtrees.flatMap RTree.keys).Nodup ∧
      (∀ w ∈ (closeShape s more es j c κ fs v).vertexTrees, 0 < w.2.leaves ∨ w.2 = .equality .nil) ∧
      (((closeShape s more es j c κ fs v).faces.flatMap Prod.fst).Nodup ∧
        (∀ f ∈ (closeShape s more es j c κ fs v).faces, ∀ x ∈ f.1, x < (closeShape s more es j c κ fs v).graph.count) ∧
        ∀ f ∈ (closeShape s more es j c κ fs v).faces, f.2.1.length = f.1.length) := by
  have hlen : s.program.length ≤ (s.program ++ more).length := by simp
  have htr : ∀ t ∈ (closeShape s more es j c κ fs v).trees, t = .equality .nil ∨ t ∈ s.trees := fun t ht =>
    trees_replace_mem (s := s) (v := v) ht
  refine ⟨fun t ht' => ?_, fun t ht' => ?_, tK.sublist (keys_replace_sublist s v), fun w hw => ?_, ?_, ?_, ?_⟩
  · rcases htr t ht' with rfl | h
    · exact RTree.nodesBelow_equality_nil _
    · exact RTree.nodesBelow_mono hlen t (tB t h)
  · rcases htr t ht' with rfl | h
    · exact RTree.readoutsFit_equality_nil _
    · exact RTree.readoutsFit_append _ _ hB t (tB t h) (tF t h)
  · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    by_cases e : w₀.1 = v
    · simp only [e, if_true]; simp
    · simp only [e, if_false]; exact tV w₀ hw₀ e
  · have e : (closeShape s more es j c κ fs v).faces.flatMap Prod.fst = s.faces.flatMap Prod.fst := by
      simp only [List.flatMap_def]
      show (((s.faces.modify j (fun f => (f.1, f.2.1, c))).map
        fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2)).map Prod.fst).flatten = _
      rw [closeShape_faces_fst]
    rw [e]; exact tFa.1
  · intro f hf x hx
    obtain ⟨g, hg, e1, -⟩ := closeShape_mem_faces hf
    rw [e1] at hx
    exact tFa.2.1 g hg x hx
  · intro f hf
    obtain ⟨g, hg, e1, e2⟩ := closeShape_mem_faces hf
    rw [e1, e2, List.length_map]; exact tFa.2.2 g hg

/-- **The trees, stretches and darts of the faces after the merge with the dead root closed.** -/
theorem Record.mergeCloseRoot_stageTrees (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) :
    (∀ t ∈ (r.mergeCloseRoot ops i vis).trees, t.NodesBelow (r.mergeCloseRoot ops i vis).program.length) ∧
      (∀ t ∈ (r.mergeCloseRoot ops i vis).trees, t.ReadoutsFit (r.mergeCloseRoot ops i vis).program) ∧
      ((r.mergeCloseRoot ops i vis).rtrees.flatMap RTree.keys).Nodup ∧
      (∀ v ∈ (r.mergeCloseRoot ops i vis).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil) ∧
      (((r.mergeCloseRoot ops i vis).stretches.map Prod.fst).Nodup ∧
        ∀ s ∈ (r.mergeCloseRoot ops i vis).stretches, s.1 < (r.mergeCloseRoot ops i vis).graph.count) ∧
      (∀ s ∈ (r.mergeCloseRoot ops i vis).stretches,
        (r.mergeCloseRoot ops i vis).graph.shaded.getD s.1 false = true) ∧
      (((r.mergeCloseRoot ops i vis).faces.flatMap Prod.fst).Nodup ∧
        (∀ f ∈ (r.mergeCloseRoot ops i vis).faces, ∀ x ∈ f.1, x < (r.mergeCloseRoot ops i vis).graph.count) ∧
        ∀ f ∈ (r.mergeCloseRoot ops i vis).faces, f.2.1.length = f.1.length) := by
  obtain ⟨tB, tF, tK, tV, tS, tSh⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht
  have tFa := Record.mergeOp_facesNodup hK hdim PL ops M hbl hS hF hsh ht
  obtain ⟨-, huniq⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hF hsh ht
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨fm, hfrM, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hF hsh
    obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
    have e : r.mergeCloseRoot ops i vis = closeShape (r.mergeOp i vis ops) more es
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i)) c ρ.1 fs (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) := hshc
    rw [e]
    obtain ⟨a1, a2, a3, a4, a5⟩ := closeShape_stageTrees more es _ c ρ.1 fs _ hfrM.backward tB tF tK
      (fun w hw hne => by
        rcases tV w hw with h | h | ⟨-, -, h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hne) tFa
    exact ⟨a1, a2, a3, a4, tS, tSh, a5⟩
  · have hl : r.mergeCloseRoot ops i vis = r.mergeOp i vis ops :=
      Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    refine ⟨tB, tF, tK, fun v hv => ?_, tS, tSh, tFa⟩
    rcases tV v hv with h | h | ⟨hs, h0, hv1⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp hs
      have e := huniq v hv hv1
      rw [hs] at e
      exact hdead ⟨ρ, hρ, by rw [← e]; exact h0⟩

end SymPlGH.Paper.Section14Record
