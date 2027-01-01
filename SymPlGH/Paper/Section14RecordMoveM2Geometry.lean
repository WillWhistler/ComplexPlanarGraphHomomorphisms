module

public import SymPlGH.Paper.Section14RecordMoveM2State
public import SymPlGH.Paper.Section14RecordMoveM2Counts

/-!
# The vertex trees at the contraction (Lemma 14.8)

For a record that describes an unmarked open state, the tree that the record finds at a dart (`Record.treeAt`) is the
tree of the vertex record of the state holding that dart, with its root dart (`treeAt_spec`). Hence:

* the tree of the contracted vertex `z` has no corner leaf, so it has a piece, and the interval of the contraction
  has a piece (`m2_pieces_ne`);
* the names of the corners of `ra` and `rc` are corner leaves of the trees of the two neighbours, unless they are
  their roots (`m2_corner_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

omit [Fintype Dt] [DecidableEq Dt] in
/-- Two darts on one cycle of a map of the code that reads a permutation lie on one cycle of it. -/
theorem sameCycle_of_read' {c : DartCode} (e : Dt ≃ Fin c.count) {f : ℕ → ℕ} {p : Equiv.Perm Dt}
    (hf : ∀ z, f (e z).val = (e (p z)).val) {a b : Dt} (h : c.SameCycle f (e a).val (e b).val) :
    p.SameCycle a b := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.1 h
  rw [beq_iff_eq, iterate_read' e hf] at hk
  exact ⟨k, by rw [zpow_natCast]; exact e.injective (Fin.ext hk)⟩

theorem exists_forall₂_left_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
  | [], [], .nil, _, h => by simp at h
  | a :: _, _ :: _, .cons h₁ h₂, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h₁⟩
    · obtain ⟨a', ha', h'⟩ := exists_forall₂_left_of_mem h₂ b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

section State

variable {st : OState Dt} (hu : UInv Kt letters decs PM st)
include hu

theorem uinv_vert_of_dart (y : Dt) : ∃ v ∈ st.verts, y ∈ v.root :: v.ds := by
  have := hu.records.vertCover y
  simp only [List.mem_flatMap, List.mem_map] at this
  obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ := this
  exact ⟨v, hv, hy⟩

theorem uinv_vert_unique {y : Dt} {v w : VRec Dt} (hv : v ∈ st.verts) (hw : w ∈ st.verts)
    (hyv : y ∈ v.root :: v.ds) (hyw : y ∈ w.root :: w.ds) : v = w := by
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := hu.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have same : v.root :: v.ds = w.root :: w.ds :=
    eq_of_mem_of_flatten_nodup flat (List.mem_map.mpr ⟨v, hv, rfl⟩) (List.mem_map.mpr ⟨w, hw, rfl⟩) hyv hyw
  have lists : (st.verts.map fun v => v.root :: v.ds).Nodup := by
    refine nodup_of_flatten_nodup flat fun L hL => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hL
    exact List.cons_ne_nil _ _
  exact (List.inj_on_of_nodup_map lists hv hw same)

theorem uinv_mem_vert_of_sameCycle {v : VRec Dt} (hv : v ∈ st.verts) {y : Dt}
    (h : st.S.left.SameCycle v.root y) : y ∈ v.root :: v.ds := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  exact cyc.mem_of_sameCycle List.mem_cons_self (Equiv.Perm.sameCycle_inv.mpr h)

end State

/-- **The tree that the record finds at a dart is the tree of its vertex record.** -/
theorem record_treeAt_spec {r : Record} {nm : Naming} {st : OState Dt} (hu : UInv Kt letters decs PM st)
    (e : Dt ≃ Fin r.graph.count) (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    {vs : List (VRec Dt)} (hvs : vs.Perm st.verts)
    (hF : List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) => (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees) (y : Dt) :
    ∃ v ∈ st.verts, y ∈ v.root :: v.ds ∧ r.treeAt (e y) ∈ r.vertexTrees ∧ (e v.root).val = (r.treeAt (e y)).1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.treeAt (e y)).2.toCTree r.program nm) := by
  obtain ⟨v, hv, hyv⟩ := uinv_vert_of_dart hu y
  have hf : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
  -- the entry of `v` is found
  obtain ⟨w, hw, hRw⟩ : ∃ w ∈ r.vertexTrees, (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hvs.mem_iff.mpr hv)
    have hlen := hF.length_eq
    exact ⟨_, List.getElem_mem (hlen ▸ hi), (List.forall₂_iff_get.mp hF).2 i hi (hlen ▸ hi)⟩
  have hsv : st.S.left.SameCycle v.root y := by
    have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
      hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hyv)
  have hfind : (r.vertexTrees.find? fun u => r.atVertex u.1 (e y)).isSome := by
    rw [List.find?_isSome]
    refine ⟨w, hw, ?_⟩
    rw [← hRw.1]
    exact sameCycle_code_of_left e hL hsv
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hfind
  have hw'm := List.mem_of_find?_eq_some hw'
  have hw'a := List.find?_some hw'
  obtain ⟨v', hv'm, hR'⟩ := exists_forall₂_left_of_mem hF w' hw'm
  have hv' : v' ∈ st.verts := hvs.mem_iff.mp hv'm
  have hsame : st.S.left.SameCycle v'.root y := by
    have := hw'a
    simp only [Record.atVertex] at this
    rw [← hR'.1] at this
    exact sameCycle_of_read' e hf this
  have hyv' := uinv_mem_vert_of_sameCycle hu hv' hsame
  have := uinv_vert_unique hu hv hv' hyv hyv'
  subst this
  refine ⟨v, hv, hyv, ?_, ?_, ?_⟩
  · simp only [Record.treeAt, hw', Option.getD_some]; exact hw'm
  · simp only [Record.treeAt, hw', Option.getD_some]; exact hR'.1
  · simp only [Record.treeAt, hw', Option.getD_some]; exact hR'.2

mutual
/-- **A tree in normal form without corner leaves has a piece.** -/
theorem RTree.pieces_ne_of_normal : ∀ t : RTree, t.Normal → t.cornerNames = [] → t.pieces ≠ []
  | .equality cs, ⟨hlen, _, hn⟩, hc => by
    simp only [RTree.pieces]
    exact RForest.pieces_ne_of_normal cs hn (by simpa [RTree.cornerNames] using hc)
      (by intro h; subst h; simp [RForest.length] at hlen)
  | .crossing _ _ _ _, _, _ => by simp [RTree.pieces]
  | .readout _ _ _ _, _, _ => by simp [RTree.pieces]
  | .corner _, _, hc => by simp [RTree.cornerNames] at hc

/-- A forest in normal form, with a tree and without corner leaves, has a piece. -/
theorem RForest.pieces_ne_of_normal : ∀ cs : RForest, cs.Normal → cs.cornerNames = [] → cs ≠ .nil →
    cs.pieces ≠ []
  | .nil, _, _, h => (h rfl).elim
  | .cons t _, hn, hc, _ => by
    simp only [RForest.pieces, ne_eq, List.append_eq_nil_iff, not_and]
    intro ht
    exact absurd ht (RTree.pieces_ne_of_normal t hn.1 (by
      simp only [RForest.cornerNames, List.append_eq_nil_iff] at hc; exact hc.1))
end

section Facts

variable {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ} (hD : Denotes Kt K r nm st)
  (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)

include hu in
/-- The tree that the record finds at a dart, for the enumeration of a run. -/
theorem M2Run.treeAt_spec (y : Dt) :
    ∃ v ∈ st.verts, y ∈ v.root :: v.ds ∧ r.treeAt (R.e y) ∈ r.vertexTrees ∧
      (R.e v.root).val = (r.treeAt (R.e y)).1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.treeAt (R.e y)).2.toCTree r.program nm) := by
  obtain ⟨vs, hvs, hF⟩ := R.hV
  exact record_treeAt_spec hu R.e R.hL hvs hF y

include hu in
/-- The darts of the vertex record of the contracted vertex: its root `x₀` and the dart after it. -/
theorem M2Run.z_record {v : VRec Dt} (hv : v ∈ st.verts) (hx : R.x₀ ∈ v.root :: v.ds) :
    v.root = R.x₀ ∧ ∀ y ∈ v.ds, y = st.S.left R.x₀ := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have two := R.move.1
  have hmem : ∀ y ∈ v.root :: v.ds, y = R.x₀ ∨ y = st.S.left R.x₀ := fun y hy =>
    two.sameCycle_iff.mp (Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem hx hy))
  have hrb : st.C.faceColour (st.S.left v.root) = true :=
    hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hroot : v.root = R.x₀ := by
    rcases hmem v.root List.mem_cons_self with h | h
    · exact h
    · exfalso
      have hb := R.black
      unfold OState.black at hb
      rw [h, two.second_to_first] at hrb
      rw [st.C.colour_at_next_vertex, hrb] at hb
      exact Bool.false_ne_true hb
  refine ⟨hroot, fun y hy => ?_⟩
  rcases hmem y (List.mem_cons_of_mem _ hy) with h | h
  · exfalso
    have hnd := cyc.nodup
    rw [List.nodup_cons] at hnd
    exact hnd.1 (by rw [hroot, ← h]; exact hy)
  · exact h

include hu R in
/-- **The interval of the contraction has a piece unless the tree of `z` is a leg that ends nowhere** (the tree of
`z` has no corner leaf). -/
theorem M2Run.pieces_ne (hn : r.TreesNormal) :
    intervalPieces (r.m2Interval (r.m2z d)) ≠ [] ∨ (r.treeAt (r.m2z d)).2 = .equality .nil := by
  obtain ⟨v, hv, hxv, hmem, -, hM⟩ := R.treeAt_spec hu R.x₀
  obtain ⟨hroot, hds⟩ := R.z_record hu hv hxv
  rw [← R.hx]
  have hleaves : v.tree.leaves = [] := by
    rw [CTree.leaves_eq_items, hu.items v hv]
    refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨y, hy, ha⟩ : ∃ y ∈ v.ds, a ∈ st.cornerItems y := by simpa using ha
    have hy' := hds y hy
    have hwhite : st.black y = false := by
      unfold OState.black
      rw [hy', st.C.colour_at_next_vertex (st.S.left R.x₀)]
      have hb := R.black
      unfold OState.black at hb
      simp [hb]
    unfold OState.cornerItems at ha
    rw [hwhite] at ha
    obtain ⟨n, rfl⟩ := hu.seg_legs y hwhite a (by simpa using ha)
    rfl
  have hc : (r.treeAt (R.e R.x₀)).2.cornerNames = [] := by
    rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, ← hM.1.1, ← CTree.leaves_eq_items, hleaves]
  rcases hn.1 _ hmem with hN | hD
  swap
  · exact Or.inr hD
  left
  have hpz := RTree.pieces_ne_of_normal _ hN hc
  have hne : (r.treeAt (R.e R.x₀)).2.isEmptyEquality = false := by
    revert hN
    cases (r.treeAt (R.e R.x₀)).2 with
    | equality cs => cases cs with
      | nil => intro hN; simp [RTree.Normal, RForest.length] at hN
      | cons _ _ => intro _; rfl
    | _ => intro _; rfl
  simp only [Record.m2Interval, hne, Bool.false_eq_true, ↓reduceIte, intervalPieces, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, ne_eq, List.append_eq_nil_iff, not_and]
  intro h _
  exact hpz h.2

include hu in
/-- **The name of a black corner is a corner leaf of the tree of its vertex**, unless it is its root. -/
theorem M2Run.corner_in {y : Dt} (hy : st.black y = true) (hne : (r.treeAt (R.e y)).1 ≠ (R.e y).val) :
    r.graph.cornerNames.getD (R.e y) 0 ∈ (r.treeAt (R.e y)).2.cornerNames := by
  obtain ⟨v, hv, hyv, -, hroot, hM⟩ := R.treeAt_spec hu y
  have hyd : y ∈ v.ds := by
    rcases List.mem_cons.mp hyv with h | h
    · exact absurd (by rw [← hroot, h]) hne
    · exact h
  rw [← R.hN y hy, ← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, ← hM.1.1, ← CTree.leaves_eq_items]
  refine OState.inr_mem_items ?_
  rw [hu.items v hv]
  refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hyd, ?_⟩
  simp [OState.cornerItems, hy]

include hu R in
/-- **The corner of `ra` is a corner leaf of the tree of the first neighbour**, unless it is its root. -/
theorem M2Run.corner_in_ra (hne : (r.treeAt (r.graph.m2ra (r.m2z d))).1 ≠ r.graph.m2ra (r.m2z d)) :
    r.graph.cornerNames.getD (r.graph.m2ra (r.m2z d)) 0 ∈
      (r.treeAt (r.graph.m2ra (r.m2z d))).2.cornerNames := by
  have he : r.graph.m2ra (r.m2z d) = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  rw [he] at hne ⊢
  refine R.corner_in hu ?_ hne
  unfold OState.black
  have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
  rw [hli, st.C.colourAcrossEdge]
  have hb := R.black
  unfold OState.black at hb
  rw [st.C.colour_at_next_vertex] at hb
  simpa using hb

include hu R in
/-- **The corner of `rc` is a corner leaf of the tree of the second neighbour**, unless it is its root. -/
theorem M2Run.corner_in_rc
    (hne : (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1 ≠ r.graph.R (r.graph.L (r.m2z d))) :
    r.graph.cornerNames.getD (r.graph.R (r.graph.L (r.m2z d))) 0 ∈
      (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.cornerNames := by
  have he : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [← R.hx, enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL]
  rw [he] at hne ⊢
  refine R.corner_in hu ?_ hne
  unfold OState.black
  have hc := st.C.colourAtFace (st.S.left R.x₀)
  rw [Equiv.Perm.mul_apply] at hc
  rw [hc]
  exact R.black

include hu in
/-- The tree found at a dart is an entry of the vertex trees whose root lies at the vertex of the dart. -/
theorem M2Run.treeAt_mem (y : Dt) :
    r.treeAt (R.e y) ∈ r.vertexTrees ∧ r.atVertex (r.treeAt (R.e y)).1 (R.e y) = true := by
  obtain ⟨v, hv, hyv, hmem, hroot, -⟩ := R.treeAt_spec hu y
  refine ⟨hmem, ?_⟩
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hs : st.S.left.SameCycle v.root y := Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hyv)
  rw [← hroot]
  exact sameCycle_code_of_left R.e R.hL hs

include hu in
/-- Two darts with the same tree found lie at one vertex. -/
theorem M2Run.sameCycle_of_treeAt {y₁ y₂ : Dt} (h : r.treeAt (R.e y₁) = r.treeAt (R.e y₂)) :
    st.S.left.SameCycle y₁ y₂ := by
  obtain ⟨v₁, hv₁, hy₁, -, hr₁, -⟩ := R.treeAt_spec hu y₁
  obtain ⟨v₂, hv₂, hy₂, -, hr₂, -⟩ := R.treeAt_spec hu y₂
  have hroot : v₁.root = v₂.root := R.e.injective (Fin.ext (by rw [hr₁, hr₂, h]))
  have := uinv_vert_unique hu hv₁ hv₂ (by rw [hroot]; exact List.mem_cons_self) List.mem_cons_self
  subst this
  have cyc : IsCycleList st.S.left⁻¹ (v₁.root :: v₁.ds) :=
    hu.records.vertCycle (v₁.root, v₁.ds) (List.mem_map.mpr ⟨v₁, hv₁, rfl⟩)
  exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem hy₁ hy₂)

include hu R in
/-- **The vertex trees at the contraction** (M2VertexTrees): the vertices of `ra`, of `R (L z)` and of `z` have
vertex trees, and these are three distinct entries. -/
theorem M2Run.vertexTrees_three :
    (∀ j ∈ [r.graph.m2ra (r.m2z d), r.graph.R (r.graph.L (r.m2z d)), r.m2z d],
      ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) ∧
    r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.m2ra (r.m2z d)) ∧
    r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∧
    r.treeAt (r.graph.m2ra (r.m2z d)) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) := by
  have hra : r.graph.m2ra (r.m2z d) = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have hrc : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [← R.hx, enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL]
  have hz : r.m2z d = (R.e R.x₀).val := R.hx.symm
  rw [hra, hrc, hz]
  have hmate := fun x => st.C.mate_at_differentVertex x
  have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
  have two := R.move.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨_, (R.treeAt_mem hu _).1, (R.treeAt_mem hu _).2⟩
    · exact ⟨_, (R.treeAt_mem hu _).1, (R.treeAt_mem hu _).2⟩
    · exact ⟨_, (R.treeAt_mem hu _).1, (R.treeAt_mem hu _).2⟩
  · intro h
    have hs := R.sameCycle_of_treeAt hu h
    exact hmate R.x₀ (hs.trans hraL)
  · intro h
    have hs := R.sameCycle_of_treeAt hu h
    have hzL : st.S.left.SameCycle (st.S.left R.x₀) R.x₀ := ⟨-1, by simp⟩
    exact hmate (st.S.left R.x₀) (hzL.trans hs)
  · intro h
    have hs := R.sameCycle_of_treeAt hu h
    exact R.move.2.2 (hraL.symm.trans hs)

end Facts

end SymPlGH.Paper.Section14Record
