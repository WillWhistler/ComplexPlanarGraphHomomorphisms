module

public import SymPlGH.Decision.Even.Open.StateM2Outer

/-!
# The invariant after M2

Lemmas 14.5 and 14.8, Theorem 42.1 and Section 14: the state after M2 (`OState.m2Next`), from a
state in the normal form for M2 with names for the move (`M2Fresh`), keeps the invariant of the open state
(`StateInv.m2Next`). The selector data pass to the surviving darts by `M2At.cut_data`: the outer darts and the marked
vertices after the move are those of the cut (`m2_outer_iff`, `m2_marked_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

include inv move normal in
/-- **A record after M2 carries a mark** exactly when one of its darts is an old marked dart. -/
theorem m2_next_marked_rec (Kt' : OpenKit) {v : VRec (move.cut st.C).Dart}
    (hv : v ∈ (st.m2Next Kt' d move yf ys).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) := by
  obtain ⟨w, hw, tree, root, ds⟩ := m2_next_vert inv move normal yf ys Kt' hv
  have darts : (v.root :: v.ds).map (move.cut st.C).flag = w.root :: w.ds := by
    rw [List.map_cons, root, ds]
  have memw : ∀ f ∈ v.root :: v.ds, (move.cut st.C).flag f ∈ w.root :: w.ds := fun f hf => by
    rw [← darts]; exact List.mem_map_of_mem hf
  have onto : ∀ x ∈ w.root :: w.ds, ∃ f ∈ v.root :: v.ds, (move.cut st.C).flag f = x := fun x hx => by
    rw [← darts] at hx; exact List.mem_map.mp hx
  have has : ∀ {x : D} {u : VRec D}, (x = u.root ∨ x ∈ u.ds) → recordHas x u = true := fun h =>
    decide_eq_true (List.mem_cons.mpr h)
  rw [tree]
  rcases List.mem_cons.mp hw with h | h
  · subst h
    obtain ⟨t, t', hX, hX', -, -, -, -, -, -, -⟩ := m2_merged_darts inv normal
    have hmk : (Sum.inr markOne ∈ (st.m2Merged Kt' d ys).tree.items ∨
        Sum.inr markTwo ∈ (st.m2Merged Kt' d ys).tree.items) ↔
        (Sum.inr markOne ∈ (st.m2PX d).tree.items ∨ Sum.inr markTwo ∈ (st.m2PX d).tree.items) ∨
        (Sum.inr markOne ∈ (st.m2PX' d).tree.items ∨ Sum.inr markTwo ∈ (st.m2PX' d).tree.items) := by
      simp [OState.m2Merged, m2Tree, CTree.items, CForest.items]
      tauto
    rw [hmk]
    constructor
    · rintro (hx | hx)
      · obtain ⟨f, hf, e⟩ := onto _ List.mem_cons_self
        exact ⟨f, hf, st.m2PX d, normal.memX, Or.inl (by rw [e, normal.rootX]; rfl), hx⟩
      · have rgIn : st.m2rg d ∈ (st.m2Merged Kt' d ys).root :: (st.m2Merged Kt' d ys).ds := by
          refine List.mem_cons_of_mem _ ?_
          show st.m2rg d ∈ (st.m2PX d).ds.dropLast ++ (st.m2PX' d).ds
          rw [hX']
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨f, hf, e⟩ := onto _ rgIn
        exact ⟨f, hf, st.m2PX' d, normal.mem_x', Or.inr (by rw [e, hX']; exact List.mem_cons_self), hx⟩
    · rintro ⟨f, hf, u, hu, hfu, hm⟩
      have hfw := memw f hf
      have inXX' : recordHas ((move.cut st.C).flag f) (st.m2PX d) = true ∨
          recordHas ((move.cut st.C).flag f) (st.m2PX' d) = true := by
        rcases List.mem_cons.mp hfw with e | e
        · exact Or.inl (has (Or.inl (by rw [e, normal.rootX]; rfl)))
        · change (move.cut st.C).flag f ∈ (st.m2PX d).ds.dropLast ++ (st.m2PX' d).ds at e
          rcases List.mem_append.mp e with e | e
          · exact Or.inl (has (Or.inr (List.dropLast_subset _ e)))
          · exact Or.inr (has (Or.inr e))
      rcases inXX' with hx | hx
      · have := inv.record_unique _ hu _ normal.memX (has hfu) hx
        rw [this] at hm
        exact Or.inl hm
      · have := inv.record_unique _ hu _ normal.mem_x' (has hfu) hx
        rw [this] at hm
        exact Or.inr hm
  · have wMem := m2_rest_mem normal h
    constructor
    · intro hm
      obtain ⟨f, hf, e⟩ := onto _ List.mem_cons_self
      exact ⟨f, hf, w, wMem, Or.inl e, hm⟩
    · rintro ⟨f, hf, u, hu, hfu, hm⟩
      have := inv.record_unique _ hu _ wMem (has hfu) (decide_eq_true (memw f hf))
      rw [this] at hm
      exact hm

include inv move hd normal in
/-- **The marked vertices after M2** are those of the cut. -/
theorem m2_marked_iff (Kt' : OpenKit) (e : (move.cut st.C).Dart) :
    (st.m2Next Kt' d move yf ys).markedP e ↔ (move.cut st.C).MarkedOf st.markedP e := by
  obtain ⟨t, ht⟩ := normal.x_list inv
  rw [M2At.markedOf_iff (X := (st.m2PX d).root :: (st.m2PX d).ds) (X' := (st.m2PX' d).root :: (st.m2PX' d).ds)
    st.C move inv.records (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.memX, rfl⟩, rfl⟩)
    (by rw [ht]; simp) (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.mem_x', rfl⟩, rfl⟩)
    (by rw [normal.rootX']; exact List.mem_cons_self), ← m2_verts_eq inv move hd normal yf ys Kt']
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he,
      (m2_next_marked_rec inv move normal yf ys Kt' hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he, (m2_next_marked_rec inv move normal yf ys Kt' hv).mpr hf⟩

include inv move hd normal in
/-- **The outer darts after M2** are those of the cut. -/
theorem m2_outer_iff (Kt' : OpenKit) (e : (move.cut st.C).Dart) :
    (st.m2Next Kt' d move yf ys).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  obtain ⟨t, ht⟩ := normal.x_list inv
  rw [M2At.outerOf_iff (X := (st.m2PX d).root :: (st.m2PX d).ds) (X' := (st.m2PX' d).root :: (st.m2PX' d).ds)
    st.C move inv.records (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.memX, rfl⟩, rfl⟩)
    (by rw [ht]; simp) (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.mem_x', rfl⟩, rfl⟩)
    (by rw [normal.rootX']; exact List.mem_cons_self) (outer := st.OuterP) (fun x => Iff.rfl) e]
  change OuterListed (facePieces (st.m2Data Kt' d move yf ys).pieces) e ↔ _
  rw [m2_outers_eq inv move hd normal yf ys Kt']

include inv move hd normal in
/-- **The selector data after M2.** -/
theorem m2_sel (Kt' : OpenKit) :
    OpenSelectorData (st.m2Next Kt' d move yf ys).S (st.m2Next Kt' d move yf ys).C
      (st.m2Next Kt' d move yf ys).OuterP (st.m2Next Kt' d move yf ys).markedP := by
  have ho : (st.m2Next Kt' d move yf ys).OuterP = (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (m2_outer_iff inv move hd normal yf ys Kt' e)
  have hm : (st.m2Next Kt' d move yf ys).markedP = (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (m2_marked_iff inv move hd normal yf ys Kt' e)
  rw [ho, hm]
  exact M2At.cut_data st.C move inv.sel

include inv move hd normal in
/-- **The invariant after M2**: from a state in the normal form for M2 at `d`, with names for the move, the state after
M2 keeps the invariant of the open state. -/
theorem StateInv.m2Next (laws : KitLaws Kt letters decs) (fresh : M2Fresh Kt st d yf ys) :
    StateInv Kt letters decs PM (st.m2Next Kt d move yf ys) where
  records := m2_records inv move hd normal yf ys Kt
  cname_inj := m2_cname_inj inv move hd yf ys Kt
  cname_mark := m2_cname_mark inv move hd yf ys Kt
  corners := m2_corners inv move hd normal yf ys Kt
  items := m2_items inv move hd normal yf ys Kt
  seg_items := m2_seg_items inv move hd yf ys Kt
  tree_ok := m2_tree_ok inv move hd normal yf ys laws fresh
  leaves_nodup := m2_leaves_nodup inv move hd normal yf ys Kt
  marks_left := m2_marks_left inv move normal yf ys Kt
  fringe_ok := m2_fringe_ok inv move hd normal yf ys fresh
  piece_ok := m2_piece_ok inv move yf ys Kt
  legs_nodup := m2_legs_nodup inv move yf ys Kt fresh
  legs_obj := m2_legs_obj inv move hd normal yf ys fresh
  region_mem := m2_region_mem inv move hd normal yf ys fresh
  inner_marks := m2_inner_marks inv move hd normal yf ys fresh
  pieces_shape := m2_pieces_shape inv move hd normal yf ys fresh
  outer_ok := m2_outer_ok inv move hd normal yf ys fresh
  sel := m2_sel inv move hd normal yf ys Kt

end Next

end SymPlGH.Decision.Even.Open
