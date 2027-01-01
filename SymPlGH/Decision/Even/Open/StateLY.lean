module

public import SymPlGH.Decision.Even.Open.StateBLRecords

/-!
# A black leaf petal at the end `y` of degree two

Lemmas 14.5 and 14.9 (the leaf petal at a black face): when the end `y`
(shore `R`) of a black bigon has degree two, its only darts are the corner `Q_y` at `re₁` and the dart `e₂` of the
bigon, so its record is `⟨re₁, [e₂], Ty⟩` and the move removes both darts: `y` keeps no edge (`LYCore`; then `h₁ = e₂`
and the root of `y` is `re₁`). The other end `x`, the hub, has degree at least four. After the move on a cut of the two
edges of the bigon the records are `x` with the graft at `P_x` and the other records (`LYCore.frameD_verts`), and they
keep the facts of the invariant read on the records: the contours, the trees, the leaves, the marks and the vertex
lists of the cut (`LYCore.ly_items`, `LYCore.ly_tree_ok`, `LYCore.ly_leaves_nodup`, `LYCore.ly_marks_left`,
`LYCore.ly_verts_eq`, `LYCore.ly_marked_rec`), from the facts of the parts of the data (`BBXBig`, `BBEnds`, `BLBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The data of a black bigon whose end `y` has degree two**: the record of `x`, rooted at the black corner after
its white corner `h₂` and listing the bigon last, and the record of `y`, rooted at the corner `Q_y` and holding `e₂`
besides, first; the bigon first among the black faces, listed from `e₁`; `x` on the shore `L`; the plan lists no
further darts of `y`. -/
structure LYCore (st : OState D) (pl : BBPlan D) : Prop extends BBBase st pl where
  verts : st.verts = ⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ ::
    ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :: pl.restV
  dsY : pl.dsY = []

/-! ### The parts and the end of degree two -/

section Parts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl)

include dat in
/-- The core data of the leaf move at `y` give its end data. -/
theorem LYCore.toEnds : BBEnds st pl ⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩
    ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :=
  ⟨dat.toBBBase, dat.verts, by simp, by simp⟩

include dat in
/-- The core data of the leaf move at `y` give its data at a large vertex `x`. -/
theorem LYCore.toXBig : BBXBig st pl := ⟨dat.toBBBase, by rw [dat.verts]; exact List.mem_cons_self⟩

include dat in
/-- The vertex record of `y` is a vertex of the state. -/
theorem LYCore.memY : (⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- **The petal**: `y` is the end of degree two, on the shore `R`. -/
theorem LYCore.toBL : BLBase st pl true := ⟨dat.toBBBase, dat.memY⟩

include inv dat in
/-- The record of `y` is a cycle of `left⁻¹` of two darts. -/
theorem LYCore.cycY : IsCycleList st.S.left⁻¹ [st.bbRe₁ pl, st.bbE₂ pl] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memY, rfl⟩)

include inv dat in
/-- **The white corner of `y` is at `e₂`**: `y` has degree two. -/
theorem LYCore.h₁_eq : st.bbH₁ pl = st.bbE₂ pl := by
  have h := (dat.cycY inv).2.2 0 (by simp)
  show st.S.left⁻¹ (st.bbRe₁ pl) = st.bbE₂ pl
  simpa using h

include inv dat in
/-- **The root of `y` is the corner `Q_y`.** -/
theorem LYCore.ry_eq : st.bbRy pl = st.bbRe₁ pl := by
  have h := (dat.cycY inv).2.2 1 (by simp)
  show st.S.left⁻¹ (st.bbH₁ pl) = _
  rw [dat.h₁_eq inv]
  simpa using h

include inv dat in
/-- The tree of `y` reads its white corner at `e₂`. -/
theorem LYCore.itemsY : pl.Ty.items = st.seg (st.bbE₂ pl) := by
  rw [inv.items _ dat.memY]
  simp [OState.cornerItems, dat.white_e₂ inv]

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **No dart of `y` survives.** -/
theorem LYCore.pull_y : pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) = [] := by
  have out₁ : ∀ e, K.flag e ≠ st.bbE₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₁ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.1 rfl
  rw [dat.ry_eq inv, dat.dsY, dat.h₁_eq inv, List.nil_append, pullList_cons_out _ out₂, pullList_cons_out _ out₁]
  rfl

include inv dat hK in
/-- The record of `y` after the move vanishes. -/
theorem LYCore.pullTo_y : (st.bbY' pl Kt).pullTo K.flag = none := by
  have e : pullList K.flag ((st.bbY' pl Kt).root :: (st.bbY' pl Kt).ds) = [] := dat.pull_y inv hK
  unfold VRec.pullTo
  rw [e]

include inv dat hK in
/-- The records after the move, read on the cut, drop the record of `y`. -/
theorem LYCore.filterMap_verts (l : List (VRec D)) :
    (st.bbX' pl Kt :: st.bbY' pl Kt :: l).filterMap (VRec.pullTo K.flag) =
      (st.bbX' pl Kt :: l).filterMap (VRec.pullTo K.flag) := by
  rw [show st.bbX' pl Kt :: st.bbY' pl Kt :: l = [st.bbX' pl Kt] ++ (st.bbY' pl Kt :: l) from rfl,
    List.filterMap_append, List.filterMap_cons_none (dat.pullTo_y inv hK), ← List.filterMap_append]
  rfl

include inv dat hK in
/-- **The records after the move at the original addresses**: `x` with the graft at `P_x` and the other records;
`y` has none. -/
theorem LYCore.frameD_verts {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts = st.bbX' pl Kt :: pl.restV := by
  show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
    (fun v => (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D)) = _
  rw [dat.filterMap_verts inv hK]
  refine filterMap_pullTo_back _ _ fun v hv x hx => ?_
  rcases List.mem_cons.mp hv with rfl | hv
  · exact dat.toXBig.surv_x inv hK hx
  · exact dat.toEnds.surv_rest inv hK hv hx

end Parts

/-! ### The records after the move -/

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat hK in
/-- **A record after the move**, read at the original addresses, is `x` with the graft or an other record. -/
theorem LYCore.ly_vert_cases {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈ st.bbX' pl Kt :: pl.restV := by
  have hv' : (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈
      (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts := List.mem_map_of_mem hv
  rwa [dat.frameD_verts inv hK] at hv'

include inv dat hK in
/-- **The contours of the trees after the move read the corners after the move.** -/
theorem LYCore.ly_items : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    v.tree.items = (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten := by
  intro v hv
  have hds : (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten =
      ((v.ds.map K.flag).map (st.bbCornerItems pl Kt)).flatten := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => OState.bbNext_cornerItems e
  rw [hds]
  rcases List.mem_cons.mp (dat.ly_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨-, hd, ht⟩ := h
    rw [hd, ht]
    exact dat.toXBig.items_x' inv
  · exact dat.toEnds.items_rest inv h

include inv dat hK in
/-- **The trees after the move are well formed**, read the letters of their legs and have listed decoders. -/
theorem LYCore.ly_tree_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
      v.tree.WF (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) =
        (st.bbNextG pl Kt K ws ps om).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) := by
  intro v hv
  have hs : (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) := K.shore v.root
  have hl : (st.bbNextG pl Kt K ws ps om).legWord = st.legWord := rfl
  rw [hs, hl]
  rcases List.mem_cons.mp (dat.ly_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [hr, ht, dat.shore_rx inv]
    exact dat.toXBig.tree_ok_x' inv laws fresh
  · exact inv.tree_ok _ (dat.toEnds.memRest h)

include inv dat hK in
/-- The trees after the move, read at the original addresses, are those of the frame after the move. -/
theorem LYCore.ly_trees {β : Type} (g : CTree → List β) :
    (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) =
      g (st.bbX' pl Kt).tree ++ pl.restV.flatMap fun v => g v.tree := by
  have e : (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts.flatMap (fun v => g v.tree) =
      (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) := by
    show ((st.bbNextG pl Kt K ws ps om).verts.map fun v => (⟨K.flag v.root, v.ds.map K.flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, dat.frameD_verts inv hK]
  simp only [List.flatMap_cons]

include inv dat hK in
/-- **The leaves of the trees after the move are distinct**: they are old leaves. -/
theorem LYCore.ly_leaves_nodup :
    ((st.bbNextG pl Kt K ws ps om).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.ly_trees inv hK CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  simp only [List.flatMap_cons] at h
  obtain ⟨lx, -⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  refine List.Sublist.nodup ?_ h
  simp only [OState.bbX', CTree.leaves_substAt, lx]
  exact (flatMap_erase_sublist _ _).append (List.sublist_append_right _ _)

include inv dat hK in
/-- The trees after the move carrying a mark lie on the shore `L`. -/
theorem LYCore.ly_marks_left : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.bbNextG pl Kt K ws ps om).C.shore v.root = false := by
  intro v hv hm
  rw [show (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) from K.shore v.root]
  rcases List.mem_cons.mp (dat.ly_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    rw [h.1]
    exact dat.shore_rx inv
  · exact inv.marks_left _ (dat.toEnds.memRest h) hm

include inv dat hK in
/-- **The vertex records after the move** are the records of the cut, rooted at their first darts. -/
theorem LYCore.ly_verts_eq :
    (st.bbDataG pl Kt K ws ps om).verts.map (fun v => (v.root, v.ds)) =
      K.rootVerts (restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  have hX := dat.toXBig
  obtain ⟨ex, hex⟩ := hX.surv_x inv hK (List.mem_cons_self (a := st.bbRx pl) (l := pl.dsX ++ [st.bbH₂ pl]))
  have ny : nonemptyPull K.flag (st.bbRe₁ pl :: [st.bbE₂ pl]) = [] := by
    have e : pullList K.flag (st.bbRe₁ pl :: [st.bbE₂ pl]) = [] := by
      have h := dat.pull_y inv hK
      rwa [dat.ry_eq inv, dat.dsY, dat.h₁_eq inv, List.nil_append] at h
    unfold nonemptyPull
    rw [ite_eq_left e]
  have nx : nonemptyPull K.flag (st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) =
      [pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds)] := by
    have hne : pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds) ≠ [] :=
      pullList_ne_nil_of_mem K.flag List.mem_cons_self hex
    unfold nonemptyPull
    rw [BBCore.pull_x (Kt := Kt) hK, ite_eq_right hne]
  have lists : restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      (st.bbX' pl Kt :: pl.restV).map fun v => pullList K.flag (v.root :: v.ds) := by
    rw [restrictLists, vertLists, List.map_map, dat.verts, List.map_cons, List.map_cons, List.flatMap_cons,
      List.flatMap_cons]
    simp only [Function.comp_apply]
    rw [nx, ny, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map, List.map_cons]
    · rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      obtain ⟨e, he⟩ := dat.toEnds.surv_rest inv hK hv List.mem_cons_self
      exact pullList_ne_nil_of_mem K.flag List.mem_cons_self he
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
      (fun v => (v.root, v.ds)) = _
    rw [dat.filterMap_verts inv hK]
    simp only [List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList K.flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black (K.flag r) = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hl'
        change pullList K.flag (st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) = r :: rest' at hl'
        rw [← hex, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [hex]
        exact inv.root_black hX.memX
      · obtain ⟨e, he⟩ := dat.toEnds.surv_rest inv hK h List.mem_cons_self
        rw [← he, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [he]
        exact inv.root_black (dat.toEnds.memRest h)
    show (!K.colouring.faceColour r) = true
    rw [K.faceColour r, st.root_colour head]
    rfl

include inv dat hK in
/-- **A record after the move carries a mark** exactly when one of its darts is an old marked dart. -/
theorem LYCore.ly_marked_rec {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP (K.flag f) := by
  rcases List.mem_cons.mp (dat.ly_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨hr, hds, htr⟩ := h
    obtain ⟨hsub, hmk⟩ := dat.toXBig.marked_x' inv
    refine inv.marked_rec_of K.flag dat.toXBig.memX (fun f hf => hsub _ ?_) (by rw [htr]; exact hmk)
    rcases List.mem_cons.mp hf with h | h
    · rw [h, hr]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hds ▸ List.mem_map_of_mem h)
  · refine inv.marked_rec_of K.flag (dat.toEnds.memRest h) (fun f hf => ?_) Iff.rfl
    rcases List.mem_cons.mp hf with h' | h'
    · rw [h']
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h')

end Next

end SymPlGH.Decision.Even.Open
