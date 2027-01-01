module

public import SymPlGH.Decision.Even.Open.StateBBNext

/-!
# A black bigon with an end of degree two

Lemma 14.9 (the separating bigon, where a marked tree is retained; the black leaf petal), Lemma 14.5 and
Theorem 42.1:
when the end `x` (shore `L`) of a black bigon has degree two, its only darts are the corner `P_x` at `re₂` and the
dart `e₁` of the bigon, so its record is `⟨re₂, [e₁], Tx⟩` and the move removes both darts: `x` keeps no edge
(`BDCore`; then `h₂ = e₁` and the root of `x` is `re₂`). The other end `y` has degree at least four. After the move on
a cut of the two edges of the bigon the records are `y` with the graft at `Q_y` and the other records
(`BDCore.frameD_verts`), and they keep the facts of the invariant read on the records: the contours, the trees, the
leaves, the marks and the vertex lists of the cut (`BDCore.bd_items`, `BDCore.bd_tree_ok`, `BDCore.bd_leaves_nodup`,
`BDCore.bd_marks_left`, `BDCore.bd_verts_eq`, `BDCore.bd_marked_rec`), from the facts of the parts of the data
(`BBYBig`, `BBEnds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The data of a black bigon whose end `x` has degree two**: the record of `x`, rooted at the corner `P_x` and
holding `e₁` besides, and the record of `y`, rooted at the black corner after its white corner `h₁` and listing the
bigon last, first; the bigon first among the black faces, listed from `e₁`; `x` on the shore `L`; the plan lists no
further darts of `x`. -/
structure BDCore (st : OState D) (pl : BBPlan D) : Prop extends BBBase st pl where
  verts : st.verts = ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ ::
    ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ :: pl.restV
  dsX : pl.dsX = []

/-! ### The parts and the end of degree two -/

section Parts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)

include dat in
/-- The core data of a black-double plan give its end data. -/
theorem BDCore.toEnds : BBEnds st pl ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩
    ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ :=
  ⟨dat.toBBBase, dat.verts, by simp, by simp⟩

include dat in
/-- The core data of a black-double plan give its data at a large vertex `y`. -/
theorem BDCore.toYBig : BBYBig st pl :=
  ⟨dat.toBBBase, by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩

include dat in
/-- The vertex record of `x` is a vertex of the state. -/
theorem BDCore.memX : (⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_self

include inv dat in
/-- The record of `x` is a cycle of `left⁻¹` of two darts. -/
theorem BDCore.cycX : IsCycleList st.S.left⁻¹ [st.bbRe₂ pl, pl.e₁] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memX, rfl⟩)

include inv dat in
/-- **The white corner of `x` is at `e₁`**: `x` has degree two. -/
theorem BDCore.h₂_eq : st.bbH₂ pl = pl.e₁ := by
  have h := (dat.cycX inv).2.2 0 (by simp)
  show st.S.left⁻¹ (st.bbRe₂ pl) = pl.e₁
  simpa using h

include inv dat in
/-- **The root of `x` is the corner `P_x`.** -/
theorem BDCore.rx_eq : st.bbRx pl = st.bbRe₂ pl := by
  have h := (dat.cycX inv).2.2 1 (by simp)
  show st.S.left⁻¹ (st.bbH₂ pl) = _
  rw [dat.h₂_eq inv]
  simpa using h

include inv dat in
/-- `x` has degree two: `left` moves `e₁` back to the corner `P_x`. -/
theorem BDCore.left_e₁ : st.S.left pl.e₁ = st.bbRe₂ pl := by
  rw [← dat.h₂_eq inv]
  exact OState.bb_left_h₂ st pl

include inv dat in
/-- The tree of `x` reads its white corner at `e₁`. -/
theorem BDCore.itemsX : pl.Tx.items = st.seg pl.e₁ := by
  rw [inv.items _ dat.memX]
  simp [OState.cornerItems, dat.white_e₁ inv]

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- **No dart of `x` survives.** -/
theorem BDCore.pull_x : pullList K.flag (st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) = [] := by
  have out₁ : ∀ e, K.flag e ≠ pl.e₁ := fun e h => ((hK _).mp ⟨e, h⟩).1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.2 rfl
  rw [dat.rx_eq inv, dat.dsX, dat.h₂_eq inv, List.nil_append, pullList_cons_out _ out₂, pullList_cons_out _ out₁]
  rfl

include inv dat hK in
/-- **The records after the move at the original addresses**: `y` with the graft at `Q_y` and the other records;
`x` has none. -/
theorem BDCore.frameD_verts {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts = st.bbY' pl Kt :: pl.restV := by
  show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
    (fun v => (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D)) = _
  have hx : (st.bbX' pl Kt).pullTo K.flag = none := by
    have e : pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds) = [] := dat.pull_x inv hK
    unfold VRec.pullTo
    rw [e]
  rw [List.filterMap_cons_none hx]
  refine filterMap_pullTo_back _ _ fun v hv x hx => ?_
  rcases List.mem_cons.mp hv with rfl | hv
  · exact dat.toYBig.surv_y inv hK hx
  · exact dat.toEnds.surv_rest inv hK hv hx

end Parts

/-! ### The records after the move -/

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat hK in
/-- **A record after the move**, read at the original addresses, is `y` with the graft or an other record. -/
theorem BDCore.bd_vert_cases {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈ st.bbY' pl Kt :: pl.restV := by
  have hv' : (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈
      (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts := List.mem_map_of_mem hv
  rwa [dat.frameD_verts inv hK] at hv'

include inv dat hK in
/-- **The contours of the trees after the move read the corners after the move.** -/
theorem BDCore.bd_items : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    v.tree.items = (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten := by
  intro v hv
  have hds : (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten =
      ((v.ds.map K.flag).map (st.bbCornerItems pl Kt)).flatten := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => OState.bbNext_cornerItems e
  rw [hds]
  rcases List.mem_cons.mp (dat.bd_vert_cases inv hK hv) with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨-, hd, ht⟩ := h
    rw [hd, ht]
    exact dat.toYBig.items_y' inv
  · exact dat.toEnds.items_rest inv h

include inv dat hK in
/-- **The trees after the move are well formed**, read the letters of their legs and have listed decoders. -/
theorem BDCore.bd_tree_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
      v.tree.WF (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) =
        (st.bbNextG pl Kt K ws ps om).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) := by
  intro v hv
  have hs : (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) := K.shore v.root
  have hl : (st.bbNextG pl Kt K ws ps om).legWord = st.legWord := rfl
  rw [hs, hl]
  rcases List.mem_cons.mp (dat.bd_vert_cases inv hK hv) with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [hr, ht, dat.shore_ry]
    exact dat.toYBig.tree_ok_y' inv laws fresh
  · exact inv.tree_ok _ (dat.toEnds.memRest h)

include inv dat hK in
/-- The trees after the move, read at the original addresses, are those of the frame after the move. -/
theorem BDCore.bd_trees {β : Type} (g : CTree → List β) :
    (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) =
      g (st.bbY' pl Kt).tree ++ pl.restV.flatMap fun v => g v.tree := by
  have e : (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts.flatMap (fun v => g v.tree) =
      (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) := by
    show ((st.bbNextG pl Kt K ws ps om).verts.map fun v => (⟨K.flag v.root, v.ds.map K.flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, dat.frameD_verts inv hK]
  simp only [List.flatMap_cons]

include inv dat hK in
/-- **The leaves of the trees after the move are distinct**: they are old leaves. -/
theorem BDCore.bd_leaves_nodup :
    ((st.bbNextG pl Kt K ws ps om).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.bd_trees inv hK CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  simp only [List.flatMap_cons] at h
  obtain ⟨-, ly⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  refine List.Sublist.nodup ?_ h
  simp only [OState.bbY', CTree.leaves_substAt, ly]
  exact ((flatMap_erase_sublist _ _).append (List.Sublist.refl _)).trans (List.sublist_append_right _ _)

include inv dat hK in
/-- The trees after the move carrying a mark lie on the shore `L`. -/
theorem BDCore.bd_marks_left : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.bbNextG pl Kt K ws ps om).C.shore v.root = false := by
  intro v hv hm
  rw [show (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) from K.shore v.root]
  rcases List.mem_cons.mp (dat.bd_vert_cases inv hK hv) with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [ht] at hm
    rw [hr]
    exact dat.toYBig.marks_y' inv hm
  · exact inv.marks_left _ (dat.toEnds.memRest h) hm

include inv dat hK in
/-- **The vertex records after the move** are the records of the cut, rooted at their first darts. -/
theorem BDCore.bd_verts_eq :
    (st.bbDataG pl Kt K ws ps om).verts.map (fun v => (v.root, v.ds)) =
      K.rootVerts (restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  have hY := dat.toYBig
  obtain ⟨ey, hey⟩ := hY.surv_y inv hK (List.mem_cons_self (a := st.bbRy pl) (l := pl.dsY ++ [st.bbH₁ pl]))
  have nx : nonemptyPull K.flag (st.bbRe₂ pl :: [pl.e₁]) = [] := by
    have e : pullList K.flag (st.bbRe₂ pl :: [pl.e₁]) = [] := by
      have h := dat.pull_x inv hK
      rwa [dat.rx_eq inv, dat.dsX, dat.h₂_eq inv, List.nil_append] at h
    unfold nonemptyPull
    rw [ite_eq_left e]
  have lists : restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      (st.bbY' pl Kt :: pl.restV).map fun v => pullList K.flag (v.root :: v.ds) := by
    rw [restrictLists, vertLists, List.map_map, dat.verts, List.map_cons, List.flatMap_cons]
    simp only [Function.comp_apply]
    rw [nx, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map]
    · simp only [List.map_cons, Function.comp_apply]
      rw [BBCore.pull_y hK]
      rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      rcases List.mem_cons.mp hv with h | h
      · rw [h]
        exact pullList_ne_nil_of_mem K.flag List.mem_cons_self hey
      · obtain ⟨e, he⟩ := dat.toEnds.surv_rest inv hK h List.mem_cons_self
        exact pullList_ne_nil_of_mem K.flag List.mem_cons_self he
  have hxnone : (st.bbX' pl Kt).pullTo K.flag = none := by
    have e : pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds) = [] := dat.pull_x inv hK
    unfold VRec.pullTo
    rw [e]
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · simp only [OState.bbDataG, List.filterMap_cons_none hxnone, List.map_filterMap, pullTo_map,
      List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList K.flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black (K.flag r) = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hl'
        change pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) = r :: rest' at hl'
        rw [← hey, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [hey]
        exact inv.root_black hY.memY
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
theorem BDCore.bd_marked_rec {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP (K.flag f) := by
  rcases List.mem_cons.mp (dat.bd_vert_cases inv hK hv) with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, hds, htr⟩ := h
    obtain ⟨hsub, hmk⟩ := dat.toYBig.marked_y' inv
    refine inv.marked_rec_of K.flag dat.toYBig.memY (fun f hf => hsub _ ?_) (by rw [htr]; exact hmk)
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
