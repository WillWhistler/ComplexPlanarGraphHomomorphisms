module

public import SymPlGH.Decision.Even.Open.StateBLOuterInv
public import SymPlGH.Decision.Even.Open.StateBDData

/-!
# A black leaf petal whose two ends have degree two

Lemma 14.9 (the shaded leaf: if the hub has degree two as well, it carries a mark and becomes a
detached tree) and Theorem 42.1 (a detached marked tree is retained): when both ends of a black bigon have
degree two (`LYDCore`), the component is the digon of `x` and `y`, whose outer face `W = [re₂, re₁]` is an outer
piece. The move at `u = y`, on a cut of the two edges of the bigon, removes all four darts of the component: no record
of `x` or `y` survives (`LYDCore.frameD_verts`), and the records after the move are the other records, which keep the
facts of the invariant read on the records (`LYDCore.lyd_items`, `LYDCore.lyd_tree_ok`, `LYDCore.lyd_leaves_nodup`,
`LYDCore.lyd_marks_left`, `LYDCore.lyd_verts_eq`, `LYDCore.lyd_marked_rec`).

`W` reads the fringes of `e₁`, the white corner of `y`, the fringes of `e₂` and the white corner of `x`
(`OState.lyd_reading_W`). It reads a mark, and the white corner of `y` holds legs only, so `x` carries a mark in its white
corner (`LYDCore.mark_mem`); the leaves of `x` are marks read once (`LYDCore.leaves_x`). The tree of `x` re-rooted at
its mark, with the graft at `P_x` (`OState.bdTree`), reads from its mark what `W` reads with the block of the closed
tree of `y` replaced by the new legs of the graft (`LYDCore.bdTree_reading`). After the move this tree is the piece of
the outer region in place of `W` (`OState.lydPieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The data of a black leaf petal whose two ends have degree two**: the record of `x`, rooted at the corner `P_x`
and holding `e₁` besides, and the record of `y`, rooted at the corner `Q_y` and holding `e₂` besides, first; the bigon
first among the black faces, listed from `e₁`; `x` on the shore `L`; the plan lists no further darts of `x` or `y`; the
outer face `W = [re₂, re₁]` of the digon an outer piece. -/
structure LYDCore (st : OState D) (pl : BBPlan D) : Prop extends BBBase st pl where
  verts : st.verts = ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ :: ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :: pl.restV
  dsX : pl.dsX = []
  dsY : pl.dsY = []
  piece : Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] ∈ st.pieces

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- **The outer pieces after a black leaf petal whose two ends have degree two**: `W` replaced by the tree of `x`
re-rooted at its mark, with the graft at `P_x`. -/
def lydPieces : List (Piece D) :=
  st.pieces.flatMap (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl] [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)])

end OState

/-! ### The parts and the ends of degree two -/

section Parts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)

include dat in
/-- The core data of the double leaf move give its end data. -/
theorem LYDCore.toEnds : BBEnds st pl ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :=
  ⟨dat.toBBBase, dat.verts, by simp, by simp⟩

include dat in
/-- The vertex record of `x` is a vertex of the state. -/
theorem LYDCore.memX : (⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_self

include dat in
/-- The vertex record of `y` is a vertex of the state. -/
theorem LYDCore.memY : (⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- **The petal**: `y` is the end at which the move is made, on the shore `R`. -/
theorem LYDCore.toBL : BLBase st pl true := ⟨dat.toBBBase, dat.memY⟩

include inv dat in
/-- The record of `x` is a cycle of `left⁻¹` of two darts. -/
theorem LYDCore.cycX : IsCycleList st.S.left⁻¹ [st.bbRe₂ pl, pl.e₁] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memX, rfl⟩)

include inv dat in
/-- The record of `y` is a cycle of `left⁻¹` of two darts. -/
theorem LYDCore.cycY : IsCycleList st.S.left⁻¹ [st.bbRe₁ pl, st.bbE₂ pl] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memY, rfl⟩)

include inv dat in
/-- **The white corner of `x` is at `e₁`.** -/
theorem LYDCore.h₂_eq : st.bbH₂ pl = pl.e₁ := by
  have h := (dat.cycX inv).2.2 0 (by simp)
  show st.S.left⁻¹ (st.bbRe₂ pl) = pl.e₁
  simpa using h

include inv dat in
/-- **The root of `x` is the corner `P_x`.** -/
theorem LYDCore.rx_eq : st.bbRx pl = st.bbRe₂ pl := by
  have h := (dat.cycX inv).2.2 1 (by simp)
  show st.S.left⁻¹ (st.bbH₂ pl) = _
  rw [dat.h₂_eq inv]
  simpa using h

include inv dat in
/-- **The white corner of `y` is at `e₂`.** -/
theorem LYDCore.h₁_eq : st.bbH₁ pl = st.bbE₂ pl := by
  have h := (dat.cycY inv).2.2 0 (by simp)
  show st.S.left⁻¹ (st.bbRe₁ pl) = st.bbE₂ pl
  simpa using h

include inv dat in
/-- **The root of `y` is the corner `Q_y`.** -/
theorem LYDCore.ry_eq : st.bbRy pl = st.bbRe₁ pl := by
  have h := (dat.cycY inv).2.2 1 (by simp)
  show st.S.left⁻¹ (st.bbH₁ pl) = _
  rw [dat.h₁_eq inv]
  simpa using h

include inv dat in
/-- The tree of `x` reads its white corner at `e₁`. -/
theorem LYDCore.itemsX : pl.Tx.items = st.seg pl.e₁ := by
  rw [inv.items _ dat.memX]
  simp [OState.cornerItems, dat.white_e₁ inv]

include inv dat in
/-- The tree of `y` reads its white corner at `e₂`. -/
theorem LYDCore.itemsY : pl.Ty.items = st.seg (st.bbE₂ pl) := by
  rw [inv.items _ dat.memY]
  simp [OState.cornerItems, dat.white_e₂ inv]

variable {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hK in
/-- The record of `x` after the move vanishes. -/
theorem LYDCore.pullTo_x : (st.bbX' pl Kt).pullTo K.flag = none := by
  have out₁ : ∀ e, K.flag e ≠ pl.e₁ := fun e h => ((hK _).mp ⟨e, h⟩).1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.2 rfl
  have e : pullList K.flag ((st.bbX' pl Kt).root :: (st.bbX' pl Kt).ds) = [] := by
    show pullList K.flag (st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl])) = []
    rw [dat.rx_eq inv, dat.dsX, dat.h₂_eq inv, List.nil_append, pullList_cons_out _ out₂, pullList_cons_out _ out₁]
    rfl
  unfold VRec.pullTo
  rw [e]

include inv dat hK in
/-- The record of `y` after the move vanishes. -/
theorem LYDCore.pullTo_y : (st.bbY' pl Kt).pullTo K.flag = none := by
  have out₁ : ∀ e, K.flag e ≠ st.bbE₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbRe₁ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.1 rfl
  have e : pullList K.flag ((st.bbY' pl Kt).root :: (st.bbY' pl Kt).ds) = [] := by
    show pullList K.flag (st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl])) = []
    rw [dat.ry_eq inv, dat.dsY, dat.h₁_eq inv, List.nil_append, pullList_cons_out _ out₂, pullList_cons_out _ out₁]
    rfl
  unfold VRec.pullTo
  rw [e]

include inv dat hK in
/-- **The records after the move at the original addresses** are the other records: neither end survives. -/
theorem LYDCore.frameD_verts {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts = pl.restV := by
  show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
    (fun v => (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D)) = _
  rw [List.filterMap_cons_none (dat.pullTo_x inv hK), List.filterMap_cons_none (dat.pullTo_y inv hK)]
  exact filterMap_pullTo_back _ _ fun v hv x hx => dat.toEnds.surv_rest inv hK hv hx

end Parts

/-! ### The records after the move -/

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat hK in
/-- **A record after the move**, read at the original addresses, is an other record. -/
theorem LYDCore.lyd_vert_cases {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈ pl.restV := by
  have hv' : (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈
      (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts := List.mem_map_of_mem hv
  rwa [dat.frameD_verts inv hK] at hv'

include inv dat hK in
/-- **The contours of the trees after the move read the corners after the move.** -/
theorem LYDCore.lyd_items : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    v.tree.items = (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten := by
  intro v hv
  have hds : (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten =
      ((v.ds.map K.flag).map (st.bbCornerItems pl Kt)).flatten := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => OState.bbNext_cornerItems e
  rw [hds]
  exact dat.toEnds.items_rest inv (dat.lyd_vert_cases inv hK hv)

include inv dat hK in
/-- **The trees after the move are well formed**, read the letters of their legs and have listed decoders. -/
theorem LYDCore.lyd_tree_ok : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    v.tree.WF (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) letters ∧
    v.tree.word (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) =
      (st.bbNextG pl Kt K ws ps om).legWord v.tree.legs ∧
    v.tree.DecsIn (decs ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) := by
  intro v hv
  have hs : (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) := K.shore v.root
  have hl : (st.bbNextG pl Kt K ws ps om).legWord = st.legWord := rfl
  rw [hs, hl]
  exact inv.tree_ok _ (dat.toEnds.memRest (dat.lyd_vert_cases inv hK hv))

include inv dat hK in
/-- The trees after the move, read at the original addresses, are the other trees. -/
theorem LYDCore.lyd_trees {β : Type} (g : CTree → List β) :
    (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) = pl.restV.flatMap fun v => g v.tree := by
  have e : (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts.flatMap (fun v => g v.tree) =
      (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) := by
    show ((st.bbNextG pl Kt K ws ps om).verts.map fun v => (⟨K.flag v.root, v.ds.map K.flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, dat.frameD_verts inv hK]

include inv dat hK in
/-- **The leaves of the trees after the move are distinct**: they are old leaves. -/
theorem LYDCore.lyd_leaves_nodup :
    ((st.bbNextG pl Kt K ws ps om).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.lyd_trees inv hK CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  simp only [List.flatMap_cons] at h
  exact ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).nodup h

include inv dat hK in
/-- The trees after the move carrying a mark lie on the shore `L`. -/
theorem LYDCore.lyd_marks_left : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.bbNextG pl Kt K ws ps om).C.shore v.root = false := by
  intro v hv hm
  rw [show (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) from K.shore v.root]
  exact inv.marks_left _ (dat.toEnds.memRest (dat.lyd_vert_cases inv hK hv)) hm

include inv dat hK in
/-- **The vertex records after the move** are the records of the cut, rooted at their first darts. -/
theorem LYDCore.lyd_verts_eq :
    (st.bbDataG pl Kt K ws ps om).verts.map (fun v => (v.root, v.ds)) =
      K.rootVerts (restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  have out₁ : ∀ e, K.flag e ≠ pl.e₁ := fun e h => ((hK _).mp ⟨e, h⟩).1 rfl
  have out₂ : ∀ e, K.flag e ≠ st.bbE₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.1 rfl
  have out₃ : ∀ e, K.flag e ≠ st.bbRe₁ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.1 rfl
  have out₄ : ∀ e, K.flag e ≠ st.bbRe₂ pl := fun e h => ((hK _).mp ⟨e, h⟩).2.2.2 rfl
  have nx : nonemptyPull K.flag (st.bbRe₂ pl :: [pl.e₁]) = [] := by
    have e : pullList K.flag (st.bbRe₂ pl :: [pl.e₁]) = [] := by
      rw [pullList_cons_out _ out₄, pullList_cons_out _ out₁]
      rfl
    unfold nonemptyPull
    rw [ite_eq_left e]
  have ny : nonemptyPull K.flag (st.bbRe₁ pl :: [st.bbE₂ pl]) = [] := by
    have e : pullList K.flag (st.bbRe₁ pl :: [st.bbE₂ pl]) = [] := by
      rw [pullList_cons_out _ out₃, pullList_cons_out _ out₂]
      rfl
    unfold nonemptyPull
    rw [ite_eq_left e]
  have lists : restrictLists K.flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      pl.restV.map fun v => pullList K.flag (v.root :: v.ds) := by
    rw [restrictLists, vertLists, List.map_map, dat.verts, List.map_cons, List.map_cons, List.flatMap_cons,
      List.flatMap_cons]
    simp only [Function.comp_apply]
    rw [nx, ny, List.nil_append, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map]
    · rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      obtain ⟨e, he⟩ := dat.toEnds.surv_rest inv hK hv List.mem_cons_self
      exact pullList_ne_nil_of_mem K.flag List.mem_cons_self he
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · show ((st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV).filterMap (VRec.pullTo K.flag)).map
      (fun v => (v.root, v.ds)) = _
    rw [List.filterMap_cons_none (dat.pullTo_x inv hK), List.filterMap_cons_none (dat.pullTo_y inv hK)]
    simp only [List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList K.flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black (K.flag r) = true := by
      obtain ⟨e, he⟩ := dat.toEnds.surv_rest inv hK hv List.mem_cons_self
      rw [← he, pullList_cons_image] at hl'
      obtain ⟨rfl, -⟩ := List.cons.inj hl'
      rw [he]
      exact inv.root_black (dat.toEnds.memRest hv)
    show (!K.colouring.faceColour r) = true
    rw [K.faceColour r, st.root_colour head]
    rfl

include inv dat hK in
/-- **A record after the move carries a mark** exactly when one of its darts is an old marked dart. -/
theorem LYDCore.lyd_marked_rec {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP (K.flag f) := by
  refine inv.marked_rec_of K.flag (dat.toEnds.memRest (dat.lyd_vert_cases inv hK hv)) (fun f hf => ?_) Iff.rfl
  rcases List.mem_cons.mp hf with h' | h'
  · rw [h']
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h')

end Next

/-! ### The face `W` and the mark of `x` -/

section Face

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)

/-- `W` holds the mate of the dart of `y` in the bigon. -/
theorem OState.lyd_memU (st : OState D) (pl : BBPlan D) :
    st.S.right (st.blU pl true) ∈ [st.bbRe₂ pl, st.bbRe₁ pl] := List.mem_cons_self

/-- `W` holds the corner of `y`. -/
theorem OState.lyd_memR (st : OState D) (pl : BBPlan D) : st.blR pl true ∈ [st.bbRe₂ pl, st.bbRe₁ pl] :=
  List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- `W` is an outer face. -/
theorem LYDCore.memW : [st.bbRe₂ pl, st.bbRe₁ pl] ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
  List.mem_append_right _ (mem_facePieces dat.piece)

/-- **The reading of `W`**: the fringes of `e₁`, the white corner of `y`, the fringes of `e₂` and the white corner of
`x`. -/
theorem OState.lyd_reading_W (st : OState D) (pl : BBPlan D) :
    st.deco.reading [st.bbRe₂ pl, st.bbRe₁ pl] =
      (st.deco.fringeLegs pl.e₁).map Sum.inl ++ st.seg (st.bbE₂ pl) ++
        (st.deco.fringeLegs (st.bbE₂ pl)).map Sum.inl ++ st.seg pl.e₁ := by
  have r₁ : st.S.right (st.bbRe₁ pl) = pl.e₁ := st.C.pairInvolutive _
  have r₂ : st.S.right (st.bbRe₂ pl) = st.bbE₂ pl := st.C.pairInvolutive _
  show st.deco.chain (st.bbRe₁ pl) [st.bbRe₂ pl, st.bbRe₁ pl] = _
  simp only [Deco.chain, Deco.entry, List.nil_append]
  show (st.deco.fringeLegs (st.S.right (st.bbRe₁ pl))).map Sum.inl ++ st.seg (st.S.right (st.bbRe₂ pl)) ++
    ((st.deco.fringeLegs (st.S.right (st.bbRe₂ pl))).map Sum.inl ++ st.seg (st.S.right (st.bbRe₁ pl))) = _
  rw [r₁, r₂]
  simp only [List.append_assoc]

include inv dat in
/-- **`W` reads its marks in the white corner of `x`**: the fringes and the white corner of `y` hold legs only. -/
theorem LYDCore.marks_W (hm : ¬ st.markedP (st.blU pl true)) {k : ℕ}
    (hk : Sum.inr k ∈ st.deco.pieceReading (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) : Sum.inr k ∈ st.seg pl.e₁ := by
  have hy : st.seg (st.bbE₂ pl) = (itemLegs (st.seg (st.bbE₂ pl))).map Sum.inl := dat.toBL.seg_u_legs inv hm
  change Sum.inr k ∈ st.deco.reading [st.bbRe₂ pl, st.bbRe₁ pl] at hk
  rw [st.lyd_reading_W pl, hy] at hk
  simp only [List.mem_append] at hk
  rcases hk with ((h | h) | h) | h
  · exact absurd h (inr_not_mem_map_inl _ _)
  · exact absurd h (inr_not_mem_map_inl _ _)
  · exact absurd h (inr_not_mem_map_inl _ _)
  · exact h

include inv dat in
/-- **`x` carries a mark** in its white corner: `W` reads a mark. -/
theorem LYDCore.x_marked (hm : ¬ st.markedP (st.blU pl true)) :
    Sum.inr markOne ∈ st.seg pl.e₁ ∨ Sum.inr markTwo ∈ st.seg pl.e₁ := by
  rcases inv.pieces_shape with ⟨P, h, h₁, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hp := dat.piece
    rw [h, List.mem_singleton] at hp
    exact .inl (dat.marks_W inv hm (by rw [hp]; exact h₁))
  · have hp := dat.piece
    rw [h] at hp
    rcases List.mem_cons.mp hp with e | e
    · exact .inl (dat.marks_W inv hm (by rw [e]; exact h₁))
    · rw [List.mem_singleton] at e
      exact .inr (dat.marks_W inv hm (by rw [e]; exact h₂))

include inv dat in
/-- The white corner of `x` reads its mark. -/
theorem LYDCore.mark_mem (hm : ¬ st.markedP (st.blU pl true)) : Sum.inr (st.bdMark pl) ∈ st.seg pl.e₁ := by
  unfold OState.bdMark OState.bdFirst
  split_ifs with h
  · exact of_decide_eq_true h
  · rcases dat.x_marked inv hm with h' | h'
    · exact absurd (decide_eq_true h') h
    · exact h'

include inv dat in
/-- **`W` reads every leaf name once**, so does the white corner of `x`. -/
theorem LYDCore.rights_x_nodup : (itemRights (st.seg pl.e₁)).Nodup := by
  obtain ⟨cyc, col⟩ := inv.white_face dat.memW
  have h := inv.reading_rights_nodup cyc col
  rw [st.lyd_reading_W pl, itemRights_append] at h
  exact (List.nodup_append.mp h).2.1

include inv dat in
/-- The white corner of `x` reads marks only, besides legs. -/
theorem LYDCore.rights_x_marks {k : ℕ} (hk : Sum.inr k ∈ st.seg pl.e₁) : k = markOne ∨ k = markTwo := by
  rcases inv.seg_items _ (dat.white_e₁ inv) _ hk with ⟨n, hn⟩ | hn | hn
  · cases hn
  · exact .inl (Sum.inr.inj hn)
  · exact .inr (Sum.inr.inj hn)

include inv dat in
/-- **The leaves of `x`**: its mark among them, distinct, none of them a corner name of the bigon. -/
theorem LYDCore.leaves_x (hm : ¬ st.markedP (st.blU pl true)) : st.bdMark pl ∈ pl.Tx.leaves ∧
    pl.Tx.leaves.Nodup ∧ st.cname (st.bbRe₂ pl) ∉ pl.Tx.leaves ∧ st.cname (st.bbRe₁ pl) ∉ pl.Tx.leaves := by
  have hl : pl.Tx.leaves = itemRights (st.seg pl.e₁) := by
    rw [CTree.leaves_eq_items, dat.itemsX inv]
    rfl
  have notName : ∀ {z : D}, st.black z = true → st.cname z ∉ pl.Tx.leaves := fun {z} hz h => by
    rw [hl] at h
    rcases dat.rights_x_marks inv (mem_itemRights.mp h) with e | e
    · exact (inv.cname_mark z hz).1 e
    · exact (inv.cname_mark z hz).2 e
  refine ⟨by rw [hl]; exact mem_itemRights.mpr (dat.mark_mem inv hm), by rw [hl]; exact dat.rights_x_nodup inv,
    notName (dat.black_re₂ inv), notName (dat.black_re₁ inv)⟩

end Face

/-! ### The detached tree -/

section Detach

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)

include inv dat in
/-- **The white corner of `x` around its mark**, which it reads once. -/
theorem LYDCore.seg_x_split (hm : ¬ st.markedP (st.blU pl true)) :
    ∃ P Q, st.seg pl.e₁ = P ++ Sum.inr (st.bdMark pl) :: Q ∧ Sum.inr (st.bdMark pl) ∉ P ∧
      Sum.inr (st.bdMark pl) ∉ Q := by
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (dat.mark_mem inv hm)
  have nd := dat.rights_x_nodup inv
  rw [hPQ, itemRights_append] at nd
  simp only [itemRights, List.filterMap_cons, Sum.getRight?_inr] at nd
  obtain ⟨-, nd₂, apart⟩ := List.nodup_append.mp nd
  exact ⟨P, Q, hPQ, fun h => apart _ (mem_itemRights.mpr h) _ List.mem_cons_self rfl,
    fun h => (List.nodup_cons.mp nd₂).1 (mem_itemRights.mpr h)⟩

include inv dat in
/-- **The contour of the detached tree**: the white corner of `x` from its mark around to the mark, the graft at `P_x`
read at the old root. -/
theorem LYDCore.bdTree_items (hm : ¬ st.markedP (st.blU pl true)) {P Q : List Item}
    (hPQ : st.seg pl.e₁ = P ++ Sum.inr (st.bdMark pl) :: Q) :
    (st.bdTree pl Kt).items = Q ++ (st.bbXg pl Kt).items ++ P := by
  obtain ⟨-, hnd, hnx, -⟩ := dat.leaves_x inv hm
  exact CTree.items_detach (by rw [dat.itemsX inv, hPQ]) hnd hnx

include inv dat in
/-- **The detached tree reads from its mark what `W` reads with the block of the closed tree of `y` replaced by the new
legs of the graft at `P_x`.** -/
theorem LYDCore.bdTree_reading (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    afterMark ((st.bdTree pl Kt).items ++ [Sum.inr (st.bdMark pl)]) (st.bdMark pl) =
      afterMark ((st.deco.fringeLegs pl.e₁).map Sum.inl ++ (pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl ++
        st.seg pl.e₁) (st.bdMark pl) := by
  obtain ⟨P, Q, hPQ, nP, nQ⟩ := dat.seg_x_split inv hm
  have hg : (st.bbXg pl Kt).items = ((st.deco.fringeLegs pl.e₁) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl := by
    rw [CTree.items_eq_of_leaves (inv.bb_graft_leaves (pl := pl) (Kt := Kt)).1, fresh.xg_legs]
    rfl
  have nT : Sum.inr (st.bdMark pl) ∉ (st.bdTree pl Kt).items := fun h' => by
    rw [dat.bdTree_items inv hm hPQ, hg] at h'
    simp only [List.mem_append] at h'
    rcases h' with (h' | h') | h'
    · exact nQ h'
    · exact inr_not_mem_map_inl _ _ h'
    · exact nP h'
  rw [afterMark_split (B := []) nT, List.nil_append, dat.bdTree_items inv hm hPQ, hg, hPQ]
  have e : (st.deco.fringeLegs pl.e₁).map Sum.inl ++ (pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl ++
      (P ++ Sum.inr (st.bdMark pl) :: Q) =
      ((st.deco.fringeLegs pl.e₁ ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ P) ++
        Sum.inr (st.bdMark pl) :: Q := by
    simp only [List.map_append, List.append_assoc]
    rfl
  have notIn : Sum.inr (st.bdMark pl) ∉ (st.deco.fringeLegs pl.e₁ ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ P :=
    fun h => (List.mem_append.mp h).elim (inr_not_mem_map_inl _ _) nP
  rw [e, afterMark_split notIn]
  simp only [List.append_assoc]

end Detach

end SymPlGH.Decision.Even.Open
