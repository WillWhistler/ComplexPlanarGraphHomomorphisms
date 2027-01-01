module

public import SymPlGH.Decision.Even.Open.StateMergeInv

/-!
# The trees and the legs after the merge of a white bigon

Theorems 14.10 and 42.1, on the open state: after the merge (`OState.mgNext`) the
root tree of `x` is its root strip above the other children of its COPY node, rooted at the deleted `P`; it reads the
corners of `x` after the deleted `P`, and the corner beyond the stem reads the first side of the root strip where it
read the second sides of the stack (`MergeData.mg_items`). The tree of `y` loses the deleted `Q`. The trees stay well
formed and read their letters (`MergeData.mg_tree_ok`), their leaves stay distinct (`MergeData.mg_leaves_nodup`), and
the legs of the trees are the summed legs: the stack leaves with its sides (`MergeData.mg_legs_obj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Trees

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat move in
/-- **The records after the merge**, read at the original addresses. -/
theorem MergeData.mg_vert_cases {v : VRec (move.cut st.C).Dart} (hv : v ∈ (st.mgNext Kt move).verts) :
    ((move.cut st.C).flag v.root = st.mgKz pl ∧ v.ds.map (move.cut st.C).flag = pl.dsX ∧
        v.tree = .strip pl.W pl.a pl.b (.copy pl.Tr)) ∨
      ((move.cut st.C).flag v.root = st.mgKb pl ∧ v.ds.map (move.cut st.C).flag = pl.dsY ∧
        v.tree = .copy pl.Ty) ∨
      ∃ u ∈ pl.restV, (move.cut st.C).flag v.root = u.root ∧ v.ds.map (move.cut st.C).flag = u.ds ∧
        v.tree = u.tree := by
  have h := dat.frameD_verts inv move (Kt := Kt)
  have hv' : (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag, v.tree⟩ : VRec D) ∈
      (st.frameD (move.cut st.C) (st.mgData Kt move)).verts := List.mem_map_of_mem hv
  rw [h] at hv'
  rcases List.mem_cons.mp hv' with e | hv'
  · simp only [VRec.mk.injEq] at e
    exact .inl ⟨e.1, e.2.1, e.2.2⟩
  rcases List.mem_cons.mp hv' with e | hv'
  · simp only [VRec.mk.injEq] at e
    exact .inr (.inl ⟨e.1, e.2.1, e.2.2⟩)
  · exact .inr (.inr ⟨_, hv', rfl, rfl, rfl⟩)

/-- The contents of the corners after the merge, read at the original addresses. -/
def OState.mgCornerItems (st : OState D) (pl : MergePlan D) (x : D) : List Item :=
  if st.black x then [Sum.inr (st.mgCname pl x)] else st.mgSeg pl x

include move in
/-- The corner items after the merge of a white bigon are the planned corner items at the original
    dart. -/
theorem OState.mgNext_cornerItems (e : (move.cut st.C).Dart) :
    (st.mgNext Kt move).cornerItems e = st.mgCornerItems pl ((move.cut st.C).flag e) := by
  rw [OState.mgNext, OState.onCut_cornerItems]
  rfl

/-- Off the deleted corners and the corner beyond the stem, the contents of the corners are kept. -/
theorem OState.mgCornerItems_off (st : OState D) (pl : MergePlan D) {x : D} (h₁ : x ≠ st.mgKz pl)
    (h₂ : x ≠ st.mgKb pl) (h₃ : x ≠ st.mgBeyond pl) : st.mgCornerItems pl x = st.cornerItems x := by
  unfold OState.mgCornerItems OState.cornerItems OState.mgSeg
  rw [st.mgCname_off pl h₁ h₂, Function.update_of_ne h₃]

include inv dat move in
/-- **The trees after the merge read their corners.** -/
theorem MergeData.mg_items : ∀ v ∈ (st.mgNext Kt move).verts,
    v.tree.items = (v.ds.map (st.mgNext Kt move).cornerItems).flatten := by
  intro v hv
  have hmap : v.ds.map (st.mgNext Kt move).cornerItems =
      (v.ds.map (move.cut st.C).flag).map (st.mgCornerItems pl) := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => OState.mgNext_cornerItems move e
  rw [hmap]
  rcases dat.mg_vert_cases inv move hv with ⟨-, hds, htr⟩ | ⟨-, hds, htr⟩ | ⟨u, hu, -, hds, htr⟩
  · -- `x`: the corner beyond the stem reads the first side of the root strip
    obtain ⟨rest, hrest⟩ := dat.dsX_head inv
    obtain ⟨S, hS⟩ := dat.seg_beyond inv
    have hx := (dat.split_x inv).2
    rw [hrest, List.map_cons, List.flatten_cons] at hx
    have hc : st.cornerItems (st.mgBeyond pl) = st.seg (st.mgBeyond pl) := by
      unfold OState.cornerItems
      rw [ite_eq_right (by rw [dat.white_beyond inv]; decide)]
    rw [hc, hS, List.append_assoc] at hx
    have hrestT := List.append_cancel_left hx
    have ndX := (dat.cycX inv).nodup
    rw [hrest] at ndX
    simp only [List.nodup_cons, List.mem_cons, not_or] at ndX
    have off : ∀ y ∈ rest, st.mgCornerItems pl y = st.cornerItems y := fun y hy =>
      st.mgCornerItems_off pl (fun e => ndX.2.2.1.2 (e ▸ hy))
        (fun e => dat.xy_apart inv (z := y) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (by rw [hrest]; exact List.mem_cons_of_mem _ hy))))
          (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun e => ndX.2.2.2.1 (e ▸ hy))
    have hb : st.mgCornerItems pl (st.mgBeyond pl) = pl.a.map Sum.inl ++ S := by
      unfold OState.mgCornerItems OState.mgSeg
      rw [ite_eq_right (by rw [dat.white_beyond inv]; decide), Function.update_self, hS,
        List.drop_left' (by simp)]
    rw [hds, htr, hrest, List.map_cons, List.flatten_cons, hb, List.map_congr_left off, List.append_assoc,
      ← hrestT]
    simp only [CTree.items]
  · -- `y`: the deleted `Q` leaves
    have hy := (dat.split_y inv).2
    have off : ∀ y ∈ pl.dsY, st.mgCornerItems pl y = st.cornerItems y := fun y hy' => by
      have hyY : y ∈ facePerm st.S pl.d :: st.S.right pl.d :: st.mgKb pl :: pl.dsY :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
      have ndY := (dat.cycY inv).nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at ndY
      obtain ⟨rest, hrest⟩ := dat.dsX_head inv
      refine st.mgCornerItems_off pl (fun e => dat.xy_apart inv (z := y) ?_ hyY) (fun e => ndY.2.2.1 (e ▸ hy'))
        (fun e => dat.xy_apart inv (z := y) ?_ hyY)
      · rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [e]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
          rw [hrest]; exact List.mem_cons_self)))
    rw [hds, htr, List.map_congr_left off, ← hy]
    rfl
  · -- the other records are kept
    have huv := dat.memRest hu
    have off : ∀ y ∈ u.ds, st.mgCornerItems pl y = st.cornerItems y := fun y hy => by
      have hr : y ∈ pl.restV.flatMap fun v => v.root :: v.ds := List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ hy⟩
      obtain ⟨rest, hrest⟩ := dat.dsX_head inv
      refine st.mgCornerItems_off pl (fun e => dat.rest_apart inv (List.mem_append_left _ ?_) hr)
        (fun e => dat.rest_apart inv (List.mem_append_right _ ?_) hr) (fun e => dat.rest_apart inv
          (List.mem_append_left _ ?_) hr)
      · rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [e]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
          rw [hrest]; exact List.mem_cons_self)))
    rw [hds, htr, List.map_congr_left off]
    exact inv.items u huv

include inv dat move in
/-- The white corners after the merge hold legs and marks only. -/
theorem MergeData.mg_seg_items : ∀ e, (st.mgNext Kt move).black e = false → ∀ x ∈ (st.mgNext Kt move).seg e,
    (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  rw [OState.mgNext, OState.onCut_black] at he
  change x ∈ st.mgSeg pl ((move.cut st.C).flag e) at hx
  unfold OState.mgSeg at hx
  by_cases hb : (move.cut st.C).flag e = st.mgBeyond pl
  · rw [hb, Function.update_self] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨n, rfl⟩
    · exact inv.seg_items _ (dat.white_beyond inv) x (List.mem_of_mem_drop h)
  · rw [Function.update_of_ne hb] at hx
    exact inv.seg_items _ he x hx

include inv dat in
/-- **The tree of `x` without the stack is well formed and reads its letters.** -/
theorem MergeData.treeX_ok : (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).WF (Kt.strand false) letters ∧
    (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).word (Kt.strand false) =
      st.legWord (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).legs ∧
    (CTree.strip pl.W pl.a pl.b (.copy pl.Tr)).DecsIn (decs false) := by
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memX
  have hnr := (CTree.nodesRead_iff _ _ hwf).mp hword.symm
  change (st.mgX pl).tree.WF (Kt.strand (st.C.shore pl.d)) letters at hwf
  change (st.mgX pl).tree.DecsIn (decs (st.C.shore pl.d)) at hdec
  rw [dat.shoreX] at hwf hdec
  change (st.mgX pl).tree.NodesRead (Kt.strand (st.C.shore pl.d)) st.ltr at hnr
  rw [dat.shoreX] at hnr
  simp only [OState.mgX, CTree.WF, CForest.WF, CTree.NodesRead, CForest.NodesRead, CTree.DecsIn,
    CForest.DecsIn] at hwf hnr hdec
  have hTr : pl.Tr.legs.map st.ltr = pl.Tr.word (Kt.strand false) :=
    (CForest.nodesRead_iff st.ltr pl.Tr hwf.2.2.2.2).mpr hnr.2.2.2
  refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.2⟩, ?_, hdec.2⟩
  simp only [CTree.word, CTree.legs, OState.legWord, List.map_append, hnr.1, hnr.2.1, hTr]

include inv dat move in
/-- **The trees after the merge are well formed and read their letters.** -/
theorem MergeData.mg_tree_ok : ∀ v ∈ (st.mgNext Kt move).verts,
    v.tree.WF (Kt.strand ((st.mgNext Kt move).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.mgNext Kt move).C.shore v.root)) = (st.mgNext Kt move).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.mgNext Kt move).C.shore v.root)) := by
  intro v hv
  have hshore : (st.mgNext Kt move).C.shore v.root = st.C.shore ((move.cut st.C).flag v.root) := rfl
  have hlw : (st.mgNext Kt move).legWord = st.legWord := rfl
  rw [hshore, hlw]
  rcases dat.mg_vert_cases inv move hv with ⟨hr, -, htr⟩ | ⟨hr, -, htr⟩ | ⟨u, hu, hr, -, htr⟩
  · rw [hr, htr, dat.shore_x' inv (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact dat.treeX_ok inv
  · rw [hr, htr, dat.shoreY inv (List.mem_cons_of_mem _ List.mem_cons_self)]
    obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memY
    change (st.mgY pl).tree.WF (Kt.strand (st.C.shore (facePerm st.S pl.d))) letters at hwf
    change (st.mgY pl).tree.word (Kt.strand (st.C.shore (facePerm st.S pl.d))) = st.legWord (st.mgY pl).tree.legs
      at hword
    change (st.mgY pl).tree.DecsIn (decs (st.C.shore (facePerm st.S pl.d))) at hdec
    rw [dat.shore_e inv] at hwf hword hdec
    simp only [OState.mgY, CTree.WF, CForest.WF, CTree.word, CForest.word, CTree.legs, CForest.legs,
      CTree.DecsIn, CForest.DecsIn, List.nil_append] at hwf hword hdec
    exact ⟨hwf.2, hword, hdec.2⟩
  · rw [hr, htr]
    exact inv.tree_ok u (dat.memRest hu)

include inv dat move in
/-- The trees after the merge, read at the original addresses, are those of the frame after the merge. -/
theorem MergeData.mg_trees {β : Type} (g : CTree → List β) :
    (st.mgNext Kt move).verts.flatMap (fun v => g v.tree) =
      g (.strip pl.W pl.a pl.b (.copy pl.Tr)) ++ (g (.copy pl.Ty) ++ pl.restV.flatMap fun v => g v.tree) := by
  have h := dat.frameD_verts inv move (Kt := Kt)
  have e : (st.frameD (move.cut st.C) (st.mgData Kt move)).verts.flatMap (fun v => g v.tree) =
      (st.mgNext Kt move).verts.flatMap (fun v => g v.tree) := by
    show ((st.mgNext Kt move).verts.map fun v => (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, h]
  simp only [List.flatMap_cons]

include inv dat move in
/-- **The leaves of the trees after the merge are distinct.** -/
theorem MergeData.mg_leaves_nodup : ((st.mgNext Kt move).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.mg_trees inv move CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  simp only [List.flatMap_cons, OState.mgX, OState.mgY, CTree.leaves, CForest.leaves, leaves_stackOn] at h
  simp only [CTree.leaves]
  refine List.Sublist.nodup ?_ h
  exact List.Sublist.append ((List.sublist_cons_self _ _)) (List.Sublist.append (List.sublist_cons_self _ _)
    (List.Sublist.refl _))

include inv dat move in
/-- The trees after the merge carrying a mark lie on the shore `L`. -/
theorem MergeData.mg_marks_left : ∀ v ∈ (st.mgNext Kt move).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) → (st.mgNext Kt move).C.shore v.root = false := by
  intro v hv hm
  change st.C.shore ((move.cut st.C).flag v.root) = false
  rcases dat.mg_vert_cases inv move hv with ⟨hr, -, -⟩ | ⟨hr, -, htr⟩ | ⟨u, hu, hr, -, htr⟩
  · rw [hr]
    exact dat.shore_x' inv (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [hr, inv.shore_of_mem dat.memY (List.mem_cons_of_mem _ List.mem_cons_self)]
    refine inv.marks_left _ dat.memY ?_
    rw [htr] at hm
    rcases hm with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr (List.mem_cons_of_mem _ h)
  · rw [hr]
    rw [htr] at hm
    exact inv.marks_left u (dat.memRest hu) hm

include inv move in
/-- The fringes after the merge are kept. -/
theorem MergeData.mg_fringe_ok : ∀ e, ∀ f ∈ (st.mgNext Kt move).fringes e, f.2.leaves = [] ∧
    f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = (st.mgNext Kt move).legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf

omit [Fintype D] [DecidableEq D] in
/-- A tree piece of the pulled-back pieces is a tree piece before. -/
theorem mem_pullTo_tree {E : Type} (f : E ↪ D) {m : ℕ} {t : CTree} :
    ∀ {ps : List (Piece D)}, Piece.tree m t ∈ ps.map (Piece.pullTo f) → Piece.tree m t ∈ ps
  | [], h => absurd h List.not_mem_nil
  | P :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases P with
        | face L => simp [Piece.pullTo] at h
        | tree m' t' =>
            simp only [Piece.pullTo, Piece.tree.injEq] at h
            rw [h.1, h.2]
            exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_pullTo_tree f h)

include inv move in
/-- The detached trees after the merge are kept. -/
theorem MergeData.mg_piece_ok : ∀ m t, Piece.tree m t ∈ (st.mgNext Kt move).pieces → (m = markOne ∨ m = markTwo) ∧
    (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
    t.word (Kt.strand false) = (st.mgNext Kt move).legWord t.legs ∧ t.DecsIn (decs false) := fun m t ht =>
  inv.piece_ok m t (mem_pullTo_tree (move.cut st.C).flag ht)

omit [Fintype D] [DecidableEq D] in
/-- Pulling pieces back keeps the tree pieces. -/
theorem treePieces_map_pullTo {E : Type} (f : E ↪ D) : ∀ ps : List (Piece D),
    treePieces (ps.map (Piece.pullTo f)) = treePieces ps
  | [] => rfl
  | .face L :: ps => by simp only [List.map_cons, Piece.pullTo, treePieces, treePieces_map_pullTo f ps]
  | .tree m t :: ps => by simp only [List.map_cons, Piece.pullTo, treePieces, treePieces_map_pullTo f ps]

include inv dat move in
/-- **The legs of the trees after the merge are the summed legs**: the sides of the stack leave. -/
theorem MergeData.mg_legs_obj : (st.mgNext Kt move).objLegs.Perm (st.mgNext Kt move).legs := by
  set M := pl.Fx ++ pl.Fy ++ pl.restB.flatten with hM
  have survM : ∀ x ∈ M, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact dat.surv_hosts inv move h
    · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
      exact dat.surv_rest_faces inv move (.inl hL) hxL
  have hnew : (st.mgNext Kt move).objLegs = (pl.a ++ (pl.Tr.legs ++ pl.b)) ++
      (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs) ++ M.flatMap (fun e => st.deco.fringeLegs e) ++
        (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [dat.mg_trees inv move CTree.legs]
    have hf : (st.mgNext Kt move).blacks.flatten.flatMap (fun e => (st.mgNext Kt move).deco.fringeLegs e) =
        M.flatMap (fun e => st.deco.fringeLegs e) := by
      change (((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList (move.cut st.C).flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs ((move.cut st.C).flag e)) = _
      rw [flatten_map_pullList, List.flatten_cons]
      conv_rhs => rw [← pullList_map_of_surv (move.cut st.C).flag survM]
      rw [List.flatMap_map]
    have hp : (treePieces (st.mgNext Kt move).pieces).flatMap CTree.legs =
        (treePieces st.pieces).flatMap CTree.legs := by
      change (treePieces (st.pieces.map (Piece.pullTo (move.cut st.C).flag))).flatMap CTree.legs = _
      rw [treePieces_map_pullTo]
    rw [hf, hp]
    simp only [CTree.legs]
  have hold : st.objLegs = (pl.a ++ (((stackFirst pl.ps ++ stackSecond pl.ps) ++ pl.Tr.legs) ++ pl.b)) ++
      (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs) ++ M.flatMap (fun e => st.deco.fringeLegs e) ++
        (treePieces st.pieces).flatMap CTree.legs := by
    have hf₁ : st.deco.fringeLegs (st.S.right pl.d) = [] := by
      show (st.fringes (st.S.right pl.d)).flatMap _ = []
      rw [dat.fringe₁]; rfl
    have hf₂ : st.deco.fringeLegs (st.S.right (facePerm st.S pl.d)) = [] := by
      show (st.fringes (st.S.right (facePerm st.S pl.d))).flatMap _ = []
      rw [dat.fringe₂]; rfl
    unfold OState.objLegs
    rw [dat.verts, dat.blacks, hM]
    simp only [List.flatMap_cons, List.flatten_cons, List.flatMap_append, hf₁, hf₂, List.nil_append,
      OState.mgX_legs, OState.mgY, CTree.legs, CForest.legs, List.append_assoc]
  have hperm : st.objLegs.Perm ((stackFirst pl.ps ++ stackSecond pl.ps) ++ (st.mgNext Kt move).objLegs) := by
    rw [hold, hnew]
    exact List.perm_iff_count.mpr fun n => by simp only [List.count_append]; omega
  have nd : ((stackFirst pl.ps ++ stackSecond pl.ps) ++ (st.mgNext Kt move).objLegs).Nodup :=
    hperm.nodup_iff.mp inv.objLegs_nodup
  have hmem : ∀ n, n ∈ (st.mgNext Kt move).legs ↔ n ∈ st.legs ∧ n ∉ stackFirst pl.ps ++ stackSecond pl.ps :=
    fun n => by
      change n ∈ st.legs.filter (fun n => n ∉ stackFirst pl.ps ++ stackSecond pl.ps) ↔ _
      simp only [List.mem_filter, decide_eq_true_eq]
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.mp nd).2.1 (inv.legs_nodup.filter _)).mpr fun n => ?_
  constructor
  · intro h
    exact (hmem n).mpr ⟨inv.legs_obj.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_right _ h)), fun h' =>
      (List.nodup_append.mp nd).2.2 n h' n h rfl⟩
  · intro hn
    obtain ⟨h, h'⟩ := (hmem n).mp hn
    rcases List.mem_append.mp (hperm.mem_iff.mp (inv.legs_obj.mem_iff.mpr h)) with h'' | h''
    · exact absurd h'' h'
    · exact h''

end Trees

end SymPlGH.Decision.Even.Open
