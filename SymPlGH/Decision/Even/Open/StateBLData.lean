module

public import SymPlGH.Decision.Even.Open.StateBLNorm

/-!
# The data of a black leaf petal in the normal form

Lemmas 14.5 and 14.9 and Theorem 42.1: in the normal form for a black leaf petal at the dart
`d` of `u` (on the shore `s`), the records, the bigon and the face `W` of `right d` take the shape the move reads.
The end of degree two is recorded from its corner in the bigon with its dart of the bigon (`StateInv.bl_recX_small`,
`StateInv.bl_recY_small`); `W` is listed from `right d`, then `left d`, first among the inner faces or among the
outer pieces (`StateInv.bl_white_inner`, `StateInv.bl_white_outer`). When the hub has degree two as well, the
component is a digon and `W` is its outer face (`LeafAt.outer_of_hub_small`); then the hub carries a mark, so it lies
on the shore `L` and `u` on `R` (`StateInv.bl_hub_big_of_left`). The three shapes (`BLShapeX`, `BLShapeY`,
`BLShapeYD`) and the face (`BLFace`) are the data of the normal form (`StateInv.bl_normal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### A digon -/

/-- **The white face of a black leaf petal whose hub has degree two is outer**: the component is the digon of the
petal, whose white face is its only white face. -/
theorem LeafAt.outer_of_hub_small {S : PermutationSystem D} {C : S.CheckerboardColouring}
    {outer marked : D → Prop} (data : OpenSelectorData S C outer marked) {d : D}
    (leaf : LeafAt S outer marked d) (black : C.faceColour d = true) (hub : S.left (S.right (S.left d)) = S.right d) :
    outer (S.right d) := by
  obtain ⟨two, -, petal, bounded⟩ := leaf
  let P : D → Prop := fun z => z = d ∨ z = S.left d ∨ z = S.right d ∨ z = S.right (S.left d)
  have inv := C.pairInvolutive
  have back : S.left (S.left d) = d := two.second_to_first
  have invLeft : ∀ z, P (S.left z) ↔ P z := by
    intro z
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl (S.left.injective (h.trans back.symm)))
      · exact Or.inl (S.left.injective h)
      · exact Or.inr (Or.inr (Or.inr (S.left.injective (h.trans hub.symm))))
      · exact Or.inr (Or.inr (Or.inl (S.left.injective (h.trans petal.symm))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl back
      · exact Or.inr (Or.inr (Or.inr petal))
      · exact Or.inr (Or.inr (Or.inl hub))
  have invRight : ∀ z, P (S.right z) ↔ P z := by
    intro z
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl ((inv z).symm.trans (congrArg S.right h))))
      · exact Or.inr (Or.inr (Or.inr ((inv z).symm.trans (congrArg S.right h))))
      · exact Or.inl ((inv z).symm.trans ((congrArg S.right h).trans (inv d)))
      · exact Or.inr (Or.inl ((inv z).symm.trans ((congrArg S.right h).trans (inv (S.left d)))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (inv d)
      · exact Or.inr (Or.inl (inv (S.left d)))
  obtain ⟨e, link, he⟩ := data.outerExists d
  have member : P e := (iff_of_connected_of_invariant invLeft invRight link).mp (Or.inl rfl)
  have faceNext : (facePerm S) (S.right (S.left d)) = d := by
    change S.left (S.right (S.right (S.left d))) = d
    rw [inv, back]
  rcases member with rfl | rfl | rfl | rfl
  · exact absurd he bounded
  · -- the face walk turns `left d` into `right d`
    have h : facePerm S (S.left d) = S.right d := hub
    rw [← h]
    exact (data.outerFace _).mpr he
  · exact he
  · have h := (data.outerFace _).mpr he
    rw [faceNext] at h
    exact absurd h bounded

/-! ### The records of the ends of degree two -/

section Ends

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D} (hb : st.C.faceColour e = true)

include inv hb in
/-- **The record of `x` in the normal form when `x` has degree two**: rooted at `P_x = right (φ e)`, holding `e`
besides. -/
theorem StateInv.bl_recX_small (hB : TwoDartCycle (facePerm st.S) e)
    (deg : st.S.left e = st.S.right (facePerm st.S e)) :
    st.bbVX e = ⟨st.S.right (facePerm st.S e), [e], (st.bbVX e).tree⟩ := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨hv₁, -⟩ := inv.bb_vpicks hb
  have mem : st.bbVX e ∈ (st.bbRerooted e).verts.filter (recordHas e) := by rw [hv₁]; exact List.mem_cons_self
  obtain ⟨memX, hasX⟩ := List.mem_filter.mp mem
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp memX
  have he : e ∈ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at hasX
    simpa [recordHas] using hasX
  have two : st.S.left (st.S.right (facePerm st.S e)) = e := hB.second_to_first
  have le : st.S.left⁻¹ e = st.S.right (facePerm st.S e) := Equiv.Perm.inv_eq_iff_eq.mpr two.symm
  have lr : st.S.left⁻¹ (st.S.right (facePerm st.S e)) = e := Equiv.Perm.inv_eq_iff_eq.mpr deg.symm
  have cycV := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hr : st.S.right (facePerm st.S e) ∈ v.root :: v.ds := by
    have h₁ := cycV.apply_mem he
    rwa [le] at h₁
  have hroots : bbRoots st.S e v = st.S.right (facePerm st.S e) := by
    unfold bbRoots
    rw [ite_eq_left he, lr, le]
  have hroot : (st.bbVX e).root = st.S.right (facePerm st.S e) := by
    rw [← hve, hroots]
    exact VRec.reroot_root st.cname hr
  have cyc := inv₁.records.vertCycle ((st.bbVX e).root, (st.bbVX e).ds) (List.mem_map.mpr ⟨_, memX, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.bbVX e).root :: (st.bbVX e).ds) at cyc
  rw [hroot] at cyc
  have ne : st.S.left⁻¹ (st.S.right (facePerm st.S e)) ≠ st.S.right (facePerm st.S e) := by
    rw [lr]
    intro h
    have c₁ := hb
    rw [h, st.C.colourAcrossEdge, st.C.colourAtFace, hb] at c₁
    exact absurd c₁ (by decide)
  have hds : (st.bbVX e).ds = [e] := by
    have := cyc.eq_pair (by rw [lr, le]) ne
    rwa [lr] at this
  have eta : st.bbVX e = ⟨(st.bbVX e).root, (st.bbVX e).ds, (st.bbVX e).tree⟩ := rfl
  rw [hroot, hds] at eta
  exact eta

include inv hb in
/-- **The record of `y` in the normal form when `y` has degree two**: rooted at `Q_y = right e`, holding `φ e`
besides. -/
theorem StateInv.bl_recY_small (deg : st.S.left (facePerm st.S e) = st.S.right e) :
    st.bbVY e = ⟨st.S.right e, [facePerm st.S e], (st.bbVY e).tree⟩ := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨-, hv₂⟩ := inv.bb_vpicks hb
  have mem : st.bbVY e ∈ (st.bbVRest₁ e).filter (recordHas (facePerm st.S e)) := by
    rw [hv₂]; exact List.mem_cons_self
  obtain ⟨mem_r, hasY⟩ := List.mem_filter.mp mem
  obtain ⟨memY, notX⟩ := List.mem_filter.mp mem_r
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp memY
  have he : facePerm st.S e ∈ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at hasY
    simpa [recordHas] using hasY
  have hne : e ∉ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at notX
    simpa [recordHas] using notX
  have le : st.S.left⁻¹ (facePerm st.S e) = st.S.right e := Equiv.Perm.inv_eq_iff_eq.mpr rfl
  have lr : st.S.left⁻¹ (st.S.right e) = facePerm st.S e := Equiv.Perm.inv_eq_iff_eq.mpr deg.symm
  have cycV := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hr : st.S.right e ∈ v.root :: v.ds := by
    have h₁ := cycV.apply_mem he
    rwa [le] at h₁
  have hroots : bbRoots st.S e v = st.S.right e := by
    unfold bbRoots
    rw [ite_eq_right hne, ite_eq_left he, lr, le]
  have hroot : (st.bbVY e).root = st.S.right e := by
    rw [← hve, hroots]
    exact VRec.reroot_root st.cname hr
  have cyc := inv₁.records.vertCycle ((st.bbVY e).root, (st.bbVY e).ds) (List.mem_map.mpr ⟨_, memY, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.bbVY e).root :: (st.bbVY e).ds) at cyc
  rw [hroot] at cyc
  have ne : st.S.left⁻¹ (st.S.right e) ≠ st.S.right e := by
    rw [lr]
    intro h
    have c₁ : st.C.faceColour (facePerm st.S e) = true := by rw [st.C.colourAtFace]; exact hb
    rw [h, st.C.colourAcrossEdge, hb] at c₁
    exact absurd c₁ (by decide)
  have hds : (st.bbVY e).ds = [facePerm st.S e] := by
    have := cyc.eq_pair (by rw [lr, le]) ne
    rwa [lr] at this
  have eta : st.bbVY e = ⟨(st.bbVY e).root, (st.bbVY e).ds, (st.bbVY e).tree⟩ := rfl
  rw [hroot, hds] at eta
  exact eta

end Ends

/-! ### Marks in white corners -/

section Marks

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **A white corner reading a mark** lies at a marked vertex of the shore `L`. -/
theorem StateInv.seg_mark {x : D} (hx : st.black x = false) {m : ℕ} (hm : m = markOne ∨ m = markTwo)
    (h : Sum.inr m ∈ st.seg x) : st.markedP x ∧ st.C.shore x = false := by
  obtain ⟨v, hv, hxv⟩ := inv.record_exists x
  have hxv' : x ∈ v.root :: v.ds := by simpa [recordHas] using hxv
  have hds : x ∈ v.ds := by
    rcases List.mem_cons.mp hxv' with e | e
    · have hb := inv.root_black hv
      rw [← e, hx] at hb
      exact absurd hb (by decide)
    · exact e
  have hit : Sum.inr m ∈ v.tree.items := by
    rw [inv.items v hv]
    refine List.mem_flatten.mpr ⟨st.cornerItems x, List.mem_map_of_mem hds, ?_⟩
    simp only [OState.cornerItems, hx, Bool.false_eq_true, ↓reduceIte]
    exact h
  have hmark : Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items := by
    rcases hm with rfl | rfl
    · exact .inl hit
    · exact .inr hit
  refine ⟨⟨v, hv, .inr hds, hmark⟩, ?_⟩
  rw [inv.shore_of_mem hv hds]
  exact inv.marks_left v hv hmark

end Marks

/-! ### The face `W` in the normal form -/

section Face

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}

/-- The face walk turns `right d` into `left d`. -/
theorem OState.bl_phi_right (st : OState D) (d : D) : facePerm st.S (st.S.right d) = st.S.left d := by
  show st.S.left (st.S.right (st.S.right d)) = st.S.left d
  rw [st.C.pairInvolutive]

/-- `left d` is not `right d`: they lie at different vertices. -/
theorem OState.left_ne_right (st : OState D) (d : D) : st.S.left d ≠ st.S.right d := fun h =>
  st.C.mate_at_differentVertex d ⟨1, by simpa using h⟩

include inv in
/-- The rotated inner white faces of the normal form are distinct. -/
theorem StateInv.blWs_nodup (s : Bool) : (st.blWs d s).Nodup := by
  have flat : (st.whites.map (·.ds)).flatten.Nodup := inv.face_parts.1
  have lists : (st.whites.map (·.ds)).Nodup := nodup_of_flatten_nodup flat fun L hL => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hL
    exact (inv.records.whiteCycle _ (List.mem_map.mpr ⟨u, hu, rfl⟩)).1.ne_nil
  have nd₀ : st.whites.Nodup := List.Nodup.of_map _ lists
  refine List.Nodup.map_on (fun w₀ hw₀ w₀' hw₀' heq => ?_) nd₀
  obtain ⟨x, hx⟩ :=
    List.exists_mem_of_ne_nil _ (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1.ne_nil
  have hx' : x ∈ (w₀.rotate st.deco (blTurn (st.S.right d) w₀.ds)).ds :=
    (WRec.rotate_ds_perm _ w₀ _).mem_iff.mpr hx
  have heq' : w₀.rotate st.deco (blTurn (st.S.right d) w₀.ds) = w₀'.rotate st.deco (blTurn (st.S.right d) w₀'.ds) :=
    heq
  rw [heq'] at hx'
  exact inv.white_unique w₀ hw₀ w₀' hw₀' hx ((WRec.rotate_ds_perm _ w₀' _).mem_iff.mp hx')

include inv in
/-- Two rotated inner white faces holding one dart are equal. -/
theorem StateInv.blWs_unique (s : Bool) {x : D} : ∀ w ∈ st.blWs d s, ∀ w' ∈ st.blWs d s,
    listHas x w.ds = true → listHas x w'.ds = true → w = w' := by
  intro w hw w' hw' hx hx'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  obtain ⟨w₀', hw₀', rfl⟩ := List.mem_map.mp hw'
  have h₁ : x ∈ w₀.ds := (WRec.rotate_ds_perm _ w₀ _).mem_iff.mp (by simpa [listHas] using hx)
  have h₂ : x ∈ w₀'.ds := (WRec.rotate_ds_perm _ w₀' _).mem_iff.mp (by simpa [listHas] using hx')
  rw [inv.white_unique w₀ hw₀ w₀' hw₀' h₁ h₂]

omit [Fintype D] in
/-- A face list holding `a` and listed from it by `blTurn` reads `a`, then the next dart. -/
theorem blTurn_list {p : Equiv.Perm D} {L : List D} {a : D} (cyc : IsCycleList p L) (ha : a ∈ L) (moved : p a ≠ a) :
    L.drop (blTurn a L) ++ L.take (blTurn a L) = a :: p a :: (cutAt a L).tail := by
  have hk : blTurn a L = L.idxOf a := by unfold blTurn; rw [ite_eq_left ha]
  rw [hk, ← List.rotate_eq_drop_append_take (List.idxOf_lt_length_of_mem ha).le, rotate_idxOf_eq ha]
  congr 1
  exact cyc.cutAt_eq_cons ha moved

variable (move : LeafAt st.S st.OuterP st.markedP d) (hb : st.C.faceColour d = true)

include inv hb in
/-- **`W` inner in the normal form**: first among the inner white faces, listed from `right d`, then `left d`. -/
theorem StateInv.bl_white_inner (hout : ¬ st.OuterP (st.S.right d)) (s : Bool) :
    ∃ L₀ R restW, (st.blNorm d s).whites = ⟨st.S.right d :: st.S.left d :: L₀, R⟩ :: restW := by
  have white : st.C.faceColour (st.S.right d) = false := by rw [st.C.colourAcrossEdge, hb]; rfl
  obtain ⟨w₀, hw₀, hx₀⟩ := inv.bb_white_face white hout
  set W := w₀.rotate st.deco (blTurn (st.S.right d) w₀.ds) with hW
  have rot : W ∈ st.blWs d s := List.mem_map.mpr ⟨w₀, hw₀, rfl⟩
  have hasRot : listHas (st.S.right d) W.ds = true := by
    simp only [listHas, decide_eq_true_eq]
    exact (WRec.rotate_ds_perm _ w₀ _).mem_iff.mpr hx₀
  obtain ⟨hf, hmem, hhas⟩ := pick_spec OState.bbWDflt (inv.blWs_nodup s) ⟨_, rot, hasRot⟩
    fun v hv w hw => inv.blWs_unique s v hv w hw
  have hp : pick (st.blWs d s) (fun w => listHas (st.S.right d) w.ds) OState.bbWDflt = W :=
    inv.blWs_unique s _ hmem _ rot hhas hasRot
  have cycW := (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1
  have moved : facePerm st.S (st.S.right d) ≠ st.S.right d := by
    rw [st.bl_phi_right]; exact st.left_ne_right d
  have hds : W.ds = st.S.right d :: st.S.left d :: (cutAt (st.S.right d) w₀.ds).tail := by
    show w₀.ds.drop (blTurn (st.S.right d) w₀.ds) ++ w₀.ds.take (blTurn (st.S.right d) w₀.ds) = _
    rw [blTurn_list cycW hx₀ moved, st.bl_phi_right]
  refine ⟨(cutAt (st.S.right d) w₀.ds).tail, W.R, (st.blWs d s).filter fun w => !listHas (st.S.right d) w.ds, ?_⟩
  show (st.blWs d s).filter (fun w => listHas (st.S.right d) w.ds) ++
    (st.blWs d s).filter (fun w => !listHas (st.S.right d) w.ds) = _
  rw [hf, hp, List.singleton_append, ← hds]

include inv in
/-- **`W` outer in the normal form**: an outer piece listed from `right d`, then `left d`. -/
theorem StateInv.bl_white_outer (hout : st.OuterP (st.S.right d)) (s : Bool) :
    ∃ L₀, Piece.face (st.S.right d :: st.S.left d :: L₀) ∈ (st.blNorm d s).pieces := by
  obtain ⟨L, hL, hxL⟩ := hout
  have hP : Piece.face L ∈ st.pieces := face_mem_of_mem_facePieces hL
  have cycL := (inv.records.outerCycle L hL).1
  have moved : facePerm st.S (st.S.right d) ≠ st.S.right d := by
    rw [st.bl_phi_right]; exact st.left_ne_right d
  refine ⟨(cutAt (st.S.right d) L).tail, ?_⟩
  show Piece.face _ ∈ st.pieces.map (Piece.rotateBy (blTurn (st.S.right d)))
  refine List.mem_map.mpr ⟨Piece.face L, hP, ?_⟩
  show Piece.face (L.drop (blTurn (st.S.right d) L) ++ L.take (blTurn (st.S.right d) L)) = _
  rw [blTurn_list cycL hxL moved, st.bl_phi_right]

include inv move hb in
/-- **The hub of a black leaf petal with `u` on the shore `L` has degree at least four**: otherwise the component is
the digon of the petal, its white face is outer and reads a mark, but `u` carries none and the hub lies on `R`. -/
theorem StateInv.bl_hub_big_of_left (hs : st.C.shore d = false) :
    st.S.left (st.S.right (st.S.left d)) ≠ st.S.right d := by
  intro hub
  obtain ⟨L, hL, hxL⟩ := LeafAt.outer_of_hub_small inv.sel move hb hub
  have hP : Piece.face L ∈ st.pieces := face_mem_of_mem_facePieces hL
  have cycL := (inv.records.outerCycle L hL).1
  -- the face of `right d` is the digon face `[right d, left d]`
  have φr : facePerm st.S (st.S.right d) = st.S.left d := st.bl_phi_right d
  have φl : facePerm st.S (st.S.left d) = st.S.right d := hub
  have hL2 : ∀ z ∈ L, z = st.S.right d ∨ z = st.S.left d := by
    intro z hz
    have same := cycL.sameCycle_of_mem hxL hz
    obtain ⟨n, hn⟩ := same.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · rw [h, φr]; exact .inr rfl
        · rw [h, φl]; exact .inl rfl
  have white_d : st.black d = false := by
    unfold OState.black
    rw [st.C.colour_at_next_vertex, hb]
    rfl
  have white_h : st.black (st.S.right (st.S.left d)) = false := by
    unfold OState.black
    rw [hub, st.C.colourAcrossEdge, hb]
    rfl
  have shore_h : st.C.shore (st.S.right (st.S.left d)) = true := by
    rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex, hs]
    rfl
  have noMark : ∀ m, m = markOne ∨ m = markTwo → Sum.inr m ∉ st.deco.reading L := by
    intro m hm hr
    obtain ⟨w, -, w', hw', hx⟩ := Deco.mem_reading hr
    unfold Deco.entry at hx
    rcases List.mem_append.mp hx with h | h
    · exact inr_not_mem_map_inl _ _ h
    · rcases hL2 w' hw' with rfl | rfl
      · have h' : Sum.inr m ∈ st.seg d := by
          have e := st.C.pairInvolutive d
          change Sum.inr m ∈ st.seg (st.S.right (st.S.right d)) at h
          rwa [e] at h
        exact move.2.1 (inv.seg_mark white_d hm h').1
      · have := (inv.seg_mark white_h hm h).2
        rw [shore_h] at this
        exact absurd this (by decide)
  rcases inv.pieces_shape with ⟨P, h, h₁, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · rw [h] at hP
    rw [← List.mem_singleton.mp hP] at h₁
    exact noMark _ (.inl rfl) h₁
  · rw [h] at hP
    rcases List.mem_cons.mp hP with e | e
    · rw [← e] at h₁
      exact noMark _ (.inl rfl) h₁
    · rw [← List.mem_singleton.mp e] at h₂
      exact noMark _ (.inr rfl) h₂

end Face

/-! ### The shapes of the normal form -/

/-- **The records of a black leaf petal at `u = x`** (`u` on the shore `L`): `x` of degree two, recorded from `P_x` with
`e₁`, then the hub `y` of degree at least four, recorded from the black corner after `h₁` and listing the bigon last. -/
def BLShapeX (st : OState D) (pl : BBPlan D) : Prop :=
  st.verts = ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ ::
    ⟨st.bbRy pl, pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl], pl.Ty⟩ :: pl.restV ∧ pl.dsX = []

/-- **The records of a black leaf petal at `u = y`** (`u` on the shore `R`): the hub `x` of degree at least four,
recorded from the black corner after `h₂` and listing the bigon last, then `y` of degree two, recorded from `Q_y` with
`e₂`. -/
def BLShapeY (st : OState D) (pl : BBPlan D) : Prop :=
  st.verts = ⟨st.bbRx pl, pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl], pl.Tx⟩ ::
    ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :: pl.restV ∧ pl.dsY = []

/-- **The records of a black leaf petal whose two ends have degree two**: `x` recorded from `P_x` with `e₁`, then `y`
recorded from `Q_y` with `e₂`. -/
def BLShapeYD (st : OState D) (pl : BBPlan D) : Prop :=
  st.verts = ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ :: ⟨st.bbRe₁ pl, [st.bbE₂ pl], pl.Ty⟩ :: pl.restV ∧ pl.dsX = [] ∧
    pl.dsY = []

/-- **The face `W` of a black leaf petal**, listed from the mate of the dart of `u` in the bigon, then the corner of
`u`, then its run `w₁ :: L₁`: first among the inner white faces with the map `R₁`, or an outer face. -/
def BLFace (st : OState D) (pl : BBPlan D) (s : Bool) : Prop :=
  st.whites = ⟨st.S.right (st.blU pl s) :: st.blR pl s :: pl.w₁ :: pl.L₁, pl.R₁⟩ :: pl.restW ∨
    Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: pl.w₁ :: pl.L₁) ∈ st.pieces

section Normal

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}
  (move : LeafAt st.S st.OuterP st.markedP d) (hb : st.C.faceColour d = true)

include inv move hb in
/-- **The data of a black leaf petal in the normal form** (`OState.blNorm`), `u` on the shore `s` of `d`: a plan of
the black bigon layer from the dart `blE` of the bigon on `L`, in which `d` is the dart of `u`, the bigon is first, and
the records and `W` take one of three shapes: `u = x` with a hub of degree at least four, `u = y` with a hub of
degree at least four, or both ends of degree two with `W` the outer face of their digon. -/
theorem StateInv.bl_normal {s : Bool} (hs : st.C.shore d = s) :
    ∃ pl : BBPlan D, pl.e₁ = blE st.S d s ∧ (st.blNorm d s).blU pl s = d ∧ BBBase (st.blNorm d s) pl ∧
      ((s = false ∧ BLShapeX (st.blNorm d s) pl ∧ BLFace (st.blNorm d s) pl false) ∨
        (s = true ∧ BLShapeY (st.blNorm d s) pl ∧ BLFace (st.blNorm d s) pl true) ∨
        (s = true ∧ BLShapeYD (st.blNorm d s) pl ∧
          Piece.face [(st.blNorm d s).S.right ((st.blNorm d s).blU pl s), (st.blNorm d s).blR pl s] ∈
            (st.blNorm d s).pieces)) := by
  have hb' : st.C.faceColour (blE st.S d s) = true := by rw [move.colour_blE st.C s]; exact hb
  have hB := move.bigon_two st.C s
  have hφe := move.phi_blE st.C s
  have inv' := inv.blNorm hb'
  have invo := st.C.pairInvolutive
  have hsX : st.C.shore (blE st.S d s) = false := by
    cases s
    · exact hs
    · show st.C.shore (st.S.right (st.S.left d)) = false
      rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex, hs]
      rfl
  -- `W` in the normal form: its listing and its cycle
  have hW : ∃ L₀, ((∃ R restW, (st.blNorm d s).whites = ⟨st.S.right d :: st.S.left d :: L₀, R⟩ :: restW) ∨
      Piece.face (st.S.right d :: st.S.left d :: L₀) ∈ (st.blNorm d s).pieces) ∧
      IsCycleList (facePerm st.S) (st.S.right d :: st.S.left d :: L₀) := by
    by_cases hout : st.OuterP (st.S.right d)
    · obtain ⟨L₀, hL₀⟩ := inv.bl_white_outer hout s
      exact ⟨L₀, .inr hL₀, (inv'.records.outerCycle _ (mem_facePieces hL₀)).1⟩
    · obtain ⟨L₀, R, restW, h⟩ := inv.bl_white_inner hb hout s
      refine ⟨L₀, .inl ⟨R, restW, h⟩, (inv'.records.whiteCycle _ ?_).1⟩
      rw [h]
      exact List.mem_cons_self
  obtain ⟨L₀, hWL, cycW⟩ := hW
  -- the run of `W` is empty when the hub has degree two
  have run_nil : L₀ = [] → st.S.left (st.S.right (st.S.left d)) = st.S.right d := fun h => by
    subst h
    have h₁ := cycW.2.2 1 (by simp)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self, List.getElem_cons_succ,
      List.getElem_cons_zero] at h₁
    exact h₁
  have hWL' : ∃ R restW, (st.blNorm d s).whites = ⟨st.S.right d :: st.S.left d :: L₀, R⟩ :: restW ∨
      Piece.face (st.S.right d :: st.S.left d :: L₀) ∈ (st.blNorm d s).pieces := by
    rcases hWL with ⟨R, restW, h⟩ | h
    · exact ⟨R, restW, .inl h⟩
    · exact ⟨fun _ => 0, [], .inr h⟩
  obtain ⟨R, restW, hWf⟩ := hWL'
  have hblacks : (st.blNorm d s).blacks = [blE st.S d s, facePerm st.S (blE st.S d s)] ::
      (st.bbRerooted (blE st.S d s)).blacks.filter fun L => !listHas (blE st.S d s) L :=
    congrArg₂ List.cons (inv.bb_face hb' hB) rfl
  cases s with
  | false =>
    -- `u = x`, the hub `y` of degree at least four
    have hub := inv.bl_hub_big_of_left move hb hs
    cases L₀ with
    | nil => exact absurd (run_nil rfl) hub
    | cons w₁ L₁ =>
      have deg_x : st.S.left (blE st.S d false) = st.S.right (facePerm st.S (blE st.S d false)) := by
        show st.S.left d = st.S.right (facePerm st.S d)
        rw [move.phi_d, invo]
      have deg_y : st.S.left (facePerm st.S (blE st.S d false)) ≠ st.S.right (blE st.S d false) := by
        show st.S.left (facePerm st.S d) ≠ st.S.right d
        rw [move.phi_d]
        exact hub
      have hX := inv.bl_recX_small hb' hB deg_x
      obtain ⟨dsY, hY⟩ := inv.bb_recY hb' deg_y
      refine ⟨{
          e₁ := blE st.S d false, dsX := [], dsY := dsY, Tx := (st.bbVX (blE st.S d false)).tree
          Ty := (st.bbVY (blE st.S d false)).tree, restV := st.bbVRest₂ (blE st.S d false)
          restB := (st.bbRerooted (blE st.S d false)).blacks.filter fun L => !listHas (blE st.S d false) L
          w₁ := w₁, L₁ := L₁, w₂ := w₁, L₂ := L₁, R₁ := R, R₂ := R, restW := restW
          zpx := [], zpy := [], zLx := [], zLy := [] }, rfl, rfl, ⟨hblacks, hsX⟩,
        .inl ⟨rfl, ⟨congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl),
        rfl⟩, ?_⟩⟩
      have hbr : (st.blNorm d false).blR {
          e₁ := blE st.S d false, dsX := [], dsY := dsY, Tx := (st.bbVX (blE st.S d false)).tree
          Ty := (st.bbVY (blE st.S d false)).tree, restV := st.bbVRest₂ (blE st.S d false)
          restB := (st.bbRerooted (blE st.S d false)).blacks.filter fun L => !listHas (blE st.S d false) L
          w₁ := w₁, L₁ := L₁, w₂ := w₁, L₂ := L₁, R₁ := R, R₂ := R, restW := restW
          zpx := [], zpy := [], zLx := [], zLy := [] } false = st.S.left d := by
        show st.S.right (facePerm st.S d) = st.S.left d
        rw [move.phi_d, invo]
      unfold BLFace
      rw [hbr]
      exact hWf
  | true =>
    by_cases hub : st.S.left (st.S.right (st.S.left d)) = st.S.right d
    · -- both ends of degree two: `W` is the outer face of the digon
      have deg_x : st.S.left (blE st.S d true) = st.S.right (facePerm st.S (blE st.S d true)) := by
        show st.S.left (st.S.right (st.S.left d)) = st.S.right (facePerm st.S (st.S.right (st.S.left d)))
        rw [move.phi_phi_d st.C]
        exact hub
      have deg_y : st.S.left (facePerm st.S (blE st.S d true)) = st.S.right (blE st.S d true) := by
        show st.S.left (facePerm st.S (st.S.right (st.S.left d))) = st.S.right (st.S.right (st.S.left d))
        rw [move.phi_phi_d st.C, invo]
      have hX := inv.bl_recX_small hb' hB deg_x
      have hY := inv.bl_recY_small hb' deg_y
      obtain ⟨L₀', hpc⟩ := inv.bl_white_outer (LeafAt.outer_of_hub_small inv.sel move hb hub) true
      have cyc' : IsCycleList (facePerm st.S) (st.S.right d :: st.S.left d :: L₀') :=
        (inv'.records.outerCycle _ (mem_facePieces hpc)).1
      have hnil : st.S.left d :: L₀' = [st.S.left d] := by
        have := cyc'.eq_pair (by rw [st.bl_phi_right]; exact hub) (by rw [st.bl_phi_right]; exact st.left_ne_right d)
        rwa [st.bl_phi_right] at this
      rw [hnil] at hpc
      refine ⟨{
          e₁ := blE st.S d true, dsX := [], dsY := [], Tx := (st.bbVX (blE st.S d true)).tree
          Ty := (st.bbVY (blE st.S d true)).tree, restV := st.bbVRest₂ (blE st.S d true)
          restB := (st.bbRerooted (blE st.S d true)).blacks.filter fun L => !listHas (blE st.S d true) L
          w₁ := st.S.left d, L₁ := [], w₂ := st.S.left d, L₂ := [], R₁ := R, R₂ := R, restW := restW
          zpx := [], zpy := [], zLx := [], zLy := [] }, rfl, ?_, ⟨hblacks, hsX⟩, .inr (.inr ⟨rfl,
          ⟨congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl), rfl, rfl⟩, ?_⟩)⟩
      · show facePerm st.S (blE st.S d true) = d
        rw [hφe]
        rfl
      · have hbu : facePerm st.S (blE st.S d true) = d := by rw [hφe]; rfl
        have hbr : st.S.right (blE st.S d true) = st.S.left d := by
          show st.S.right (st.S.right (st.S.left d)) = _
          rw [invo]
        show Piece.face [st.S.right (facePerm st.S (blE st.S d true)), st.S.right (blE st.S d true)] ∈
          (st.blNorm d true).pieces
        rw [hbu, hbr]
        exact hpc
    · -- `u = y`, the hub `x` of degree at least four
      cases L₀ with
      | nil => exact absurd (run_nil rfl) hub
      | cons w₁ L₁ =>
        have deg_x : st.S.left (blE st.S d true) ≠ st.S.right (facePerm st.S (blE st.S d true)) := by
          show st.S.left (st.S.right (st.S.left d)) ≠ st.S.right (facePerm st.S (st.S.right (st.S.left d)))
          rw [move.phi_phi_d st.C]
          exact hub
        have deg_y : st.S.left (facePerm st.S (blE st.S d true)) = st.S.right (blE st.S d true) := by
          show st.S.left (facePerm st.S (st.S.right (st.S.left d))) = st.S.right (st.S.right (st.S.left d))
          rw [move.phi_phi_d st.C, invo]
        obtain ⟨dsX, hX⟩ := inv.bb_recX hb' hB deg_x
        have hY := inv.bl_recY_small hb' deg_y
        refine ⟨{
          e₁ := blE st.S d true, dsX := dsX, dsY := [], Tx := (st.bbVX (blE st.S d true)).tree
          Ty := (st.bbVY (blE st.S d true)).tree, restV := st.bbVRest₂ (blE st.S d true)
          restB := (st.bbRerooted (blE st.S d true)).blacks.filter fun L => !listHas (blE st.S d true) L
          w₁ := w₁, L₁ := L₁, w₂ := w₁, L₂ := L₁, R₁ := R, R₂ := R, restW := restW
          zpx := [], zpy := [], zLx := [], zLy := [] }, rfl, ?_, ⟨hblacks, hsX⟩, .inr (.inl ⟨rfl,
            ⟨congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl), rfl⟩, ?_⟩)⟩
        · show facePerm st.S (blE st.S d true) = d
          rw [hφe]
          rfl
        · have hbu : facePerm st.S (blE st.S d true) = d := by rw [hφe]; rfl
          have hbr : st.S.right (blE st.S d true) = st.S.left d := by
            show st.S.right (st.S.right (st.S.left d)) = _
            rw [invo]
          show (st.blNorm d true).whites = ⟨st.S.right (facePerm st.S (blE st.S d true)) ::
              st.S.right (blE st.S d true) :: w₁ :: L₁, R⟩ :: restW ∨
            Piece.face (st.S.right (facePerm st.S (blE st.S d true)) :: st.S.right (blE st.S d true) :: w₁ :: L₁) ∈
              (st.blNorm d true).pieces
          rw [hbu, hbr]
          exact hWf

end Normal

end SymPlGH.Decision.Even.Open
