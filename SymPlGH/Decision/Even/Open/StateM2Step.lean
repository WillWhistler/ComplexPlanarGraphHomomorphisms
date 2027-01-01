module

public import SymPlGH.Decision.Even.Open.StateM2Normal

/-!
# M2 as a step between frames

Lemma 14.8 (the contraction): for a state in the normal form for M2 at `d` with
names for the move (`M2Fresh`), the frame of the state and the frame of the state after M2 moved back to the original
darts (`OState.frameD`) form an M2 step on the shore `s` of `z` (`m2Step`): the records, the black faces, the
decorations, the corner names, the new legs (`M2Fresh.names`), the locality of every other factor in the two removed
corner names and in the new legs, and the regions gaining exactly the cup of the new legs (`regions_m2`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- A record with the root `r`. -/
theorem VRec.eq_mk_of_root {v : VRec D} {r : D} (h : v.root = r) : v = ⟨r, v.ds, v.tree⟩ := by
  subst h; rfl

omit [Fintype D] [DecidableEq D] in
/-- Records whose darts all survive are read back from the surviving darts. -/
theorem filterMap_pullTo_back {E : Type} (f : E ↪ D) : ∀ l : List (VRec D),
    (∀ v ∈ l, ∀ x ∈ v.root :: v.ds, ∃ e, f e = x) →
    (l.filterMap (VRec.pullTo f)).map (fun v => (⟨f v.root, v.ds.map f, v.tree⟩ : VRec D)) = l
  | [], _ => rfl
  | v :: l, h => by
      obtain ⟨e, he⟩ := h v List.mem_cons_self v.root List.mem_cons_self
      have hv : v.pullTo f = some ⟨e, pullList f v.ds, v.tree⟩ := by
        simp only [VRec.pullTo, ← he, pullList_cons_image]
      have hds : (pullList f v.ds).map f = v.ds :=
        pullList_map_of_surv f fun x hx => h v List.mem_cons_self x (List.mem_cons_of_mem _ hx)
      rw [List.filterMap_cons_some hv, List.map_cons,
        filterMap_pullTo_back f l fun w hw => h w (List.mem_cons_of_mem _ hw)]
      simp only [he, hds]

omit [Fintype D] [DecidableEq D] in
/-- The outer reading of a frame reads only its decorations and its pieces. -/
theorem Frame.outerReading_congr {fr fr' : Frame D} (h₁ : fr.dc = fr'.dc) (h₂ : fr.pieces = fr'.pieces) :
    fr.outerReading = fr'.outerReading := by
  unfold Frame.outerReading
  rw [h₁, h₂]

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- The legs of a root tree are legs of the state. -/
theorem StateInv.tree_legs {v : VRec D} (hv : v ∈ st.verts) : ∀ n ∈ v.tree.legs, n ∈ st.legs := fun n hn => by
  rw [← inv.legs_obj.mem_iff]
  unfold OState.objLegs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hn⟩))

include inv in
/-- The legs of the fringes of a dart of a black face are legs of the state. -/
theorem StateInv.fringe_legs {e : D} (he : e ∈ st.blacks.flatten) : ∀ n ∈ st.deco.fringeLegs e, n ∈ st.legs :=
  fun n hn => by
    rw [← inv.legs_obj.mem_iff]
    unfold OState.objLegs
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hn⟩))

include inv in
/-- The legs of a detached tree are legs of the state. -/
theorem StateInv.piece_legs {m : ℕ} {t : CTree} (h : Piece.tree m t ∈ st.pieces) : ∀ n ∈ t.legs, n ∈ st.legs :=
  fun n hn => by
    rw [← inv.legs_obj.mem_iff]
    unfold OState.objLegs
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, mem_treePieces h, hn⟩)

include inv in
/-- A leaf of a record is not the corner name of a black dart of another record. -/
theorem StateInv.leaf_ne {v : VRec D} (hv : v ∈ st.verts) {k : ℕ} (hk : k ∈ v.tree.leaves) {x : D}
    (hx : st.black x = true) (hxv : x ∉ v.ds) : k ≠ st.cname x := by
  rcases inv.leaf_of_items hv hk with ⟨e, he, hbe, rfl⟩ | rfl | rfl
  · intro same
    rw [inv.cname_inj e x hbe hx same] at he
    exact hxv he
  · exact fun e => (inv.cname_mark x hx).1 e.symm
  · exact fun e => (inv.cname_mark x hx).2 e.symm

end Legs

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

include inv normal in
/-- The legs of the interval are legs of the state. -/
theorem m2_interval_legs : ∀ n ∈ intervalLegs (st.m2Fz d), n ∈ st.legs := by
  intro n hn
  have bF : st.S.right d ∈ st.blacks.flatten :=
    List.mem_flatten.mpr ⟨_, normal.memF, by rw [normal.face]; exact List.mem_cons_self⟩
  have cF : st.S.left d ∈ st.blacks.flatten :=
    List.mem_flatten.mpr ⟨_, normal.memF, by rw [normal.face]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  simp only [OState.m2Fz, intervalLegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hn
  rcases hn with (h | h) | h
  · exact inv.fringe_legs bF n h
  · exact inv.tree_legs normal.mem_z n h
  · exact inv.fringe_legs cF n h

include inv move hd normal in
/-- **Names for M2 exist** for a letter function with a supply: the names of `M2Names.exists_of_supply`, outside the
legs of the state. -/
theorem M2Fresh.exists_of_supply (hf : Supply st.ltr) : ∃ yf ys, M2Fresh Kt st d yf ys := by
  obtain ⟨nm, avoid, hf', hs'⟩ := M2Names.exists_of_supply (Kt := Kt) (letters := letters) hf (st.m2PX d).tree
    st.legs (fun f h => ⟨(m2_interval_ok inv move hd normal f h).1, (m2_interval_ok inv move hd normal f h).2.1⟩)
    (m2_interval_nodup inv normal)
  refine ⟨nm.yf, nm.ys, hf', hs', ?_, avoid⟩
  have := nm.nodup
  rw [List.append_assoc] at this
  exact (List.nodup_append.mp this).2.1

include inv move hd normal in
/-- **The names of M2** from names for the move in a state. -/
def M2Fresh.names (fresh : M2Fresh Kt st d yf ys) : M2Names Kt st.ltr (st.m2Fz d) (st.m2PX d).tree where
  yf := yf
  ys := ys
  len_f := by
    have := congrArg List.length (fresh.letters_f.trans (m2_intervalWord inv move hd normal))
    simpa [OState.legWord] using this
  len_s := by
    have := congrArg List.length (fresh.letters_s.trans
      (congrArg (List.map flipLetter) (m2_intervalWord inv move hd normal)))
    simpa [OState.legWord] using this
  nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨m2_interval_nodup inv normal, fresh.nodup, fun n hn n' hn' e => ?_⟩
    subst e
    have := fresh.fresh n (m2_interval_legs inv normal n hn)
    rcases List.mem_append.mp hn' with h | h
    · exact this.1 h
    · exact this.2 h
  fresh_x := fun n hn => fresh.fresh n (inv.tree_legs normal.memX n hn)
  dims_f := by
    have := congrArg (List.map Prod.fst) fresh.letters_f
    simp only [List.map_map] at this
    exact this
  dims_s := by
    have := congrArg (List.map Prod.fst) fresh.letters_s
    simp only [List.map_map] at this
    exact this

include inv move normal in
/-- The records of the frame after M2 at the original addresses. -/
theorem m2_frameD_verts (Kt' : OpenKit) :
    (st.frameD (move.cut st.C) (st.m2Data Kt' d move yf ys)).verts = st.m2Merged Kt' d ys :: st.m2PRest := by
  show ((st.m2Merged Kt' d ys :: st.m2PRest).filterMap (VRec.pullTo (move.cut st.C).flag)).map
    (fun v => (⟨(move.cut st.C).flag v.root, v.ds.map (move.cut st.C).flag, v.tree⟩ : VRec D)) = _
  refine filterMap_pullTo_back _ _ fun v hv x hx => (move.cut_flag_iff st.C x).mpr ?_
  rcases List.mem_cons.mp hv with h | h
  · rw [h] at hx; exact m2_merged_keep inv move normal ys Kt' x hx
  · exact m2_rest_disjoint inv normal v h x hx

include inv hd normal in
/-- The black faces of the frame after M2 at the original addresses. -/
theorem m2_frameD_blacks (Kt' : OpenKit) :
    (st.frameD (move.cut st.C) (st.m2Data Kt' d move yf ys)).blacks =
      (st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail := by
  show ((((st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail).map (pullList (move.cut st.C).flag)).map
    (·.map (move.cut st.C).flag)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail)]
  refine List.map_congr_left fun L hL => ?_
  refine pullList_map_of_surv _ fun x hx => (move.cut_flag_iff st.C x).mpr (m2_blacks_keep inv hd normal x ?_)
  rcases List.mem_cons.mp hL with h | h
  · rw [h] at hx; exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨L, h, hx⟩)

include inv move hd normal in
/-- The inner white faces of the frame after M2 at the original addresses. -/
theorem m2_frameD_whites (Kt' : OpenKit) :
    (st.frameD (move.cut st.C) (st.m2Data Kt' d move yf ys)).whites = st.m2WhitesD d yf ys := by
  show ((st.m2WhitesD d yf ys).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.m2WhitesD d yf ys)]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  have all := (m2_white_list inv move hd normal (List.mem_append_left _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩))).1
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => (move.cut_flag_iff st.C x).mpr (all x hx)]

include inv move hd normal in
/-- The outer pieces of the frame after M2 at the original addresses. -/
theorem m2_frameD_pieces (Kt' : OpenKit) :
    (st.frameD (move.cut st.C) (st.m2Data Kt' d move yf ys)).pieces = st.m2PiecesD d := by
  show ((st.m2PiecesD d).map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.m2PiecesD d)]
  refine List.map_congr_left fun P hP => ?_
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  cases P₀ with
  | face L =>
    have all := (m2_white_list inv move hd normal (List.mem_append_right _ (mem_facePieces hP₀))).1
    simp only [Function.comp_apply, Piece.mapFace, Piece.pullTo, Piece.map, id]
    rw [pullList_map_of_surv _ fun x hx => (move.cut_flag_iff st.C x).mpr (all x hx)]
  | tree m t => rfl

include inv normal in
/-- The records of `x`, `z`, `x'` are distinct and are not among the other records. -/
theorem m2_records_ne : st.m2PX d ≠ st.m2PZ d ∧ st.m2PX d ≠ st.m2PX' d ∧ st.m2PZ d ≠ st.m2PX' d ∧
    st.m2PX d ∉ st.m2PRest ∧ st.m2PZ d ∉ st.m2PRest ∧ st.m2PX' d ∉ st.m2PRest := by
  have nd := inv.verts_nodup
  rw [normal.verts_eq] at nd
  obtain ⟨notX, nd₁⟩ := List.nodup_cons.mp nd
  obtain ⟨notZ, nd₂⟩ := List.nodup_cons.mp nd₁
  obtain ⟨notX', -⟩ := List.nodup_cons.mp nd₂
  exact ⟨fun e => notX (by rw [e]; exact List.mem_cons_self),
    fun e => notX (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self),
    fun e => notZ (by rw [e]; exact List.mem_cons_self),
    fun h => notX (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), fun h => notZ (List.mem_cons_of_mem _ h),
    notX'⟩

include inv normal in
/-- The darts of the records of `x`, `z`, `x'` that the step reads apart: `d` is not a dart of `x` or `x'`, `ra` is
not a dart of `x'`. -/
theorem m2_darts_apart : d ∉ (st.m2PX d).ds ∧ d ∉ (st.m2PX' d).ds ∧
    st.S.left⁻¹ (st.S.right d) ∉ (st.m2PX' d).ds := by
  obtain ⟨neXZ, neXX', neZX', -⟩ := m2_records_ne inv normal
  have dZ : recordHas d (st.m2PZ d) = true := by simp [recordHas, normal.rootZ]
  have raX : recordHas (st.S.left⁻¹ (st.S.right d)) (st.m2PX d) = true := by simp [recordHas, normal.rootX]
  refine ⟨fun h => neXZ (inv.record_unique _ normal.memX _ normal.mem_z (decide_eq_true (List.mem_cons_of_mem _ h)) dZ),
    fun h => neZX' (inv.record_unique _ normal.mem_z _ normal.mem_x' dZ (decide_eq_true (List.mem_cons_of_mem _ h))),
    fun h => neXX' (inv.record_unique _ normal.memX _ normal.mem_x' raX (decide_eq_true (List.mem_cons_of_mem _ h)))⟩

/-- The corner `rc` is not `d`. -/
theorem m2_rc_ne_d : st.S.right (st.S.left d) ≠ d := fun e =>
  st.C.mate_at_differentVertex (st.S.left d) (by rw [e]; exact TwoDartCycle.sameCycle_next.symm)

include inv move hd normal in
/-- **M2 as a step between the frame of a normal state and the frame after the move** on the shore of `z`. -/
def m2Step (fresh : M2Fresh Kt st d yf ys) :
    M2Step Kt (st.C.shore d) st.frame (st.frameD (move.cut st.C) (st.m2Data Kt d move yf ys)) where
  ra := st.S.left⁻¹ (st.S.right d)
  rb := d
  rc := st.S.right (st.S.left d)
  a := st.m2Pa d
  b := st.S.right d
  c := st.S.left d
  LF₀ := st.m2PLF₀
  restB := st.blacks.tail
  restV := st.m2PRest
  dsx := (st.m2PX d).ds
  dsz := (st.m2PZ d).ds
  dsx' := (st.m2PX' d).ds
  dsm := (st.m2PX d).ds.dropLast ++ (st.m2PX' d).ds
  Tx := (st.m2PX d).tree
  Tz := (st.m2PZ d).tree
  Tx' := (st.m2PX' d).tree
  nm := M2Fresh.names inv move hd normal yf ys fresh
  verts := by
    show st.verts = _
    rw [normal.verts_eq]
    exact congrArg₂ List.cons (VRec.eq_mk_of_root normal.rootX) (congrArg₂ List.cons
      (VRec.eq_mk_of_root normal.rootZ) (congrArg₂ List.cons (VRec.eq_mk_of_root normal.rootX') rfl))
  verts' := m2_frameD_verts inv move normal yf ys Kt
  blacks := by
    show st.blacks = _
    conv_lhs => rw [normal.blacks_eq]
    rw [normal.face]
  blacks' := m2_frameD_blacks inv move hd normal yf ys Kt
  right_b := st.C.pairInvolutive d
  right_c := rfl
  right_a := st.C.pairInvolutive _
  shore_ra := (m2_shores st d).1
  shore_rb := rfl
  shore_rc := (m2_shores st d).2
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes' := rfl
  corners := by
    show st.corners.Perm ([st.cname (st.S.left⁻¹ (st.S.right d)), st.cname d] ++
      ((st.corners.erase (st.cname (st.S.left⁻¹ (st.S.right d)))).erase (st.cname d)))
    have raB := (m2_roots_black hd).1
    have h₁ : st.cname (st.S.left⁻¹ (st.S.right d)) ∈ st.corners := inv.cname_mem_corners raB
    have ne : st.cname d ≠ st.cname (st.S.left⁻¹ (st.S.right d)) := fun e =>
      (m2_keep_ra move).1 (inv.cname_inj _ _ raB hd e.symm)
    have h₂ : st.cname d ∈ st.corners.erase (st.cname (st.S.left⁻¹ (st.S.right d))) :=
      (List.mem_erase_of_ne ne).mpr (inv.cname_mem_corners hd)
    exact (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂).cons _)
  cornersNodup := inv.corners_nodup
  rc_corner := by
    show st.cname (st.S.right (st.S.left d)) ∈
      (st.corners.erase (st.cname (st.S.left⁻¹ (st.S.right d)))).erase (st.cname d)
    have rcB := (m2_roots_black hd).2
    have raB := (m2_roots_black hd).1
    have n1 : st.cname (st.S.right (st.S.left d)) ≠ st.cname d := fun e =>
      m2_rc_ne_d (inv.cname_inj _ _ rcB hd e)
    have n2 : st.cname (st.S.right (st.S.left d)) ≠ st.cname (st.S.left⁻¹ (st.S.right d)) := fun e =>
      (m2_keep_ra move).2.2.2 (inv.cname_inj _ _ raB rcB e.symm)
    exact (List.mem_erase_of_ne n1).mpr ((List.mem_erase_of_ne n2).mpr (inv.cname_mem_corners rcB))
  legs' := rfl
  ltr_old := fun _ _ => rfl
  y_legs := m2_interval_legs inv normal
  y_dims := by
    have := congrArg (List.map Prod.fst) (m2_intervalWord inv move hd normal)
    simp only [OState.legWord, List.map_map] at this
    exact this.symm
  leaves_x := by
    intro k hk
    refine ⟨fun e => ?_, inv.leaf_ne normal.memX hk hd (m2_darts_apart inv normal).1⟩
    change k = st.cname (st.S.left⁻¹ (st.S.right d)) at e
    have := inv.root_not_leaf normal.memX
    rw [normal.rootX, ← e] at this
    exact this hk
  leaves_z := (m2_z_tree inv move hd normal).2.2
  leaves_x' := fun k hk => ⟨inv.leaf_ne normal.mem_x' hk (m2_roots_black hd).1 (m2_darts_apart inv normal).2.2,
    inv.leaf_ne normal.mem_x' hk hd (m2_darts_apart inv normal).2.1⟩
  name_rc := ⟨fun e => (m2_keep_ra move).2.2.2 (inv.cname_inj _ _ (m2_roots_black hd).1 (m2_roots_black hd).2 e.symm),
    fun e => m2_rc_ne_d (inv.cname_inj _ _ (m2_roots_black hd).2 hd e)⟩
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := by
    intro v hv
    have vMem := m2_rest_mem normal hv
    have raB := (m2_roots_black hd).1
    have notRa : st.S.left⁻¹ (st.S.right d) ∉ v.root :: v.ds := fun h =>
      (m2_records_ne inv normal).2.2.2.1 (by
        rw [← inv.record_unique _ vMem _ normal.memX (decide_eq_true h) (by simp [recordHas, normal.rootX])]
        exact hv)
    have notD : d ∉ v.root :: v.ds := fun h => (m2_rest_disjoint inv normal v hv d h).1 rfl
    refine ⟨fun k hk => ⟨inv.leaf_ne vMem hk raB (fun h => notRa (List.mem_cons_of_mem _ h)),
      inv.leaf_ne vMem hk hd (fun h => notD (List.mem_cons_of_mem _ h))⟩, fun e => ?_, fun e => ?_, fun e => ?_,
      fun n hn => fresh.fresh n (inv.tree_legs vMem n hn)⟩
    · exact notRa (by rw [← inv.cname_inj _ _ (inv.root_black vMem) raB e]; exact List.mem_cons_self)
    · exact notD (by rw [← inv.cname_inj _ _ (inv.root_black vMem) hd e]; exact List.mem_cons_self)
    · exact notRa (by rw [← e]; exact List.mem_cons_self)
  rest_host := by
    intro e he
    have raB := (m2_roots_black hd).1
    have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
    have flat : st.blacks.flatten.Nodup := by
      have h := inv.records.faceNodup
      rw [List.flatten_append, List.flatten_append] at h
      exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
    have flatEq : st.blacks.flatten =
        st.S.right d :: st.S.left d :: ((st.m2PLF₀ ++ [st.m2Pa d]) ++ st.blacks.tail.flatten) := by
      rw [normal.blacks_eq, List.flatten_cons, normal.face]
      rfl
    rw [flatEq] at flat
    have hM : e ∈ st.m2PLF₀ ∨ e ∈ st.blacks.tail.flatten := by
      rcases he with h | ⟨L, hL, h⟩
      · exact Or.inl h
      · exact Or.inr (List.mem_flatten.mpr ⟨L, hL, h⟩)
    have eMem : e ∈ (st.m2PLF₀ ++ [st.m2Pa d]) ++ st.blacks.tail.flatten := by
      rcases hM with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    have eFlat : e ∈ st.blacks.flatten := by
      rw [flatEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ eMem)
    obtain ⟨bNot, flat'⟩ := List.nodup_cons.mp flat
    obtain ⟨-, ndM⟩ := List.nodup_cons.mp flat'
    have neA : e ≠ st.m2Pa d := by
      rintro rfl
      rcases hM with h | h
      · exact (List.nodup_append.mp (List.nodup_append.mp ndM).1).2.2 _ h _ List.mem_cons_self rfl
      · exact (List.nodup_append.mp ndM).2.2 _ (List.mem_append_right _ List.mem_cons_self) _ h rfl
    have neB : e ≠ st.S.right d := fun h => by
      rw [h] at eMem
      exact bNot (List.mem_cons_of_mem _ eMem)
    have neRa : st.S.right e ≠ st.S.left⁻¹ (st.S.right d) := fun h => neA (by
      have := congrArg st.S.right h
      rw [inv' e] at this
      exact this)
    have eBlack : st.black (st.S.right e) = true := inv.right_black (List.mem_flatten.mp eFlat)
    refine ⟨fun h => neRa (inv.cname_inj _ _ eBlack raB h), fun h => neB ?_, neA, neRa,
      fun n hn => fresh.fresh n (inv.fringe_legs eFlat n hn)⟩
    have := congrArg st.S.right (inv.cname_inj _ _ eBlack hd h)
    rw [inv' e] at this
    exact this
  legs_a := fun n hn => fresh.fresh n (inv.fringe_legs
    (List.mem_flatten.mpr ⟨_, normal.memF, by rw [normal.face]; simp⟩) n hn)
  legs_x' := fun n hn => fresh.fresh n (inv.tree_legs normal.mem_x' n hn)
  outer_colours := by
    intro κ ℓ c c'
    have raB := (m2_roots_black hd).1
    show (st.pieces.map fun P => pieceVal Kt P (Function.update (Function.update κ
        (st.cname (st.S.left⁻¹ (st.S.right d))) c) (st.cname d) c') ℓ).prod *
        st.outerMap ((itemLegs st.frame.outerReading).map ℓ) =
      (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ)
    congr 2
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
      obtain ⟨hm, hleaves, -⟩ := inv.piece_ok m t hP
      have kk : ∀ k, (k = markOne ∨ k = markTwo) → Function.update (Function.update κ
          (st.cname (st.S.left⁻¹ (st.S.right d))) c) (st.cname d) c' k = κ k := by
        intro k hk
        have n1 : k ≠ st.cname d := by
          rcases hk with rfl | rfl
          · exact fun e => (inv.cname_mark d hd).1 e.symm
          · exact fun e => (inv.cname_mark d hd).2 e.symm
        have n2 : k ≠ st.cname (st.S.left⁻¹ (st.S.right d)) := by
          rcases hk with rfl | rfl
          · exact fun e => (inv.cname_mark _ raB).1 e.symm
          · exact fun e => (inv.cname_mark _ raB).2 e.symm
        rw [Function.update_of_ne n1, Function.update_of_ne n2]
      show t.val (Kt.strand false) _ _ ℓ = t.val (Kt.strand false) (κ m) κ ℓ
      rw [kk m hm]
      exact CTree.val_congr_colours t _ ℓ fun k hk => kk k (hleaves k hk)
  region := by
    intro κ ℓ ℓ' hℓ
    have hren := m2_rename inv move hd normal yf ys fresh
    have hlen : yf.length = ys.length := by
      have h1 := congrArg List.length fresh.letters_f
      have h2 := congrArg List.length fresh.letters_s
      simp only [List.length_map] at h1 h2
      rw [h1, h2]
    have fnd := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at fnd
    have hnd : (st.whites.flatMap (·.ds)).Nodup := by
      rw [List.flatMap_def]
      exact (List.nodup_append.mp (List.nodup_append.mp fnd).1).2.1
    have hOR : (st.frameD (move.cut st.C) (st.m2Data Kt d move yf ys)).outerReading = st.m2OuterReading d yf ys :=
      Frame.outerReading_congr rfl (m2_frameD_pieces inv move hd normal yf ys Kt)
    have hin := regionProd_m2 (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.m2Data Kt d move yf ys))
      (tr := OState.m2Tr d) (ra := st.S.left⁻¹ (st.S.right d)) yf ys hlen
      (by rw [m2_frameD_whites inv move hd normal yf ys Kt]; rfl)
      (fun w hw => m2_readChange inv move hd normal yf ys hren
        (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      (fun w hw n hn => fresh.fresh n
        (inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn))
      hnd ℓ ℓ' hℓ
    have hout := outerVal_m2 Kt (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.m2Data Kt d move yf ys))
      (tr := OState.m2Tr d) (ra := st.S.left⁻¹ (st.S.right d)) yf ys hlen
      (m2_frameD_pieces inv move hd normal yf ys Kt) (by rw [hOR]; rfl)
      (by rw [hOR]; exact m2_outer_change inv move hd normal yf ys hren)
      (fun n hn => fresh.fresh n (inv.outer_legs n hn))
      (fun P hP m t e n hn => fresh.fresh n (inv.piece_legs (by rw [← e]; exact hP) n hn))
      κ ℓ ℓ' hℓ
    have white : st.C.faceColour (st.S.left⁻¹ (st.S.right d)) = false := by
      have h := st.C.colour_at_next_vertex (st.S.left⁻¹ (st.S.right d))
      rw [show st.S.left (st.S.left⁻¹ (st.S.right d)) = st.S.right d by simp, (m2_colours hd).2] at h
      cases hc : st.C.faceColour (st.S.left⁻¹ (st.S.right d))
      · rfl
      · rw [hc] at h; exact absurd h (by decide)
    have hone : (∃ w ∈ st.whites, st.S.left⁻¹ (st.S.right d) ∈ w.ds) ↔
        st.S.left⁻¹ (st.S.right d) ∉ (facePieces st.pieces).flatten := by
      have cover := inv.records.face_cover (st.S.left⁻¹ (st.S.right d))
      rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
      constructor
      · rintro ⟨w, hw, hra⟩ hout'
        have hin' : st.S.left⁻¹ (st.S.right d) ∈ (st.whites.map (·.ds)).flatten :=
          List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hra⟩
        exact (List.nodup_append.mp fnd).2.2 _ (List.mem_append_right _ hin') _ hout' rfl
      · intro hout'
        rcases cover with (h | h) | h
        · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
          have := (inv.records.blackCycle L hL).2 _ hxL
          rw [white] at this
          exact absurd this (by decide)
        · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
          exact ⟨w, hw, hxL⟩
        · exact absurd h hout'
    exact regions_m2 Kt yf ys κ ℓ ℓ' hin hout hone

end Step

end SymPlGH.Decision.Even.Open
