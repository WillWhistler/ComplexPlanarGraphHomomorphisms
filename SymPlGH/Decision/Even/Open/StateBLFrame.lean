module

public import SymPlGH.Decision.Even.Open.StateBLRead

/-!
# The frame after a black leaf petal

Lemma 14.9 and Theorem 42.1: for a black leaf petal with the face `W` on the other side of
`u` listed from the mate of `blU`, the darts of the run of `W` and of every other white face survive the cut of the
two
edges of the bigon (`BLBase.surv_run`, `BLBase.surv_face`); the other faces read as before the move and none of them
reads a leg of the block, nor do the detached trees (`StateInv.bl_reading_other`, `BLBase.block_off`,
`BLBase.block_not_piece`). These hold for any face `W` holding the mate of `blU` and `blR`, also the face `[re₂, re₁]`
of a digon (`StateInv.bl_re_off_of_mem`, `BLBase.surv_face_of_mem`, `StateInv.bl_reading_other_of_mem`,
`BLBase.block_off_of_mem`, `BLBase.Kc_off_face_of_mem`). When `W` is inner, the frame after the move lists `W` by its
run with its new map, keeps the other inner faces, the pieces and the outer reading (`BLBase.frameD_whites`,
`BLBase.frameD_pieces`, `BLBase.frameD_outerReading`), and its regions are the old regions with the closed tree of `u`
retired into `W` (`BLBase.region_inner`, the field `region` of `LPStepX` and `LPStepY`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The indicators joining the new legs of the closed tree to those of `W`** are those of a black bigon. -/
theorem BBPlan.bl_joins {D : Type} (pl : BBPlan D) (s : Bool) (ℓ : ℕ → ℕ) :
    joinVal (pl.blD₁ s) (pl.blC₁ s) ℓ * joinVal (pl.blD₂ s) (pl.blC₂ s) ℓ =
      joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ := by
  have symm : ∀ u v : List ℕ, joinVal u v ℓ = joinVal v u ℓ := fun u v => by
    unfold joinVal
    by_cases h : u.map ℓ = v.map ℓ
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  cases s
  · rfl
  · show joinVal pl.zLy pl.zLx ℓ * joinVal pl.zpy pl.zpx ℓ = _
    rw [symm pl.zLy, symm pl.zpy, mul_comm]

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The faces of the petal -/

section FacesOf

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {W : List D} (hW : W ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (hu : st.S.right (st.blU pl s) ∈ W)
  (hr : st.blR pl s ∈ W) {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv hW hu hr in
/-- The far ends of the bigon lie on no white face other than the face `W` holding them. -/
theorem StateInv.bl_re_off_of_mem {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ W) : ∀ y, (y = st.bbRe₁ pl ∨ y = st.bbRe₂ pl) → y ∉ L' := by
  intro y hy hyL
  have all : ∀ {M : List D}, M ∈ st.whites.map (·.ds) ++ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => by
    rw [List.append_assoc]
    exact List.mem_append_right _ hM
  have hyW : y ∈ W := by
    rcases (st.bl_re_iff pl s y).mp hy with h | h
    · rw [h]; exact hu
    · rw [h]; exact hr
  exact hne (inv.face_eq (all hL') (all hW) hyL hyW)

include inv dat hW hu hr hK in
/-- **The darts of a white face other than the face `W` of the far ends survive the cut.** -/
theorem BLBase.surv_face_of_mem {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ W) : ∀ z ∈ L', ∃ e, K.flag e = z := by
  intro z hz
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.white_face hL').2 z hz)
  have off := inv.bl_re_off_of_mem hW hu hr hL' hne
  exact BBCore.surv_of hK n₁ n₂ (fun e => off _ (.inl rfl) (e ▸ hz)) (fun e => off _ (.inr rfl) (e ▸ hz))

include inv hW hu hr in
/-- **A white face other than the face `W` of the far ends reads as before the move.** -/
theorem StateInv.bl_reading_other_of_mem {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ W) : (st.bbDeco pl Kt).reading L' = st.deco.reading L' :=
  inv.bbReading_same hL' (inv.bl_re_off_of_mem hW hu hr hL' hne _ (.inl rfl))
    (inv.bl_re_off_of_mem hW hu hr hL' hne _ (.inr rfl))

include inv dat hW hu in
/-- **A white face other than the face `W` of the mate of `blU` reads no leg of the block**: the legs of the white
corner of `u` and of the fringes of its edge are read by `W`. -/
theorem BLBase.block_off_of_mem {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ W) : ∀ n ∈ itemLegs (st.deco.reading L'), n ∉ st.blK pl s := by
  intro n hn hK'
  have all : ∀ {M : List D}, M ∈ st.whites.map (·.ds) ++ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => by
    rw [List.append_assoc]
    exact List.mem_append_right _ hM
  have hx : Sum.inl n ∈ st.deco.reading L' := mem_itemLegs.mp hn
  have inW : st.S.right (st.blU pl s) ∈ L' := by
    rcases List.mem_append.mp hK' with h | h
    · exact inv.seg_leg_face (dat.white_u inv) (mem_itemLegs.mp h) hL' hx
    · exact inv.fringe_leg_face dat.u_flat h hL' hx
  exact hne (inv.face_eq (all hL') (all hW) inW hu)

end FacesOf

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D}
  (hW : (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hW hK in
/-- **The darts of the run of `W` survive the cut.** -/
theorem BLBase.surv_run : ∀ z ∈ w :: L, ∃ e, K.flag e = z := by
  intro z hz
  obtain ⟨cyc, col⟩ := inv.white_face hW
  have nd := cyc.nodup
  have na : st.S.right (st.blU pl s) ∉ w :: L := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have nb : st.blR pl s ∉ w :: L := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (col z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  have off : ∀ y, (y = st.bbRe₁ pl ∨ y = st.bbRe₂ pl) → z ≠ y := fun y hy e => by
    rcases (st.bl_re_iff pl s y).mp hy with h | h
    · exact na (by rw [← h, ← e]; exact hz)
    · exact nb (by rw [← h, ← e]; exact hz)
  exact BBCore.surv_of hK n₁ n₂ (off _ (.inl rfl)) (off _ (.inr rfl))

include inv dat hW hK in
/-- **The darts of a white face other than `W` survive the cut.** -/
theorem BLBase.surv_face {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) : ∀ z ∈ L', ∃ e, K.flag e = z :=
  dat.surv_face_of_mem inv hW List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hK hL' hne

include inv hW in
/-- **A white face other than `W` reads as before the move.** -/
theorem StateInv.bl_reading_other {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) :
    (st.bbDeco pl Kt).reading L' = st.deco.reading L' :=
  inv.bl_reading_other_of_mem hW List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hL' hne

include inv dat in
/-- **No detached tree has a leg of the block.** -/
theorem BLBase.block_not_piece {m : ℕ} {t : CTree} (ht : Piece.tree m t ∈ st.pieces) :
    ∀ n ∈ t.legs, n ∉ st.blK pl s := by
  intro n hn hK'
  rcases List.mem_append.mp hK' with h | h
  · rw [← dat.legsU inv] at h
    have nd := inv.objLegs_nodup
    unfold OState.objLegs at nd
    exact (List.nodup_append.mp nd).2.2 n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, dat.memU, h⟩)) n
      (List.mem_flatMap.mpr ⟨t, mem_treePieces ht, hn⟩) rfl
  · have nd := inv.objLegs_nodup
    unfold OState.objLegs at nd
    exact (List.nodup_append.mp nd).2.2 n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, dat.u_flat, h⟩)) n
      (List.mem_flatMap.mpr ⟨t, mem_treePieces ht, hn⟩) rfl

end Faces

/-! ### The frame after the move, `W` inner -/

section Inner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
  (hWi : st.whites = ⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ :: restW)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include hWi in
/-- `W` is an inner white face. -/
theorem BLBase.memW_inner :
    (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
  rw [hWi]
  exact List.mem_append_left _ List.mem_cons_self

include inv hWi in
/-- The other inner white faces are not `W`. -/
theorem BLBase.restW_ne {w' : WRec D} (hw' : w' ∈ restW) :
    w'.ds ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L := by
  intro e
  have nd := inv.face_parts.1
  rw [hWi, List.map_cons, List.flatten_cons] at nd
  exact (List.nodup_append.mp nd).2.2 _ List.mem_cons_self _
    (List.mem_flatten.mpr ⟨w'.ds, List.mem_map.mpr ⟨w', hw', rfl⟩, by rw [e]; exact List.mem_cons_self⟩) rfl

include inv hWi in
/-- The outer faces are not `W`. -/
theorem BLBase.outer_ne {L' : List D} (hL' : L' ∈ facePieces st.pieces) :
    L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L := by
  intro e
  rw [e] at hL'
  have h := inv.face_parts.2.2.2 (st.S.right (st.blU pl s))
    (List.mem_flatten.mpr ⟨_, by rw [hWi]; exact List.mem_cons_self, List.mem_cons_self⟩)
  exact h (List.mem_flatten.mpr ⟨_, hL', List.mem_cons_self⟩)

include inv dat hWi hK in
/-- **The inner white faces after the move at the original addresses**: `W` by its run with its new map, the others
kept. -/
theorem BLBase.frameD_whites {R' : List ℕ → ℂ} {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.blData pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R'⟩ :: restW) ps
      om)).whites = ⟨w :: L, R'⟩ :: restW := by
  have hW := BLBase.memW_inner hWi
  show (((⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R'⟩ : WRec D) :: restW).map
    (fun w => (⟨pullList K.flag w.ds, w.R⟩ : WRec _))).map (fun w => (⟨w.ds.map K.flag, w.R⟩ : WRec D)) = _
  rw [List.map_map, List.map_cons]
  have out₁ : ∀ e, K.flag e ≠ st.S.right (st.blU pl s) := fun e h => by
    have hk := (hK _).mp ⟨e, h⟩
    rcases (st.bl_re_iff pl s (st.S.right (st.blU pl s))).mpr (.inl rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have out₂ : ∀ e, K.flag e ≠ st.blR pl s := fun e h => by
    have hk := (hK _).mp ⟨e, h⟩
    rcases (st.bl_re_iff pl s (st.blR pl s)).mpr (.inr rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  congr 1
  · show (⟨(pullList K.flag (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)).map K.flag, R'⟩ : WRec D) =
      ⟨w :: L, R'⟩
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂, pullList_map_of_surv _ (dat.surv_run inv hW hK)]
  · conv_rhs => rw [← List.map_id restW]
    refine List.map_congr_left fun w' hw' => ?_
    have hL' : w'.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
      rw [hWi]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w', hw', rfl⟩))
    simp only [Function.comp_apply, id]
    rw [pullList_map_of_surv _ (dat.surv_face inv hW hK hL' (BLBase.restW_ne inv hWi hw'))]

include inv dat hWi hK in
/-- **The outer pieces after the move at the original addresses** are kept, `W` being inner. -/
theorem BLBase.frameD_pieces {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.blData pl Kt s K ws st.pieces om)).pieces = st.pieces := by
  have hW := BLBase.memW_inner hWi
  show (st.pieces.map (Piece.pullTo K.flag)).map (Piece.map K.flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.pieces]
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L' =>
      have hL := mem_facePieces hP
      simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
      rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_right _ hL)
        (BLBase.outer_ne inv hWi hL))]
  | tree m t => rfl

include inv dat hWi hK in
/-- **The outer reading is kept**, `W` being inner. -/
theorem BLBase.frameD_outerReading {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.blData pl Kt s K ws st.pieces om)).outerReading = st.frame.outerReading := by
  have hW := BLBase.memW_inner hWi
  refine Frame.outerReading_congr_pieces (dat.frameD_pieces inv hWi hK) fun P hP => ?_
  rw [dat.frameD_pieces inv hWi hK] at hP
  cases P with
  | face L' =>
      show (st.bbDeco pl Kt).reading L' = st.deco.reading L'
      have hL := mem_facePieces hP
      exact inv.bl_reading_other hW (List.mem_append_right _ hL) (BLBase.outer_ne inv hWi hL)
  | tree m t => rfl

end Inner

/-! ### The legs read around the petal -/

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The summed legs of the closed tree are no leg of a white face other than the face `W` of the mate of `blU`.** -/
theorem BLBase.Kc_off_face_of_mem (fresh : BBFresh Kt st pl) {W : List D}
    (hW : W ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (hu : st.S.right (st.blU pl s) ∈ W)
    {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (hne : L' ≠ W) :
    ∀ n ∈ itemLegs (st.deco.reading L'), n ∉ st.blKc pl s := by
  intro n hn hKc
  unfold OState.blKc at hKc
  rw [List.append_assoc] at hKc
  rcases List.mem_append.mp hKc with h | h
  · exact dat.block_off_of_mem inv hW hu hL' hne n hn h
  · exact fresh.fresh n (inv.reading_legs hL' n hn)
      ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ h))

include inv dat in
/-- **The summed legs of the closed tree are no leg of a white face other than `W`.** -/
theorem BLBase.Kc_off_face (fresh : BBFresh Kt st pl) {w : D} {L : List D}
    (hW : (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    {L' : List D} (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hne : L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) :
    ∀ n ∈ itemLegs (st.deco.reading L'), n ∉ st.blKc pl s :=
  dat.Kc_off_face_of_mem inv fresh hW List.mem_cons_self hL' hne

include inv dat in
/-- **The summed legs of the closed tree are no leg of a detached tree.** -/
theorem BLBase.Kc_off_piece (fresh : BBFresh Kt st pl) {m : ℕ} {t : CTree} (ht : Piece.tree m t ∈ st.pieces) :
    ∀ n ∈ t.legs, n ∉ st.blKc pl s := by
  intro n hn hKc
  unfold OState.blKc at hKc
  rw [List.append_assoc] at hKc
  rcases List.mem_append.mp hKc with h | h
  · exact dat.block_not_piece inv ht n hn h
  · exact fresh.fresh n (inv.piece_legs ht n hn) ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ h))

include inv dat in
/-- **The outer content does not read the summed legs of the closed tree**, `W` being inner. -/
theorem BLBase.outerVal_off (fresh : BBFresh Kt st pl) {w : D} {L : List D}
    (hW : (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hout : ∀ L' ∈ facePieces st.pieces, L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)
    (κ ℓ ℓ' : ℕ → ℕ) (h : ∀ n, n ∉ st.blKc pl s → ℓ n = ℓ' n) :
    st.frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ' := by
  unfold Frame.outerVal
  congr 1
  · congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L' => rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ = t.val (Kt.strand false) (κ m) κ ℓ'
        exact CTree.val_congr_legs t _ κ fun n hn => h n (dat.Kc_off_piece inv fresh hP n hn)
  · congr 1
    refine List.map_congr_left fun n hn => h n ?_
    obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
    cases P with
    | face L' =>
        have hL := mem_facePieces hP
        exact dat.Kc_off_face inv fresh hW (List.mem_append_right _ hL) (hout L' hL) n (mem_itemLegs.mpr hx)
    | tree m t =>
        have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
        rcases List.mem_append.mp hx' with hx' | hx'
        · exact dat.Kc_off_piece inv fresh hP n (by
            rw [CTree.legs_eq_items]
            exact mem_itemLegs.mpr hx')
        · simp at hx'

end Legs

/-! ### The regions after the move, `W` inner -/

section RegionInner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
  (hWi : st.whites = ⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ :: restW)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hWi hK in
/-- **The regions after a black leaf petal into an inner face** (the field `region` of `LPStepX` and `LPStepY`): `W`
retires the closed tree of `u`, the rest is kept. -/
theorem BLBase.region_inner (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) (κ ℓ' : ℕ → ℕ) :
    (st.frameD K (st.blData pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
        st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces st.outerMap)).regionProd ℓ' *
      (st.frameD K (st.blData pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
        st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces st.outerMap)).outerVal Kt κ ℓ' =
    sumVars ((st.frameD K (st.blData pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
        st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces st.outerMap)).ldim Kt) (st.blKc pl s)
      (fun ℓ'' => (∑ c : Fin Kt.q, (pl.blT s).val (Kt.strand s) c.val κ ℓ'' *
          (st.blG pl Kt s).val (Kt.strand s) c.val κ ℓ'') *
        (st.frame.regionProd ℓ'' * st.frame.outerVal Kt κ ℓ'' *
          (joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ''))) ℓ' := by
  have hW := BLBase.memW_inner hWi
  obtain ⟨cyc, -⟩ := inv.white_face hW
  obtain ⟨r₁, r₂⟩ := dat.bl_reading_legs inv fresh (Kt := Kt) cyc
  have hout' : ∀ L' ∈ facePieces st.pieces, L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L :=
    fun L' hL' => BLBase.outer_ne inv hWi hL'
  have hj : ∀ ℓ'' : ℕ → ℕ, joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ'' =
      joinVal (pl.blD₁ s) (pl.blC₁ s) ℓ'' * joinVal (pl.blD₂ s) (pl.blC₂ s) ℓ'' := fun ℓ'' => (pl.bl_joins s ℓ'').symm
  simp only [hj]
  -- the legs of `W` around the block
  have ndW := inv.reading_legs_nodup hW
  rw [r₁] at ndW
  have legsW := inv.reading_legs hW
  rw [r₁] at legsW
  have hnd := dat.blKc_nodup inv fresh
  have hfD : ∀ n ∈ pl.blD₁ s ++ pl.blD₂ s, n ∈ pl.fresh := fun n hn =>
    (pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ hn)
  have hfC : ∀ n ∈ pl.blC₁ s ++ pl.blC₂ s, n ∈ pl.fresh := fun n hn =>
    (pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_right _ hn)
  have ndF := (pl.bl_fresh_perm s).nodup_iff.mpr fresh.fresh_nodup
  have hlegsC := dat.legs_closed inv fresh
  have inKc : ∀ n ∈ (pl.blT s).legs ++ (st.blG pl Kt s).legs, n ∈ st.blKc pl s := fun n hn => by
    rw [hlegsC] at hn
    unfold OState.blKc
    simp only [List.mem_append, List.mem_reverse] at hn ⊢
    tauto
  refine bl_region_inner (Kt.strand s) κ ℓ' _ (w :: L) R restW (st.blP pl s w L) (st.blK pl s)
    (itemLegs (st.seg (st.blH pl s))) (pl.blC₁ s) (pl.blC₂ s) (pl.blD₁ s) (pl.blD₂ s) (pl.blT s) (st.blG pl Kt s)
    hWi (dat.frameD_whites inv hWi hK) r₁ r₂ (fun w' hw' => ⟨?_, ?_⟩) ?_ ?_ hnd ?_ ?_ (dat.leavesU inv hm)
    (BLBase.leaves_g inv) (fun n hn => inKc n (List.mem_append_left _ hn))
    (fun n hn => inKc n (List.mem_append_right _ hn))
  · have hL' : w'.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
      rw [hWi]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w', hw', rfl⟩))
    exact inv.bl_reading_other hW hL' (BLBase.restW_ne inv hWi hw')
  · have hL' : w'.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
      rw [hWi]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w', hw', rfl⟩))
    exact dat.Kc_off_face inv fresh hW hL' (BLBase.restW_ne inv hWi hw')
  · unfold Frame.outerVal
    rw [dat.frameD_pieces inv hWi hK, dat.frameD_outerReading inv hWi hK]
    rfl
  · exact fun ℓ'' h => dat.outerVal_off inv fresh hW hout' κ ℓ'' ℓ' h
  · intro n hn hKc
    rw [List.append_assoc] at hKc
    have hcases : n ∈ st.blP pl s w L ++ itemLegs (st.seg (st.blH pl s)) ∨ n ∈ pl.blC₁ s ++ pl.blC₂ s := by
      simp only [List.mem_append] at hn ⊢
      tauto
    rcases hcases with hold | hC
    · -- a leg of `W` around the block
      have hnK : n ∉ st.blK pl s := fun hK' => by
        rcases List.mem_append.mp hold with h | h
        · exact (List.nodup_append.mp (List.nodup_append.mp ndW).1).2.2 n h n hK' rfl
        · exact (List.nodup_append.mp ndW).2.2 n (List.mem_append_right _ hK') n h rfl
      have hleg : n ∈ st.legs := by
        rcases List.mem_append.mp hold with h | h
        · exact legsW n (List.mem_append_left _ (List.mem_append_left _ h))
        · exact legsW n (List.mem_append_right _ h)
      rcases List.mem_append.mp hKc with h | h
      · exact hnK h
      · exact fresh.fresh n hleg (hfD n h)
    · -- a new leg of `W`
      rcases List.mem_append.mp hKc with h | h
      · exact fresh.fresh n (dat.blK_mem inv n h) (hfC n hC)
      · exact (List.nodup_append.mp ndF).2.2 n h n hC rfl
  · have h := fresh.letters_c₁ s
    show (pl.blC₁ s).map (fun n => (st.ltr n).1) = (pl.blD₁ s).map (fun n => (st.ltr n).1)
    have e₁ : (pl.blC₁ s).map (fun n => (st.ltr n).1) = ((pl.blC₁ s).map st.ltr).map Prod.fst := by
      rw [List.map_map]; rfl
    have e₂ : (pl.blD₁ s).map (fun n => (st.ltr n).1) = (((pl.blD₁ s).map st.ltr).map flipLetter).map Prod.fst := by
      rw [List.map_map, List.map_map]; rfl
    rw [e₁, e₂, h]

end RegionInner

end SymPlGH.Decision.Even.Open
