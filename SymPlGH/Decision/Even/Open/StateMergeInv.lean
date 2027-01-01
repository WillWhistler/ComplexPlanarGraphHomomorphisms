module

public import SymPlGH.Decision.Even.Open.StateMergeStep

/-!
# The records and the names after the merge of a white bigon

Lemma 14.5, Theorem 42.1 and Theorem 14.10 (the unshaded bigon): the state after the
merge (`OState.mgNext`) lists the vertices and the faces of the cut of the disk (`BigonAt.recInv` with `O₁ = F₁` and
`O₂ = F₂`, `MergeData.mg_records`): `x` and `y` lose the darts of the disk, `F₁` and `F₂` merge, the disk vanishes, and
every other list restricts. Its black corners have distinct names, never marks, and the summed names are the names of
its black corners (`MergeData.mg_cname_inj`, `MergeData.mg_cname_mark`, `MergeData.mg_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- The face pieces of pulled-back pieces are the pullbacks of the face pieces. -/
theorem facePieces_map_pullTo {E : Type} (f : E ↪ D) : ∀ ps : List (Piece D),
    facePieces (ps.map (Piece.pullTo f)) = (facePieces ps).map (pullList f)
  | [] => rfl
  | .face L :: ps => by simp only [List.map_cons, Piece.pullTo, facePieces, facePieces_map_pullTo f ps]
  | .tree m t :: ps => by simp only [List.map_cons, Piece.pullTo, facePieces, facePieces_map_pullTo f ps]

omit [Fintype D] [DecidableEq D] in
/-- The pullback of a list containing an image is nonempty. -/
theorem pullList_ne_nil_of_mem {E : Type} (f : E ↪ D) {L : List D} {x : D} (hx : x ∈ L) {e : E} (he : f e = x) :
    pullList f L ≠ [] := fun h => (pullList_eq_nil_iff f).mp h x hx e he

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- The mates of the two darts of the disk lie on `F₁` and `F₂` only. -/
theorem MergeData.mates_off {L : List D} (hL : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (st.S.right pl.d ∈ L → L = st.S.right pl.d :: pl.Fx) ∧
      (st.S.right (facePerm st.S pl.d) ∈ L → L = st.S.right (facePerm st.S pl.d) :: pl.Fy) :=
  ⟨fun h => inv.face_eq hL (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₁)) h List.mem_cons_self,
    fun h => inv.face_eq hL (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂)) h List.mem_cons_self⟩

include inv dat move in
/-- **The black faces after the merge** are the black faces of the cut. -/
theorem MergeData.mg_blacks_eq :
    (st.mgData Kt move).blacks = st.blacks.flatMap (move.facesAfter st.C (st.S.right pl.d :: pl.Fx)
      (st.S.right (facePerm st.S pl.d) :: pl.Fy) (facePieces st.pieces)) := by
  have ap := dat.blacks_apart inv
  have notOut : st.S.right (facePerm st.S pl.d) ∉ (facePieces st.pieces).flatten := (inv.face_parts).2.2.1 _
    (List.mem_flatten.mpr ⟨_, dat.mem_f₂, List.mem_cons_self⟩)
  have a₂ : st.S.right pl.d ∉ st.S.right (facePerm st.S pl.d) :: pl.Fy := fun h =>
    ap.1 ((dat.mates_off inv (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂))).1 h).symm
  have inB : ∀ L ∈ pl.restB, L ∈ st.blacks := fun L hL => by
    rw [dat.blacks]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL)
  have restE : ∀ L ∈ pl.restB, move.facesAfter st.C (st.S.right pl.d :: pl.Fx)
      (st.S.right (facePerm st.S pl.d) :: pl.Fy) (facePieces st.pieces) L = nonemptyPull (move.cut st.C).flag L :=
    fun L hL => move.facesAfter_other st.C
      (fun h => ap.2.1 ((dat.mates_off inv (List.mem_append_left _ (List.mem_append_left _ (inB L hL)))).1 h ▸ hL))
      (fun h => ap.2.2 ((dat.mates_off inv (List.mem_append_left _ (List.mem_append_left _ (inB L hL)))).2 h ▸ hL))
  rw [dat.blacks, List.flatMap_cons, List.flatMap_cons, move.facesAfter_first st.C List.mem_cons_self,
    ite_eq_right notOut, move.facesAfter_second st.C a₂ List.mem_cons_self, ite_eq_right notOut, List.nil_append,
    List.flatMap_congr restE, flatMap_nonemptyPull_eq_map _ fun L hL => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (inv.records.blackCycle L (inB L hL)).1.ne_nil
      exact pullList_ne_nil_of_all _ (List.ne_nil_of_mem hx) fun y hy => dat.surv_rest_faces inv move (.inl hL) hy]
  show ((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList (move.cut st.C).flag) = _
  rw [BigonAt.mergedFace, cutAt_head, cutAt_head]
  rfl

include inv dat move in
/-- The faces of the state other than the black ones lose no dart but those of the disk, which vanishes. -/
theorem MergeData.white_faces_after {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    move.facesAfter st.C (st.S.right pl.d :: pl.Fx) (st.S.right (facePerm st.S pl.d) :: pl.Fy)
      (facePieces st.pieces) L = if L = [pl.d, facePerm st.S pl.d] then [] else [pullList (move.cut st.C).flag L] := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  have c₁ : st.C.faceColour (st.S.right pl.d) = true := (inv.records.blackCycle _ dat.mem_f₁).2 _ List.mem_cons_self
  have c₂ : st.C.faceColour (st.S.right (facePerm st.S pl.d)) = true :=
    (inv.records.blackCycle _ dat.mem_f₂).2 _ List.mem_cons_self
  rw [move.facesAfter_other st.C (fun h => by rw [col _ h] at c₁; exact absurd c₁ (by decide))
    (fun h => by rw [col _ h] at c₂; exact absurd c₂ (by decide))]
  unfold nonemptyPull
  by_cases hB : L = [pl.d, facePerm st.S pl.d]
  · rw [ite_eq_left hB, hB, move.pullList_bigon st.C (dat.disk_cycle inv).1 List.mem_cons_self, ite_eq_left rfl]
  · rw [ite_eq_right hB]
    have hL' : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := by
      rcases List.mem_append.mp hL with h | h
      · rw [dat.whites, List.map_cons] at h
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hB
        · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L cyc.ne_nil
    rw [ite_eq_right (pullList_ne_nil_of_all _ (List.ne_nil_of_mem hx) fun y hy =>
      dat.surv_rest_faces inv move (.inr hL') hy)]

include inv dat move in
/-- **The inner white faces after the merge** are the inner white faces of the cut. -/
theorem MergeData.mg_whites_eq :
    (st.mgData Kt move).whites.map (·.ds) = (st.whites.map (·.ds)).flatMap (move.facesAfter st.C
      (st.S.right pl.d :: pl.Fx) (st.S.right (facePerm st.S pl.d) :: pl.Fy) (facePieces st.pieces)) := by
  rw [List.flatMap_congr fun L hL => dat.white_faces_after inv move (List.mem_append_left _ hL), dat.whites,
    List.map_cons, List.flatMap_cons, ite_eq_left rfl, List.nil_append]
  have hne : ∀ L ∈ pl.restW.map (·.ds), L ≠ [pl.d, facePerm st.S pl.d] := fun L hL e =>
    dat.disk_not_mem inv (e ▸ List.mem_append_left _ hL)
  rw [List.flatMap_congr fun L hL => ite_eq_right (hne L hL)]
  show ((st.mgWhitesD pl Kt).map fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)).map (·.ds) = _
  unfold OState.mgWhitesD
  simp only [List.map_map, List.flatMap_map]
  induction pl.restW with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The outer faces after the merge** are the outer faces of the cut. -/
theorem MergeData.mg_outers_eq :
    facePieces (st.mgData Kt move).pieces = (facePieces st.pieces).flatMap (move.facesAfter st.C
      (st.S.right pl.d :: pl.Fx) (st.S.right (facePerm st.S pl.d) :: pl.Fy) (facePieces st.pieces)) := by
  rw [List.flatMap_congr fun L hL => dat.white_faces_after inv move (List.mem_append_right _ hL)]
  have hne : ∀ L ∈ facePieces st.pieces, L ≠ [pl.d, facePerm st.S pl.d] := fun L hL e =>
    dat.disk_not_mem inv (e ▸ List.mem_append_right _ hL)
  rw [List.flatMap_congr fun L hL => ite_eq_right (hne L hL)]
  show facePieces (st.pieces.map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_map_pullTo]
  induction facePieces st.pieces with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih]

/-- A dart with a black corner lies on a white face. -/
theorem OState.root_colour (st : OState D) {x : D} (hx : st.black x = true) : st.C.faceColour x = false := by
  have flip := st.C.colour_at_next_vertex x
  change st.C.faceColour (st.S.left x) = true at hx
  rw [hx] at flip
  cases hc : st.C.faceColour x
  · rfl
  · rw [hc] at flip; exact absurd flip (by decide)

include inv dat move in
/-- **The vertex records after the merge** are the records of the cut, rooted at their first darts. -/
theorem MergeData.mg_verts_eq :
    (st.mgData Kt move).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts
        (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  obtain ⟨ez, hez⟩ := dat.surv_x inv move (List.mem_cons_self (a := st.mgKz pl) (l := pl.dsX))
  obtain ⟨eb, heb⟩ := dat.surv_y inv move (List.mem_cons_self (a := st.mgKb pl) (l := pl.dsY))
  have lists : restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      (st.mgX' pl :: st.mgY' pl :: pl.restV).map fun v => pullList (move.cut st.C).flag (v.root :: v.ds) := by
    rw [restrictLists, vertLists, List.map_map, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map,
      dat.verts]
    · rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      rw [dat.verts] at hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]
        exact pullList_ne_nil_of_mem (move.cut st.C).flag
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hez
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact pullList_ne_nil_of_mem (move.cut st.C).flag
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) heb
      · obtain ⟨e, he⟩ := dat.surv_rest inv move h List.mem_cons_self
        exact pullList_ne_nil_of_mem (move.cut st.C).flag List.mem_cons_self he
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · simp only [OState.mgData, List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList (move.cut st.C).flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black ((move.cut st.C).flag r) = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hl'
        simp only [OState.mgX'] at hl'
        rw [pullList_cons_out _ (fun e h => ((move.cut_flag_iff st.C _).mp ⟨e, h⟩).1 rfl),
          pullList_cons_out _ (fun e h =>
            ((move.cut_flag_iff st.C _).mp ⟨e, h.trans (dat.right_phi inv).symm⟩).2.2.2 rfl),
          ← hez, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [hez]
        exact dat.black_kz inv
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hl'
        simp only [OState.mgY'] at hl'
        rw [pullList_cons_out _ (fun e h => ((move.cut_flag_iff st.C _).mp ⟨e, h⟩).2.1 rfl),
          pullList_cons_out _ (fun e h => ((move.cut_flag_iff st.C _).mp ⟨e, h⟩).2.2.1 rfl),
          ← heb, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [heb]
        exact dat.black_kb inv
      · obtain ⟨e, he⟩ := dat.surv_rest inv move h List.mem_cons_self
        rw [← he, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [he]
        exact inv.root_black (dat.memRest h)
    show (!(move.cut st.C).colouring.faceColour r) = true
    rw [(move.cut st.C).faceColour r, st.root_colour head]
    rfl

include inv dat move in
/-- **The records after the merge.** -/
theorem MergeData.mg_records : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.mgData Kt move).verts.map fun v => (v.root, v.ds)) (st.mgData Kt move).blacks
    ((st.mgData Kt move).whites.map (·.ds)) (facePieces (st.mgData Kt move).pieces) := by
  rw [dat.mg_verts_eq inv move, dat.mg_blacks_eq inv move, dat.mg_whites_eq inv move, dat.mg_outers_eq inv move]
  exact move.recInv st.C inv.records (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₁)) List.mem_cons_self
    (List.mem_append_left _ (List.mem_append_left _ dat.mem_f₂)) List.mem_cons_self

end Records

/-! ### The names after the merge -/

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The names after the merge**: the deleted `P` takes the name of the surviving `P`, the deleted `Q` that of the
surviving `Q`, every other corner keeps its name. -/
theorem MergeData.mgCname_cases (x : D) :
    (x = st.mgKz pl ∧ st.mgCname pl x = st.cname pl.d) ∨
      (x = st.mgKb pl ∧ st.mgCname pl x = st.cname (facePerm st.S pl.d)) ∨
        (x ≠ st.mgKz pl ∧ x ≠ st.mgKb pl ∧ st.mgCname pl x = st.cname x) := by
  have hzb := dat.kz_ne_kb inv
  by_cases h₁ : x = st.mgKz pl
  · refine .inl ⟨h₁, ?_⟩
    rw [h₁]
    unfold OState.mgCname
    rw [Function.update_self]
  by_cases h₂ : x = st.mgKb pl
  · refine .inr (.inl ⟨h₂, ?_⟩)
    rw [h₂]
    unfold OState.mgCname
    rw [Function.update_of_ne hzb.symm, Function.update_self]
  · exact .inr (.inr ⟨h₁, h₂, st.mgCname_off pl h₁ h₂⟩)

include inv dat move in
/-- **The black corners after the merge have distinct names.** -/
theorem MergeData.mg_cname_inj : ∀ e e', (st.mgNext Kt move).black e = true → (st.mgNext Kt move).black e' = true →
    (st.mgNext Kt move).cname e = (st.mgNext Kt move).cname e' → e = e' := by
  intro e e' he he' hname
  rw [OState.mgNext, OState.onCut_black] at he he'
  change st.mgCname pl ((move.cut st.C).flag e) = st.mgCname pl ((move.cut st.C).flag e') at hname
  have names := dat.names_ne inv
  have bd := dat.black_d inv
  have be := dat.black_e inv
  have gone : ∀ e₀ : (move.cut st.C).Dart, (move.cut st.C).flag e₀ ≠ pl.d ∧
      (move.cut st.C).flag e₀ ≠ facePerm st.S pl.d := fun e₀ =>
    ⟨((move.cut_flag_iff st.C _).mp ⟨e₀, rfl⟩).1, ((move.cut_flag_iff st.C _).mp ⟨e₀, rfl⟩).2.1⟩
  have inj := (move.cut st.C).flag.injective
  rcases dat.mgCname_cases inv ((move.cut st.C).flag e) with ⟨h₁, n₁⟩ | ⟨h₁, n₁⟩ | ⟨-, -, n₁⟩ <;>
    rcases dat.mgCname_cases inv ((move.cut st.C).flag e') with ⟨h₂, n₂⟩ | ⟨h₂, n₂⟩ | ⟨-, -, n₂⟩ <;>
    rw [n₁, n₂] at hname
  · exact inj (h₁.trans h₂.symm)
  · exact absurd hname names.2.1
  · exact absurd (inv.cname_inj _ _ bd he' hname).symm (gone e').1
  · exact absurd hname.symm names.2.1
  · exact inj (h₁.trans h₂.symm)
  · exact absurd (inv.cname_inj _ _ be he' hname).symm (gone e').2
  · exact absurd (inv.cname_inj _ _ he bd hname) (gone e).1
  · exact absurd (inv.cname_inj _ _ he be hname) (gone e).2
  · exact inj (inv.cname_inj _ _ he he' hname)

include inv dat move in
/-- **The black corners after the merge are not named as marks.** -/
theorem MergeData.mg_cname_mark : ∀ e, (st.mgNext Kt move).black e = true →
    (st.mgNext Kt move).cname e ≠ markOne ∧ (st.mgNext Kt move).cname e ≠ markTwo := by
  intro e he
  rw [OState.mgNext, OState.onCut_black] at he
  change st.mgCname pl ((move.cut st.C).flag e) ≠ markOne ∧ st.mgCname pl ((move.cut st.C).flag e) ≠ markTwo
  rcases dat.mgCname_cases inv ((move.cut st.C).flag e) with ⟨-, n⟩ | ⟨-, n⟩ | ⟨-, -, n⟩ <;> rw [n]
  · exact inv.cname_mark _ (dat.black_d inv)
  · exact inv.cname_mark _ (dat.black_e inv)
  · exact inv.cname_mark _ he

include inv dat move in
/-- **The summed names after the merge** are the names of the corners of the black faces after the merge. -/
theorem MergeData.mg_corners : (st.mgNext Kt move).corners.Perm ((st.mgNext Kt move).blacks.flatten.map
    fun e => (st.mgNext Kt move).cname ((st.mgNext Kt move).S.right e)) := by
  obtain ⟨⟨Fx', hFx, offx⟩, ⟨Fy', hFy, offy⟩, offr⟩ := dat.hosts_off inv
  obtain ⟨memx, memy, memr⟩ := dat.hosts_mem
  have names := dat.names_ne inv
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  set M := pl.Fx ++ pl.Fy ++ pl.restB.flatten with hM
  have survM : ∀ x ∈ M, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact dat.surv_hosts inv move h
    · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
      exact dat.surv_rest_faces inv move (.inl hL) hxL
  have rhs : (st.mgNext Kt move).blacks.flatten.map (fun e => (st.mgNext Kt move).cname
      ((st.mgNext Kt move).S.right e)) = M.map fun x => st.mgCname pl (st.S.right x) := by
    change (((pl.Fx ++ pl.Fy) :: pl.restB).map (pullList (move.cut st.C).flag)).flatten.map
      (fun e => st.mgCname pl ((move.cut st.C).flag ((move.cut st.C).map.right e))) = _
    rw [flatten_map_pullList, List.flatten_cons, ← map_pullList_of_surv (move.cut st.C).flag
      (fun x => st.mgCname pl (st.S.right x)) survM]
    refine List.map_congr_left fun e _ => ?_
    rw [(move.cut st.C).mate e]
  rw [rhs]
  change ((st.corners.erase (st.cname (st.mgKz pl))).erase (st.cname (st.mgKb pl))).Perm _
  -- the darts of `M` are darts of black faces other than the mates of the disk
  have inBlk : ∀ x ∈ M, x ∈ st.blacks.flatten := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact memx x h
      · exact memy x h
    · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
      exact memr L hL x hxL
  have flatEq : st.blacks.flatten = st.S.right pl.d :: (pl.Fx ++ (st.S.right (facePerm st.S pl.d) :: pl.Fy ++
      pl.restB.flatten)) := by
    rw [dat.blacks]
    simp only [List.flatten_cons, List.cons_append]
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have ndM : M.Nodup := by
    rw [flatEq] at flat
    have h₁ := (List.nodup_cons.mp flat).2
    rw [← List.append_assoc] at h₁
    have h₂ := (List.nodup_append.mp h₁)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp h₂.1).1,
      (List.nodup_cons.mp (List.nodup_append.mp h₂.1).2.1).2, fun a ha b hb e => (List.nodup_append.mp h₂.1).2.2 a ha b
        (List.mem_cons_of_mem _ hb) e⟩, h₂.2.1, fun a ha b hb e => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact h₂.2.2 a (List.mem_append_left _ ha) b hb e
    · exact h₂.2.2 a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) b hb e
  -- the names read along `M`
  have kbIn : st.S.right (st.mgKb pl) ∈ M := by
    rw [hM, hFx]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have kzIn : st.S.right (st.mgKz pl) ∈ M := by
    rw [hM, hFy]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  have offM : ∀ x ∈ M, x ≠ st.S.right (st.mgKz pl) → x ≠ st.S.right (st.mgKb pl) →
      st.mgCname pl (st.S.right x) = st.cname (st.S.right x) ∧ st.cname (st.S.right x) ≠ st.cname (st.mgKz pl) ∧
        st.cname (st.S.right x) ≠ st.cname (st.mgKb pl) := fun x hx h₁ h₂ =>
    inv.mgName_off (inBlk x hx) h₁ h₂ (dat.black_kz inv) (dat.black_kb inv)
  have gb : st.mgCname pl (st.S.right (st.S.right (st.mgKb pl))) = st.cname (facePerm st.S pl.d) := by
    rw [inv']
    rcases dat.mgCname_cases inv (st.mgKb pl) with ⟨h, -⟩ | ⟨-, n⟩ | ⟨-, h, -⟩
    · exact absurd h.symm (dat.kz_ne_kb inv)
    · exact n
    · exact absurd rfl h
  have gz : st.mgCname pl (st.S.right (st.S.right (st.mgKz pl))) = st.cname pl.d := by
    rw [inv']
    rcases dat.mgCname_cases inv (st.mgKz pl) with ⟨-, n⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
    · exact n
    · exact absurd h (dat.kz_ne_kb inv)
    · exact absurd rfl h
  -- the names along `M` are distinct
  have injM : ∀ x ∈ M, ∀ z ∈ M, st.mgCname pl (st.S.right x) = st.mgCname pl (st.S.right z) → x = z := by
    have blk : ∀ x ∈ M, st.black (st.S.right x) = true := fun x hx => inv.right_black (List.mem_flatten.mp (inBlk x hx))
    have notd : ∀ x ∈ M, st.S.right x ≠ pl.d ∧ st.S.right x ≠ facePerm st.S pl.d := fun x hx => by
      obtain ⟨e, he⟩ := survM x hx
      have := (move.cut_flag_iff st.C x).mp ⟨e, he⟩
      exact ⟨fun h => this.2.2.1 (by rw [← h, inv']), fun h => this.2.2.2 (by rw [← h, inv'])⟩
    intro x hx z hz h
    apply st.S.right.injective
    rcases dat.mgCname_cases inv (st.S.right x) with ⟨h₁, n₁⟩ | ⟨h₁, n₁⟩ | ⟨-, -, n₁⟩ <;>
      rcases dat.mgCname_cases inv (st.S.right z) with ⟨h₂, n₂⟩ | ⟨h₂, n₂⟩ | ⟨-, -, n₂⟩ <;> rw [n₁, n₂] at h
    · exact h₁.trans h₂.symm
    · exact absurd h names.2.1
    · exact absurd (inv.cname_inj _ _ (dat.black_d inv) (blk z hz) h).symm (notd z hz).1
    · exact absurd h.symm names.2.1
    · exact h₁.trans h₂.symm
    · exact absurd (inv.cname_inj _ _ (dat.black_e inv) (blk z hz) h).symm (notd z hz).2
    · exact absurd (inv.cname_inj _ _ (blk x hx) (dat.black_d inv) h) (notd x hx).1
    · exact absurd (inv.cname_inj _ _ (blk x hx) (dat.black_e inv) h) (notd x hx).2
    · exact inv.cname_inj _ _ (blk x hx) (blk z hz) h
  have ndC := inv.corners_nodup
  refine (List.perm_ext_iff_of_nodup ((ndC.erase _).erase _) (ndM.map_on injM)).mpr fun y => ?_
  rw [(ndC.erase _).mem_erase_iff, ndC.mem_erase_iff, inv.corners.mem_iff, flatEq, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨hyb, hyz, x, hx, rfl⟩
    rcases List.mem_cons.mp hx with h | h
    · refine ⟨st.S.right (st.mgKz pl), kzIn, ?_⟩
      rw [gz, h, inv']
    rcases List.mem_append.mp h with h | h
    · by_cases h₂ : x = st.S.right (st.mgKb pl)
      · rw [h₂, inv'] at hyb
        exact absurd rfl hyb
      · by_cases h₁ : x = st.S.right (st.mgKz pl)
        · rw [h₁, inv'] at hyz
          exact absurd rfl hyz
        · exact ⟨x, List.mem_append_left _ (List.mem_append_left _ h), (offM x (List.mem_append_left _
            (List.mem_append_left _ h)) h₁ h₂).1⟩
    rw [List.cons_append] at h
    rcases List.mem_cons.mp h with h | h
    · refine ⟨st.S.right (st.mgKb pl), kbIn, ?_⟩
      rw [gb, h, inv']
    have hxM : x ∈ M := by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h
    by_cases h₂ : x = st.S.right (st.mgKb pl)
    · rw [h₂, inv'] at hyb
      exact absurd rfl hyb
    · by_cases h₁ : x = st.S.right (st.mgKz pl)
      · rw [h₁, inv'] at hyz
        exact absurd rfl hyz
      · exact ⟨x, hxM, (offM x hxM h₁ h₂).1⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases h₂ : x = st.S.right (st.mgKb pl)
    · rw [h₂, gb]
      exact ⟨names.2.2.2.2.2, names.2.2.2.1.symm, st.S.right (facePerm st.S pl.d),
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)), by rw [inv']⟩
    by_cases h₁ : x = st.S.right (st.mgKz pl)
    · rw [h₁, gz]
      exact ⟨names.2.2.1, names.1, st.S.right pl.d, List.mem_cons_self, by rw [inv']⟩
    obtain ⟨n₀, n₁, n₂⟩ := offM x hx h₁ h₂
    rw [n₀]
    refine ⟨n₂, n₁, x, ?_, rfl⟩
    rw [← flatEq]
    exact inBlk x hx

end Names

end SymPlGH.Decision.Even.Open
