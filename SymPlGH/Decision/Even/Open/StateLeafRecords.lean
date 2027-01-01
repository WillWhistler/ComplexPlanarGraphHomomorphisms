module

public import SymPlGH.Decision.Even.Open.StateLeafValue
public import SymPlGH.Decision.Even.Open.RecInvLeaf

/-!
# The records and the names after the move of a folded white petal

Lemma 14.5, Theorem 42.1 and Lemma 14.11 (the unshaded leaf with repeated host): the state after the move
(`OState.lpNext`) lists the vertices and the faces of the cut of the leaf
(`LeafAt.recInv`, `LeafData.lp_records`): the hub loses the two darts of the petal and is rooted at `P_i`, the vertex
`u` and the petal vanish, `F` loses the two edges of `u`, and every other list restricts. Its black corners have
distinct names, never marks, and the summed names are the names of its black corners: the merged corner at `P_i`
takes the name of `P_j`, and the names of `P_i` and of the corner of `u` leave (`LeafData.lp_cname_inj`,
`LeafData.lp_cname_mark`, `LeafData.lp_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The names after the move**: the merged corner at `P_i` takes the name of `P_j`, every other corner keeps its
name. -/
theorem OState.lpCname_cases (st : OState D) (pl : LeafPlan D) (x : D) :
    (x = st.lpKi pl ∧ st.lpCname pl x = st.cname (st.lpR₂ pl)) ∨ (x ≠ st.lpKi pl ∧ st.lpCname pl x = st.cname x) := by
  by_cases h : x = st.lpKi pl
  · refine .inl ⟨h, ?_⟩
    rw [h]
    unfold OState.lpCname
    rw [Function.update_self]
  · exact .inr ⟨h, st.lpCname_off pl h⟩

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- **The darts of the other black faces survive.** -/
theorem LeafData.surv_restB {L : List D} (hL : L ∈ pl.restB) {x : D} (hx : x ∈ L) :
    ∃ e, (move.cut st.C).flag e = x := by
  have hLb : L ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hL
  have hnd := (inv.blacks_unique).1
  rw [dat.blacks] at hnd
  refine dat.surv_face inv move (List.mem_append_left _ (List.mem_append_left _ hLb))
    (fun e => (List.nodup_cons.mp hnd).1 (e ▸ hL)) (fun e => ?_) hx
  have h₁ : st.lpR₂ pl ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, hLb, by rw [e]; simp⟩
  exact (inv.face_parts).2.1 _ h₁ (List.mem_flatten.mpr ⟨_, dat.memP, by simp⟩)

include inv dat move in
/-- **The vertex records after the move** are the records of the cut, rooted at their first darts. -/
theorem LeafData.lp_verts_eq :
    (st.lpData Kt move).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts
        (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) := by
  have keep := fun e => (move.cut_flag_iff st.C ((move.cut st.C).flag e)).mp ⟨e, rfl⟩
  have eH : pullList (move.cut st.C).flag ((st.lpH pl).root :: (st.lpH pl).ds) =
      pullList (move.cut st.C).flag ((st.lpH' pl).root :: (st.lpH' pl).ds) := by
    show pullList _ (st.S.right (st.S.left pl.d) :: st.S.right pl.d :: st.lpKi pl :: pl.dsH) =
      pullList _ (st.lpKi pl :: pl.dsH)
    rw [pullList_cons_out _ fun e h => (keep e).2.2.2 h, pullList_cons_out _ fun e h => (keep e).2.2.1 h]
  have eU : pullList (move.cut st.C).flag ((st.lpU pl).root :: (st.lpU pl).ds) = [] :=
    move.pullList_leaf st.C (dat.cycU inv) List.mem_cons_self
  obtain ⟨eki, heki⟩ := dat.surv_hub inv move (List.mem_cons_self (a := st.lpKi pl) (l := pl.dsH))
  have neH : pullList (move.cut st.C).flag ((st.lpH' pl).root :: (st.lpH' pl).ds) ≠ [] :=
    pullList_ne_nil_of_mem _ List.mem_cons_self heki
  have e0 : vertLists (st.verts.map fun v => (v.root, v.ds)) =
      (st.lpH pl :: st.lpU pl :: pl.restV).map fun v => v.root :: v.ds := by
    rw [vertLists, List.map_map, dat.verts]
    rfl
  have hH : nonemptyPull (move.cut st.C).flag ((st.lpH pl).root :: (st.lpH pl).ds) =
      [pullList (move.cut st.C).flag ((st.lpH' pl).root :: (st.lpH' pl).ds)] := by
    unfold nonemptyPull
    rw [eH, ite_eq_right neH]
  have hU : nonemptyPull (move.cut st.C).flag ((st.lpU pl).root :: (st.lpU pl).ds) = [] := by
    unfold nonemptyPull
    rw [ite_eq_left eU]
  have lists : restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds))) =
      (st.lpH' pl :: pl.restV).map fun v => pullList (move.cut st.C).flag (v.root :: v.ds) := by
    rw [restrictLists, e0, List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, hH, hU,
      List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map, List.map_cons]
    · rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
      obtain ⟨e, he⟩ := dat.surv_rest inv move hv List.mem_cons_self
      exact pullList_ne_nil_of_mem _ List.mem_cons_self he
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · simp only [OState.lpData, List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    replace hl' : pullList (move.cut st.C).flag (v.root :: v.ds) = r :: rest' := hl'
    have head : st.black ((move.cut st.C).flag r) = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h] at hl'
        change pullList _ (st.lpKi pl :: pl.dsH) = r :: rest' at hl'
        rw [← heki, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [heki]
        exact dat.black_ki inv
      · obtain ⟨e, he⟩ := dat.surv_rest inv move h List.mem_cons_self
        rw [← he, pullList_cons_image] at hl'
        obtain ⟨rfl, -⟩ := List.cons.inj hl'
        rw [he]
        exact inv.root_black (dat.memRest h)
    show (!(move.cut st.C).colouring.faceColour r) = true
    rw [(move.cut st.C).faceColour r, st.root_colour head]
    rfl

include inv dat move in
/-- **The black faces after the move** are the black faces of the cut: `F` without the two edges of `u`. -/
theorem LeafData.lp_blacks_eq : (st.lpData Kt move).blacks = restrictLists (move.cut st.C).flag st.blacks := by
  have keep := fun e => (move.cut_flag_iff st.C ((move.cut st.C).flag e)).mp ⟨e, rfl⟩
  have eF : pullList (move.cut st.C).flag (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) =
      pullList (move.cut st.C).flag pl.Fr := by
    rw [pullList_cons_out _ fun e h => (keep e).2.2.1 h, pullList_cons_out _ fun e h => (keep e).2.1 h]
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  have hmem : st.S.right (st.lpKi pl) ∈ pl.Fr := by rw [hFr]; simp
  have neF : pullList (move.cut st.C).flag pl.Fr ≠ [] := by
    obtain ⟨e, he⟩ := dat.surv_Fr inv move hmem
    exact pullList_ne_nil_of_mem _ hmem he
  have hF : nonemptyPull (move.cut st.C).flag (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) =
      [pullList (move.cut st.C).flag pl.Fr] := by
    unfold nonemptyPull
    rw [eF, ite_eq_right neF]
  show (pl.Fr :: pl.restB).map (pullList (move.cut st.C).flag) = _
  rw [restrictLists, dat.blacks, List.flatMap_cons, hF, flatMap_nonemptyPull_eq_map _ fun L hL => ?_]
  · rfl
  · have hLb : L ∈ st.blacks := by rw [dat.blacks]; exact List.mem_cons_of_mem _ hL
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (inv.records.blackCycle L hLb).1.ne_nil
    obtain ⟨e, he⟩ := dat.surv_restB inv move hL hx
    exact pullList_ne_nil_of_mem _ hx he

include inv dat move in
/-- **The inner white faces after the move** are the inner white faces of the cut: the petal vanishes. -/
theorem LeafData.lp_whites_eq : (st.lpData Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) := by
  have hP : nonemptyPull (move.cut st.C).flag [st.lpR₂ pl, pl.d] = [] := by
    unfold nonemptyPull
    rw [ite_eq_left (move.pullList_petal st.C (dat.petalCycle inv).1
      (List.mem_cons_of_mem _ List.mem_cons_self))]
  rw [restrictLists, dat.whites, List.map_cons, List.flatMap_cons]
  show (((st.lpWhitesD pl Kt).map fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)).map (·.ds)) = _
  rw [hP, List.nil_append, flatMap_nonemptyPull_eq_map _ fun L hL => ?_]
  · unfold OState.lpWhitesD
    simp only [List.map_map]
    rfl
  · have hL' : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ hL
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (inv.white_face (dat.rest_mem hL')).1.ne_nil
    obtain ⟨e, he⟩ := dat.surv_restFaces inv move hL' hx
    exact pullList_ne_nil_of_mem _ hx he

include inv dat move in
/-- **The outer faces after the move** are the outer faces of the cut. -/
theorem LeafData.lp_outers_eq :
    facePieces (st.lpData Kt move).pieces = restrictLists (move.cut st.C).flag (facePieces st.pieces) := by
  show facePieces (st.pieces.map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_map_pullTo, restrictLists, flatMap_nonemptyPull_eq_map _ fun L hL => ?_]
  have hL' : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hL
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (inv.white_face (dat.rest_mem hL')).1.ne_nil
  obtain ⟨e, he⟩ := dat.surv_restFaces inv move hL' hx
  exact pullList_ne_nil_of_mem _ hx he

include inv dat move in
/-- **The records after the move.** -/
theorem LeafData.lp_records : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.lpData Kt move).verts.map fun v => (v.root, v.ds)) (st.lpData Kt move).blacks
    ((st.lpData Kt move).whites.map (·.ds)) (facePieces (st.lpData Kt move).pieces) := by
  rw [dat.lp_verts_eq inv move, dat.lp_blacks_eq inv move, dat.lp_whites_eq inv move, dat.lp_outers_eq inv move]
  exact move.recInv st.C inv.records

end Records

/-! ### The names after the move -/

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- **The black corners after the move have distinct names.** -/
theorem LeafData.lp_cname_inj : ∀ e e', (st.lpNext Kt move).black e = true → (st.lpNext Kt move).black e' = true →
    (st.lpNext Kt move).cname e = (st.lpNext Kt move).cname e' → e = e' := by
  intro e e' he he' hname
  rw [OState.lpNext, OState.onCut_black] at he he'
  change st.lpCname pl ((move.cut st.C).flag e) = st.lpCname pl ((move.cut st.C).flag e') at hname
  have gone : ∀ e₀ : (move.cut st.C).Dart, (move.cut st.C).flag e₀ ≠ st.lpR₂ pl :=
    fun e₀ => ((move.cut_flag_iff st.C _).mp ⟨e₀, rfl⟩).2.2.2
  have inj := (move.cut st.C).flag.injective
  have br := dat.black_r₂ inv
  rcases st.lpCname_cases pl ((move.cut st.C).flag e) with ⟨h₁, n₁⟩ | ⟨-, n₁⟩ <;>
    rcases st.lpCname_cases pl ((move.cut st.C).flag e') with ⟨h₂, n₂⟩ | ⟨-, n₂⟩ <;>
    rw [n₁, n₂] at hname
  · exact inj (h₁.trans h₂.symm)
  · exact absurd (inv.cname_inj _ _ br he' hname).symm (gone e')
  · exact absurd (inv.cname_inj _ _ he br hname) (gone e)
  · exact inj (inv.cname_inj _ _ he he' hname)

include inv dat move in
/-- **The black corners after the move are not named as marks.** -/
theorem LeafData.lp_cname_mark : ∀ e, (st.lpNext Kt move).black e = true →
    (st.lpNext Kt move).cname e ≠ markOne ∧ (st.lpNext Kt move).cname e ≠ markTwo := by
  intro e he
  rw [OState.lpNext, OState.onCut_black] at he
  change st.lpCname pl ((move.cut st.C).flag e) ≠ markOne ∧ st.lpCname pl ((move.cut st.C).flag e) ≠ markTwo
  rcases st.lpCname_cases pl ((move.cut st.C).flag e) with ⟨-, n⟩ | ⟨-, n⟩ <;> rw [n]
  · exact inv.cname_mark _ (dat.black_r₂ inv)
  · exact inv.cname_mark _ he

include inv dat move in
/-- **The summed names after the move** are the names of the corners of the black faces after the move: those of
`P_i` and of the corner of `u` leave, and the merged corner at `P_i` reads the name of `P_j`. -/
theorem LeafData.lp_corners : (st.lpNext Kt move).corners.Perm ((st.lpNext Kt move).blacks.flatten.map
    fun e => (st.lpNext Kt move).cname ((st.lpNext Kt move).S.right e)) := by
  obtain ⟨Fr', hFr⟩ := dat.shapeF inv
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  set M := pl.Fr ++ pl.restB.flatten with hM
  have survM : ∀ x ∈ M, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact dat.surv_Fr inv move h
    · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
      exact dat.surv_restB inv move hL hxL
  have rhs : (st.lpNext Kt move).blacks.flatten.map (fun e => (st.lpNext Kt move).cname
      ((st.lpNext Kt move).S.right e)) = M.map fun x => st.lpCname pl (st.S.right x) := by
    change ((pl.Fr :: pl.restB).map (pullList (move.cut st.C).flag)).flatten.map
      (fun e => st.lpCname pl ((move.cut st.C).flag ((move.cut st.C).map.right e))) = _
    rw [flatten_map_pullList, List.flatten_cons, ← map_pullList_of_surv (move.cut st.C).flag
      (fun x => st.lpCname pl (st.S.right x)) survM]
    refine List.map_congr_left fun e _ => ?_
    rw [(move.cut st.C).mate e]
  rw [rhs]
  change ((st.corners.erase (st.cname (st.lpKi pl))).erase (st.cname pl.d)).Perm _
  -- the darts of `F` after `left d`, but the last, and of the other black faces turn into corners other than `P_i`
  have ndF := (inv.records.blackCycle _ dat.memF).1.nodup
  rw [hFr] at ndF
  have nd₃ := List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp ndF).2).2
  have offF : ∀ x ∈ Fr', st.S.right x ≠ st.lpKi pl := fun x hx h =>
    nd₃.2.2 x hx _ (List.mem_singleton_self _) (by rw [← h, inv'])
  have offB : ∀ x ∈ pl.restB.flatten, st.S.right x ≠ st.lpKi pl := fun x hx h => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.restB_notF inv hL hxL (by rw [hFr, ← h, inv']; simp)
  have hN : M.map (fun x => st.lpCname pl (st.S.right x)) =
      Fr'.map (fun x => st.cname (st.S.right x)) ++ [st.cname (st.lpR₂ pl)] ++
        pl.restB.flatten.map (fun x => st.cname (st.S.right x)) := by
    rw [hM, hFr, List.map_append, List.map_append, List.map_singleton,
      List.map_congr_left fun x hx => st.lpCname_off pl (offF x hx),
      List.map_congr_left fun x hx => st.lpCname_off pl (offB x hx), inv']
    unfold OState.lpCname
    rw [Function.update_self]
  have hold : st.corners.Perm (st.cname (st.lpKi pl) :: st.cname pl.d ::
      (Fr'.map (fun x => st.cname (st.S.right x)) ++ [st.cname (st.lpR₂ pl)] ++
        pl.restB.flatten.map (fun x => st.cname (st.S.right x)))) := by
    refine inv.corners.trans ?_
    rw [dat.blacks, hFr]
    simp only [List.flatten_cons, List.cons_append, List.map_cons, List.map_append]
    rw [inv', inv' (st.lpKi pl)]
    change (st.cname pl.d :: st.cname (st.lpR₂ pl) :: (Fr'.map (fun x => st.cname (st.S.right x)) ++
      [st.cname (st.lpKi pl)] ++ pl.restB.flatten.map (fun x => st.cname (st.S.right x)))).Perm _
    exact List.perm_iff_count.mpr fun n => by
      simp only [List.count_cons, List.count_append]
      omega
  rw [hN]
  have h₁ := hold.erase (st.cname (st.lpKi pl))
  rw [List.erase_cons_head] at h₁
  have h₂ := h₁.erase (st.cname pl.d)
  rw [List.erase_cons_head] at h₂
  exact h₂

end Names

end SymPlGH.Decision.Even.Open
