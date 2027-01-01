module

public import SymPlGH.Decision.Even.Open.StateBOInv

/-!
# The marks after an outer black bigon

Lemma 14.5 (the separating bigon: each side of the bigon carries a marked vertex) and Theorem 42.1 (the
outer region is read from the marks), on the open state with the outer face of the bigon (`BOFace`) or the data
`BOData`. Each side of `O` reads a
mark after the move: a marked vertex on the side (`OuterBigonAt.cut_side_marked`) reads its mark on an outer face of
its component after the move (`OState.mark_read`), which is the face of that side (one outer face per component;
`BOFace.side_mark`, `BOData.side_mark`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section MarksFace

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {A : List D} (dat : BOFace st pl A)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **A side of the outer face reads a mark after BO**, for a state after the move with the records and the trees of
the cut whose marked darts are those of the cut and in which the side is an outer face: a marked vertex on the side
(`OuterBigonAt.cut_side_marked`) reads its mark on an outer face of its component (`OState.mark_read`), which is the
face of that side (one outer face per component). -/
theorem BOFace.side_mark {ps : List (Piece D)} {om : List ℕ → ℂ}
    (records : RecInv (move.cut st.C).map (move.cut st.C).colouring
      ((st.bbDataG pl Kt (move.cut st.C) st.whites ps om).verts.map fun v => (v.root, v.ds))
      (st.bbDataG pl Kt (move.cut st.C) st.whites ps om).blacks
      ((st.bbDataG pl Kt (move.cut st.C) st.whites ps om).whites.map (·.ds))
      (facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites ps om).pieces))
    (sel : OpenSelectorData (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).S
      (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).C (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).OuterP
      (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).markedP)
    (items : ∀ v ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).verts,
      v.tree.items = (v.ds.map (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).cornerItems).flatten)
    (marked : ∀ e, (move.cut st.C).MarkedOf st.markedP e →
      (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).markedP e)
    {F : List D} (hF : F = A ∨ F = pl.w₂ :: pl.L₂) (hne : F ≠ [])
    (hFmem : pullList (move.cut st.C).flag F ∈ facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites ps om).pieces) :
    ∃ m, (m = markOne ∨ m = markTwo) ∧ Sum.inr m ∈ (st.bbDeco pl Kt).reading F := by
  -- a dart of the side and its survivor
  obtain ⟨f₀, Ft, hFt⟩ : ∃ f₀ Ft, F = f₀ :: Ft := by
    cases F with
    | nil => exact absurd rfl hne
    | cons f₀ Ft => exact ⟨f₀, Ft, rfl⟩
  have survF : ∀ x ∈ F, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    rcases hF with h | h
    · exact dat.surv_side inv move.bbCut (.inl (h ▸ hx))
    · exact dat.surv_side inv move.bbCut (.inr (h ▸ hx))
  have f₀F : f₀ ∈ F := by rw [hFt]; exact List.mem_cons_self
  obtain ⟨e₀, he₀⟩ := survF f₀ f₀F
  -- the side lies in the component of the bigon
  have inO : ∀ x ∈ F, x ∈ st.boOuter pl A := fun x hx => by
    unfold OState.boOuter
    rcases hF with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (h ▸ hx))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ hx)))
  have link : st.S.Connected ((move.cut st.C).flag e₀) pl.e₁ := by
    rw [he₀]
    have face : (st.S.left * st.S.right).SameCycle f₀ (st.S.right pl.e₁) :=
      (dat.cycO inv).1.sameCycle_of_mem (inO f₀ f₀F) (by unfold OState.boOuter; exact List.mem_cons_self)
    exact Relation.EqvGen.trans _ _ _ (st.S.connected_of_mul_sameCycle face)
      (Relation.EqvGen.rel _ _ (Or.inr (st.C.pairInvolutive pl.e₁)))
  -- a marked vertex in the side after the move
  obtain ⟨g, conn, hg⟩ := move.cut_side_marked st.C inv.sel e₀ link
  obtain ⟨v, hv, hgv, hmv⟩ := marked g ((move.cut_markedOf_iff st.C inv.sel g).mpr hg)
  obtain ⟨m, hm, hvm⟩ : ∃ m, (m = markOne ∨ m = markTwo) ∧ Sum.inr m ∈ v.tree.items := by
    rcases hmv with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, h⟩
  -- its mark is read by an outer face after the move
  obtain ⟨z, hz, L, hL, hzL, hmL⟩ :=
    (st.bbNextG pl Kt (move.cut st.C) st.whites ps om).mark_read records items (BBCore.bb_cname_mark inv)
      (dat.bo_inner_marks inv move) hv hm hvm
  -- that face is the side
  have cycV := records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have gz : (move.cut st.C).map.Connected g z := by
    have hg' : g ∈ v.root :: v.ds := by
      rcases hgv with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    exact (move.cut st.C).map.connected_of_left_sameCycle
      (Equiv.Perm.sameCycle_inv.mp (cycV.sameCycle_of_mem hg' (List.mem_cons_of_mem _ hz)))
  have reach : (move.cut st.C).map.Connected e₀ ((move.cut st.C).map.right z) :=
    Relation.EqvGen.trans _ _ _ conn (Relation.EqvGen.trans _ _ _ gz (Relation.EqvGen.rel _ _ (Or.inr rfl)))
  have e₀F' : e₀ ∈ pullList (move.cut st.C).flag F := (mem_pullList _).mpr (by rw [he₀]; exact f₀F)
  have same := sel.outerUnique _ _ ⟨L, hL, hzL⟩ ⟨_, hFmem, e₀F'⟩ (Relation.EqvGen.symm _ _ reach)
  have e₀L : e₀ ∈ L := ((records.outerCycle L hL).1).mem_of_sameCycle hzL same
  have hLF : L = pullList (move.cut st.C).flag F :=
    eq_of_mem_of_flatten_nodup records.faceNodup (List.mem_append_right _ hL) (List.mem_append_right _ hFmem)
      e₀L e₀F'
  rw [hLF, OState.bbNext_reading, pullList_map_of_surv _ survF] at hmL
  exact ⟨m, hm, hmL⟩

end MarksFace

section Marks

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **Each side of the outer face reads a mark after BO.** -/
theorem BOData.side_mark {F : List D} (hF : F = pl.w₁ :: pl.L₁ ∨ F = pl.w₂ :: pl.L₂) :
    ∃ m, (m = markOne ∨ m = markTwo) ∧ Sum.inr m ∈ (st.bbDeco pl Kt).reading F := by
  have hFmem : pullList (move.cut st.C).flag F ∈
      facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) st.outerMap).pieces := by
    refine (dat.outers_perm inv move (ws := st.whites) (om := st.outerMap)).mem_iff.mp ?_
    refine List.mem_flatMap.mpr ⟨st.boO pl, mem_facePieces dat.piece, ?_⟩
    rw [dat.facesAfter_O inv move]
    rcases hF with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
  exact dat.toFace.side_mark inv move (ps := st.boPieces pl Kt) (om := st.outerMap) (dat.bo_records inv move)
    (dat.bo_sel inv move) (dat.bb_items inv move.bbCut)
    (fun e h => (dat.bo_marked_iff inv move e).mpr h) hF
    (by rcases hF with rfl | rfl <;> exact List.cons_ne_nil _ _) hFmem

include inv dat in
/-- **The rights read by the outer face are those read by its two sides after the move**: the grafts and the fringes
of the bigon edges hold legs only. -/
theorem BOData.rights_parts :
    (itemRights (st.deco.reading (st.boO pl))).Perm
      (itemRights ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁)) ++
        itemRights ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂))) := by
  obtain ⟨ro, ra, rb⟩ := dat.readings inv (Kt := Kt)
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  rw [ro, ra, rb, CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly]
  simp only [itemRights_append, itemRights_map_inl, List.nil_append, List.append_nil]
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append]
  omega

include inv dat move in
/-- **The outer face of the bigon is the only outer piece**: its two sides read marks, and the outer region reads two
marks in all. -/
theorem BOData.pieces_eq (hmo : st.MarksOnce) : st.pieces = [Piece.face (st.boO pl)] := by
  obtain ⟨mA, -, hA⟩ := dat.side_mark inv move (Kt := Kt) (F := pl.w₁ :: pl.L₁) (.inl rfl)
  obtain ⟨mB, -, hB⟩ := dat.side_mark inv move (Kt := Kt) (F := pl.w₂ :: pl.L₂) (.inr rfl)
  have two : 2 ≤ (itemRights (st.deco.reading (st.boO pl))).length := by
    rw [(dat.rights_parts inv (Kt := Kt)).length_eq, List.length_append]
    have a := List.length_pos_of_mem (mem_itemRights.mpr hA)
    have b := List.length_pos_of_mem (mem_itemRights.mpr hB)
    omega
  have total : (itemRights st.frame.outerReading).length = 2 := by
    rw [hmo.length_eq]
    rfl
  rcases inv.pieces_shape with ⟨P, h, -, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP := dat.piece
    rw [h, List.mem_singleton] at hP
    rw [h]
    exact congrArg (fun x => [x]) hP.symm
  · exfalso
    have count : (itemRights st.frame.outerReading).length =
        (itemRights (st.deco.pieceReading P₁)).length + (itemRights (st.deco.pieceReading P₂)).length := by
      rw [Frame.outerReading_two (fr := st.frame) h, itemRights_append, List.length_append,
        (itemRights_afterMark _ _).length_eq, (itemRights_afterMark _ _).length_eq]
      rfl
    have one₁ := List.length_pos_of_mem (mem_itemRights.mpr h₁)
    have one₂ := List.length_pos_of_mem (mem_itemRights.mpr h₂)
    have hP : Piece.face (st.boO pl) ∈ [P₁, P₂] := by
      rw [← h]
      exact dat.piece
    have hO : (itemRights (st.deco.pieceReading (Piece.face (st.boO pl)))).length =
        (itemRights (st.deco.reading (st.boO pl))).length := rfl
    rcases List.mem_cons.mp hP with e | e
    · rw [← e] at count
      omega
    · rw [List.mem_singleton] at e
      rw [← e] at count
      omega

include inv dat move in
/-- **The two sides read the two marks**: `markOne` on the side read first, `markTwo` on the other. -/
theorem BOData.side_marks (hmo : st.MarksOnce) :
    Sum.inr markOne ∈ (st.bbDeco pl Kt).reading (if st.boFirst pl Kt then pl.w₁ :: pl.L₁ else pl.w₂ :: pl.L₂) ∧
      Sum.inr markTwo ∈ (st.bbDeco pl Kt).reading (if st.boFirst pl Kt then pl.w₂ :: pl.L₂ else pl.w₁ :: pl.L₁) := by
  have hp := dat.pieces_eq inv move hmo
  obtain ⟨mA, hmA, hA⟩ := dat.side_mark inv move (Kt := Kt) (F := pl.w₁ :: pl.L₁) (.inl rfl)
  obtain ⟨mB, hmB, hB⟩ := dat.side_mark inv move (Kt := Kt) (F := pl.w₂ :: pl.L₂) (.inr rfl)
  have apart : ∀ m, Sum.inr m ∈ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁) →
      Sum.inr m ∉ (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) := by
    intro m h₁ h₂
    have nd : (itemRights (st.deco.reading (st.boO pl))).Nodup := by
      have h := hmo
      unfold OState.MarksOnce at h
      rw [Frame.outerReading_one (fr := st.frame) hp] at h
      exact ((itemRights_afterMark _ _).symm.trans h).nodup_iff.mpr (by decide)
    have nd' := (dat.rights_parts inv (Kt := Kt)).nodup_iff.mp nd
    exact (List.nodup_append.mp nd').2.2 m (mem_itemRights.mpr h₁) m (mem_itemRights.mpr h₂) rfl
  by_cases first : st.boFirst pl Kt = true
  · have one : Sum.inr markOne ∈ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁) := of_decide_eq_true first
    rw [ite_eq_left first, ite_eq_left first]
    refine ⟨one, ?_⟩
    rcases hmB with rfl | rfl
    · exact absurd hB (apart _ one)
    · exact hB
  · have notOne : Sum.inr markOne ∉ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁) := fun h =>
      first (decide_eq_true h)
    have hA₂ : mA = markTwo := by
      rcases hmA with rfl | rfl
      · exact absurd hA notOne
      · rfl
    subst hA₂
    rw [ite_eq_right first, ite_eq_right first]
    refine ⟨?_, hA⟩
    rcases hmB with rfl | rfl
    · exact hB
    · exact absurd hB (apart _ hA)

include inv dat move in
/-- **The outer pieces after BO read the two marks**: the side read first carries `markOne`, the other `markTwo`. -/
theorem BOData.bo_pieces_shape (hmo : st.MarksOnce) {om : List ℕ → ℂ} :
    (∃ P, (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.pieceReading P₂ := by
  right
  have hp := dat.pieces_eq inv move hmo
  have rd : ∀ F, (F = pl.w₁ :: pl.L₁ ∨ F = pl.w₂ :: pl.L₂) →
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.pieceReading
        ((Piece.face F).pullTo (move.cut st.C).flag) = (st.bbDeco pl Kt).reading F := by
    intro F hF
    show (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).deco.reading
      (pullList (move.cut st.C).flag F) = _
    rw [OState.bbNext_reading, pullList_map_of_surv _ fun x hx => by
      rcases hF with h | h
      · exact dat.surv_side inv move.bbCut (.inl (h ▸ hx))
      · exact dat.surv_side inv move.bbCut (.inr (h ▸ hx))]
  have hnew : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).pieces =
      (st.boSides pl Kt).map (Piece.pullTo (move.cut st.C).flag) := by
    show (st.boPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag) = _
    rw [OState.boPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Piece.splitFace, ite_true]
  obtain ⟨h₁, h₂⟩ := dat.side_marks inv move hmo
  unfold OState.boSides at hnew
  split_ifs at hnew h₁ h₂ with first
  · exact ⟨_, _, hnew, (rd _ (.inl rfl)).symm ▸ h₁, (rd _ (.inr rfl)).symm ▸ h₂⟩
  · exact ⟨_, _, hnew, (rd _ (.inr rfl)).symm ▸ h₁, (rd _ (.inl rfl)).symm ▸ h₂⟩

end Marks

end SymPlGH.Decision.Even.Open
