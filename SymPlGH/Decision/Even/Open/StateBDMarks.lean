module

public import SymPlGH.Decision.Even.Open.StateBDData

/-!
# The marks at an outer black bigon with a detached end

Lemma 14.5 (the separating bigon: each side of the bigon carries a marked vertex) and Theorem 42.1, on the
open state with the data `BDData`. The side of `x` is `x` alone (`OuterBigonAt.side_small_second`),
so `x` carries a mark, read in its white
corner at `e₁` (`BDData.mark_mem`); the side of `y` reads a mark after the move (`BOFace.side_mark`). The outer face
reads both, so it is the only outer piece (`BDData.pieces_eq`), the white corner of `x` reads its mark only and the
side of `y` the other one (`BDData.side_marks`). Hence the tree of `x` has its mark as its only leaf, the detached tree
has no leaves (`BDData.leaves_x`, `BDData.bdTree_leaves`), and the two pieces after the move read the two marks
(`BDData.bd_pieces_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Marks

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BDData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

include inv dat move in
/-- **`x` carries a mark** in its white corner: the side of `x` is `x` alone, and it holds a marked dart. -/
theorem BDData.x_marked : Sum.inr markOne ∈ st.seg pl.e₁ ∨ Sum.inr markTwo ∈ st.seg pl.e₁ := by
  obtain ⟨m, hm, sm⟩ := move.2.2.2.2.2
  rw [move.bigonSide_second_iff st.C] at sm
  have two : st.S.left pl.e₁ = st.S.right (facePerm st.S pl.e₁) := dat.left_e₁ inv
  have n₁ : st.S.right (facePerm st.S pl.e₁) ≠ pl.e₁ := (dat.not_bigon inv (dat.white_re₂ inv)).1
  have n₂ : st.S.right (facePerm st.S pl.e₁) ≠ facePerm st.S pl.e₁ := (dat.not_bigon inv (dat.white_re₂ inv)).2
  have atX : m = st.S.right (facePerm st.S pl.e₁) ∨ m = pl.e₁ := by
    rcases move.side_small_second st.C two sm with h | h
    · left
      rw [← Equiv.swap_apply_self pl.e₁ (facePerm st.S pl.e₁) m, h, Equiv.swap_apply_of_ne_of_ne n₁ n₂]
    · right
      rw [← Equiv.swap_apply_self pl.e₁ (facePerm st.S pl.e₁) m, h, Equiv.swap_apply_right]
  obtain ⟨v, hv, hmv, hmark⟩ := hm
  have hX : v = ⟨st.bbRe₂ pl, [pl.e₁], pl.Tx⟩ := by
    refine inv.record_unique _ hv _ dat.memX (decide_eq_true (List.mem_cons.mpr hmv)) (decide_eq_true ?_)
    rcases atX with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [hX] at hmark
  change Sum.inr markOne ∈ pl.Tx.items ∨ Sum.inr markTwo ∈ pl.Tx.items at hmark
  rwa [dat.itemsX inv] at hmark

include inv dat move in
/-- The white corner of `x` reads its mark. -/
theorem BDData.mark_mem : Sum.inr (st.bdMark pl) ∈ st.seg pl.e₁ := by
  unfold OState.bdMark OState.bdFirst
  split_ifs with h
  · exact of_decide_eq_true h
  · rcases dat.x_marked inv move with h' | h'
    · exact absurd (decide_eq_true h') h
    · exact h'

include inv dat move in
/-- **The side of `y` reads a mark after the move.** -/
theorem BDData.mark_B :
    ∃ m, (m = markOne ∨ m = markTwo) ∧ Sum.inr m ∈ (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) := by
  have hFmem : pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂) ∈
      facePieces (st.bbDataG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) st.outerMap).pieces := by
    refine (dat.outers_perm inv move (ws := st.whites) (om := st.outerMap)).mem_iff.mp ?_
    refine List.mem_flatMap.mpr ⟨st.boOuter pl [], mem_facePieces dat.piece, ?_⟩
    rw [dat.toFace.facesAfter_O inv move]
    exact List.mem_append_right _ List.mem_cons_self
  exact dat.toFace.side_mark inv move (ps := st.bdPieces pl Kt) (om := st.outerMap) (dat.bd_records inv move)
    (dat.bd_sel inv move) (dat.bd_items inv move.bbCut) (fun e h => (dat.bd_marked_iff inv move e).mpr h) (.inr rfl)
    (List.cons_ne_nil _ _) hFmem

include inv dat in
/-- **The rights read by the outer face** are those of the white corner of `x` and of the side of `y` after the move:
the graft at `Q_y` and the fringes of the bigon edges hold legs only. -/
theorem BDData.rights_parts :
    (itemRights (st.deco.reading (st.boOuter pl []))).Perm
      (itemRights (st.seg pl.e₁) ++ itemRights ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂))) := by
  obtain ⟨-, ly⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  rw [dat.toFace.reading_O inv, dat.toFace.reading_B inv, dat.h₂_eq inv, CTree.items_eq_of_leaves ly]
  simp only [itemRights_append, itemRights_map_inl, Deco.chain, List.nil_append, List.append_nil]
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append]
  omega

include inv dat move in
/-- **The outer face of the bigon is the only outer piece**: it reads the mark of `x` and the mark of the side of
`y`, and the outer region reads two marks in all. -/
theorem BDData.pieces_eq (hmo : st.MarksOnce) : st.pieces = [Piece.face (st.boOuter pl [])] := by
  obtain ⟨mB, -, hB⟩ := dat.mark_B inv move (Kt := Kt)
  have hA := dat.mark_mem inv move
  have two : 2 ≤ (itemRights (st.deco.reading (st.boOuter pl []))).length := by
    rw [(dat.rights_parts inv (Kt := Kt)).length_eq, List.length_append]
    have a := List.length_pos_of_mem (mem_itemRights.mpr hA)
    have b := List.length_pos_of_mem (mem_itemRights.mpr hB)
    omega
  rcases inv.pieces_shape with ⟨P, h, -, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP := dat.piece
    rw [h, List.mem_singleton] at hP
    rw [h]
    exact congrArg (fun x => [x]) hP.symm
  · exfalso
    have total : (itemRights st.frame.outerReading).length = 2 := by
      rw [hmo.length_eq]
      rfl
    have count : (itemRights st.frame.outerReading).length =
        (itemRights (st.deco.pieceReading P₁)).length + (itemRights (st.deco.pieceReading P₂)).length := by
      rw [Frame.outerReading_two (fr := st.frame) h, itemRights_append, List.length_append,
        (itemRights_afterMark _ _).length_eq, (itemRights_afterMark _ _).length_eq]
      rfl
    have one₁ := List.length_pos_of_mem (mem_itemRights.mpr h₁)
    have one₂ := List.length_pos_of_mem (mem_itemRights.mpr h₂)
    have hP : Piece.face (st.boOuter pl []) ∈ [P₁, P₂] := by
      rw [← h]
      exact dat.piece
    have hO : (itemRights (st.deco.pieceReading (Piece.face (st.boOuter pl [])))).length =
        (itemRights (st.deco.reading (st.boOuter pl []))).length := rfl
    rcases List.mem_cons.mp hP with e | e
    · rw [← e] at count
      omega
    · rw [List.mem_singleton] at e
      rw [← e] at count
      omega

include inv dat move in
/-- **The two marks after the move**: the white corner of `x` reads its mark and no other, and the side of `y` reads
the other mark; the rights of the outer face are distinct. -/
theorem BDData.side_marks (hmo : st.MarksOnce) :
    (itemRights (st.seg pl.e₁) ++ itemRights ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂))).Nodup ∧
      (∀ k, Sum.inr k ∈ st.seg pl.e₁ → k = st.bdMark pl) ∧
      Sum.inr (st.bdOther pl) ∈ (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) := by
  have hp := dat.pieces_eq inv move hmo
  have hperm : (itemRights (st.seg pl.e₁) ++ itemRights ((st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂))).Perm
      [markOne, markTwo] := by
    have h := hmo
    unfold OState.MarksOnce at h
    rw [Frame.outerReading_one (fr := st.frame) hp] at h
    exact (dat.rights_parts inv).symm.trans ((itemRights_afterMark _ _).symm.trans h)
  have nd := hperm.nodup_iff.mpr (by decide)
  obtain ⟨-, -, apart⟩ := List.nodup_append.mp nd
  have isMark : ∀ k, Sum.inr k ∈ st.seg pl.e₁ → k = markOne ∨ k = markTwo := fun k hk => by
    rcases inv.seg_items _ (dat.white_e₁ inv) _ hk with ⟨n, hn⟩ | hn | hn
    · cases hn
    · exact .inl (Sum.inr.inj hn)
    · exact .inr (Sum.inr.inj hn)
  obtain ⟨mB, hmB, hB⟩ := dat.mark_B inv move (Kt := Kt)
  have hA := dat.mark_mem inv move
  have neB : mB ≠ st.bdMark pl := fun e =>
    apart _ (mem_itemRights.mpr hA) _ (mem_itemRights.mpr hB) e.symm
  have hOther : mB = st.bdOther pl := by
    unfold OState.bdOther
    unfold OState.bdMark at neB
    split_ifs at neB ⊢ <;> rcases hmB with rfl | rfl <;> first | rfl | exact absurd rfl neB
  refine ⟨nd, fun k hk => ?_, hOther ▸ hB⟩
  by_contra hne
  have hkB : k = mB := by
    rw [hOther]
    unfold OState.bdOther
    unfold OState.bdMark at hne
    split_ifs at hne ⊢ <;> rcases isMark k hk with rfl | rfl <;> first | rfl | exact absurd rfl hne
  exact apart _ (mem_itemRights.mpr hk) _ (mem_itemRights.mpr hB) hkB

include inv dat move in
/-- **The tree of `x` has its mark as its only leaf**, and none of the corner names of the bigon. -/
theorem BDData.leaves_x (hmo : st.MarksOnce) : st.bdMark pl ∈ pl.Tx.leaves ∧ pl.Tx.leaves.Nodup ∧
    st.cname (st.bbRe₂ pl) ∉ pl.Tx.leaves ∧ st.cname (st.bbRe₁ pl) ∉ pl.Tx.leaves := by
  obtain ⟨nd, only, -⟩ := dat.side_marks inv move (Kt := Kt) hmo
  have hl : pl.Tx.leaves = itemRights (st.seg pl.e₁) := by
    rw [CTree.leaves_eq_items, dat.itemsX inv]
    rfl
  have notName : ∀ {z : D}, st.black z = true → st.cname z ∉ pl.Tx.leaves := fun {z} hz h => by
    rw [hl] at h
    have e := only _ (mem_itemRights.mp h)
    rcases st.bdMark_is pl with h' | h'
    · exact (inv.cname_mark z hz).1 (e.trans h')
    · exact (inv.cname_mark z hz).2 (e.trans h')
  refine ⟨by rw [hl]; exact mem_itemRights.mpr (dat.mark_mem inv move), by rw [hl]; exact (List.nodup_append.mp nd).1,
    notName (dat.black_re₂ inv), notName (dat.black_re₁ inv)⟩

include inv dat move in
/-- **The detached tree has no leaves**: the white corner of `x` reads its mark only, and the graft has no leaves. -/
theorem BDData.bdTree_leaves (hmo : st.MarksOnce) : (st.bdTree pl Kt).leaves = [] := by
  obtain ⟨-, only, -⟩ := dat.side_marks inv move (Kt := Kt) hmo
  obtain ⟨hm, hnd, hnx, -⟩ := dat.leaves_x inv move (Kt := Kt) hmo
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (dat.mark_mem inv move)
  have hT : pl.Tx.items = P ++ Sum.inr (st.bdMark pl) :: Q := by rw [dat.itemsX inv, hPQ]
  obtain ⟨lx, -⟩ := inv.bb_graft_leaves (pl := pl) (Kt := Kt)
  have rights : pl.Tx.leaves = itemRights P ++ st.bdMark pl :: itemRights Q := by
    rw [CTree.leaves_eq_items, hT]
    show itemRights (P ++ Sum.inr (st.bdMark pl) :: Q) = _
    rw [itemRights_append]
    rfl
  have ndR := hnd
  rw [rights] at ndR
  obtain ⟨-, ndQ, apartPQ⟩ := List.nodup_append.mp ndR
  have noP : itemRights P = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
    have e := only k (by rw [hPQ]; exact List.mem_append_left _ (mem_itemRights.mp hk))
    exact apartPQ k hk k (by rw [e]; exact List.mem_cons_self) rfl
  have noQ : itemRights Q = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
    have e := only k (by rw [hPQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_itemRights.mp hk)))
    exact (List.nodup_cons.mp ndQ).1 (by rw [← e]; exact hk)
  have e := CTree.leaves_detach (g := st.bbXg pl Kt) hT hnd hnx
  rw [noP, noQ, lx] at e
  simpa [OState.bdTree] using e

include inv dat move in
/-- **The outer pieces after the move read the two marks**: the piece read first carries `markOne`, the other
`markTwo`. -/
theorem BDData.bd_pieces_shape (hmo : st.MarksOnce) {om : List ℕ → ℂ} :
    (∃ P, (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading P₂ := by
  right
  have hp := dat.pieces_eq inv move hmo
  obtain ⟨-, -, hB⟩ := dat.side_marks inv move (Kt := Kt) hmo
  have rdB : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading
      ((Piece.face (pl.w₂ :: pl.L₂)).pullTo (move.cut st.C).flag) = (st.bbDeco pl Kt).reading (pl.w₂ :: pl.L₂) := by
    show (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.reading
      (pullList (move.cut st.C).flag (pl.w₂ :: pl.L₂)) = _
    rw [OState.bbNext_reading, pullList_map_of_surv _ fun x hx => dat.toFace.surv_side inv move.bbCut (.inr hx)]
  have rdT : ∀ m, Sum.inr m ∈ (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).deco.pieceReading
      ((Piece.tree m (st.bdTree pl Kt)).pullTo (move.cut st.C).flag) := fun m =>
    List.mem_append_right _ (List.mem_singleton_self _)
  have hnew : (st.bbNextG pl Kt (move.cut st.C) st.whites (st.bdPieces pl Kt) om).pieces =
      (st.bdSides pl Kt).map (Piece.pullTo (move.cut st.C).flag) := by
    show (st.bdPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag) = _
    rw [OState.bdPieces, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Piece.splitFace, ite_true]
  unfold OState.bdOther at hB
  unfold OState.bdSides at hnew
  split_ifs at hnew hB
  · exact ⟨_, _, hnew, rdT markOne, rdB ▸ hB⟩
  · exact ⟨_, _, hnew, rdB ▸ hB, rdT markTwo⟩

end Marks

end SymPlGH.Decision.Even.Open
