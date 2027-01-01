module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSetup
public import SymPlGH.Paper.Section14RecordMoveShadedOuter

/-!
# The face of the retired tree after the shaded doubled leaf, on the state (Lemma 14.9(b), proof of Lemma 14.23)

The face `W` on the other side of the leaf, inner: after the library's black leaf petal with the marks stripped, `W`
is first among the white faces, its run with the map `blMap` that retires the closed tree of the leaf
(`SLCase.inner_whites_sl`); it reads the legs `blP` before the block, the new legs `blC₁` and `blC₂` reversed of the
graft at the hub, and the white corner `blH` of the hub (`SLCase.inner_reading_sl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- **The white faces after the shaded doubled leaf**, `W` inner: `W` first, with the map retiring the closed tree. -/
theorem SLCase.inner_whites_sl (S₀ : OState D) (pl : BBPlan D) (s : Bool)
    (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) {w : D} {L : List D} {R : List ℕ → ℂ}
    {restW : List (WRec D)} :
    (SLCase.next Kt ⟨S₀, pl, s, move₁, ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L,
        S₀.blMap pl Kt s R (S₀.blP pl s w L).length⟩ :: restW, S₀.pieces, S₀.outerMap⟩).strip.whites =
      ⟨pullList (move₁.cut S₀.C).flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L),
          S₀.blMap pl Kt s R (S₀.blP pl s w L).length⟩ ::
        restW.map fun w' => ⟨pullList (move₁.cut S₀.C).flag w'.ds, w'.R⟩ := rfl

/-- **The reading of `W` after the shaded doubled leaf**, `W` inner, the marks stripped: the legs before the block,
the new legs of the graft at the hub, and the white corner of the hub. -/
theorem SLCase.inner_reading_sl {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (dat : BLBase S₀ pl s) (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) (fresh : BBFresh Kt S₀ pl)
    {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hWi : S₀.whites = ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L, R⟩ :: restW) :
    itemLegs ((SLCase.next Kt ⟨S₀, pl, s, move₁, ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L,
        S₀.blMap pl Kt s R (S₀.blP pl s w L).length⟩ :: restW, S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L))) =
      S₀.blP pl s w L ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs (S₀.seg (S₀.blH pl s)) := by
  set K := move₁.cut S₀.C with hKdef
  have hK : S₀.BBCut pl K := dat.leafCut inv move₁
  have hW := BLBase.memW_inner hWi
  obtain ⟨cyc, -⟩ := inv.white_face hW
  have out₁ : ∀ e, K.flag e ≠ S₀.S.right (S₀.blU pl s) := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.S.right (S₀.blU pl s))).mpr (.inl rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have out₂ : ∀ e, K.flag e ≠ S₀.blR pl s := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.blR pl s)).mpr (.inr rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have hread : (SLCase.next Kt ⟨S₀, pl, s, move₁, ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L,
      S₀.blMap pl Kt s R (S₀.blP pl s w L).length⟩ :: restW, S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
        (pullList K.flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L)) =
      ((S₀.bbDeco pl Kt).reading (w :: L)).filter notMark := by
    show ((SLCase.next Kt _).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (S₀.blNext pl Kt s K _ _ _).deco.reading _ = _
    rw [OState.blNext_reading, pullList_cons_out _ out₁, pullList_cons_out _ out₂,
      pullList_map_of_surv _ (dat.surv_run inv hW hK)]
  rw [hread, itemLegs_filter_notMark]
  exact (dat.bl_reading_legs inv fresh (Kt := Kt) cyc).2

/-- **The map of `W` after the shaded doubled leaf at its reading**, `W` inner, the marks stripped: the sum over the
assignments `k` of the letters of the block of the old map at `blP k blH` times the closed tree of the leaf at `k` and
the new legs `blC₁`, `blC₂` of the graft at the hub. -/
theorem SLCase.inner_value_sl {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (dat : BLBase S₀ pl s) (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) (fresh : BBFresh Kt S₀ pl)
    {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hWi : S₀.whites = ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L, R⟩ :: restW) (ℓ : ℕ → ℕ) :
    S₀.blMap pl Kt s R (S₀.blP pl s w L).length
        ((itemLegs ((SLCase.next Kt ⟨S₀, pl, s, move₁, ⟨S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L,
          S₀.blMap pl Kt s R (S₀.blP pl s w L).length⟩ :: restW, S₀.pieces, S₀.outerMap⟩).strip.frame.dc.reading
            (pullList (move₁.cut S₀.C).flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L)))).map ℓ) =
      sumOver Kt.dim ((S₀.blK pl s).map S₀.ltr) fun k =>
        R ((S₀.blP pl s w L).map ℓ ++ k ++ (itemLegs (S₀.seg (S₀.blH pl s))).map ℓ) *
          closedStateOn (Kt.strand s) Kt.dim ((pl.blD₁ s ++ pl.blD₂ s).map S₀.ltr) (S₀.blK pl s).length (pl.blT s)
            (S₀.blG pl Kt s) (S₀.blKc pl s) (k ++ (pl.blC₁ s).map ℓ ++ (pl.blC₂ s).map ℓ) := by
  rw [SLCase.inner_reading_sl inv dat move₁ fresh hWi]
  unfold OState.blMap retireMap
  simp only [List.map_append, List.append_assoc, List.map_reverse]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t ((S₀.blP pl s w L).map ℓ) _ _ (by simp)).1, (t ((S₀.blP pl s w L).map ℓ) _ _ (by simp)).2,
    (t ((pl.blC₁ s).map ℓ) _ _ (by simp)).1, (t ((pl.blC₁ s).map ℓ) _ _ (by simp)).2,
    (t (((pl.blC₂ s).map ℓ).reverse) _ _ (by simp)).1, (t (((pl.blC₂ s).map ℓ).reverse) _ _ (by simp)).2,
    List.reverse_reverse]

/-- **Read from the mark, a reading with a block in the middle, and the same reading with the block replaced**: the
two blocks between the same two parts, which read in turn the part after the block and the part before it. -/
theorem afterMark_block_replace (X Kb Kb' Y : List Item) (m : ℕ) (hm : Sum.inr m ∈ X ++ Y) (hK : Sum.inr m ∉ Kb)
    (hK' : Sum.inr m ∉ Kb') :
    ∃ A B, afterMark (X ++ Kb ++ Y) m = A ++ Kb ++ B ∧ afterMark (X ++ Kb' ++ Y) m = A ++ Kb' ++ B ∧
      B ++ A = Y ++ X := by
  by_cases hX : Sum.inr m ∈ X
  · set i := X.idxOf (Sum.inr m) with hi
    have hlt : i < X.length := List.idxOf_lt_length_iff.mpr hX
    have read : ∀ Z : List Item, afterMark (X ++ Z ++ Y) m = X.drop (i + 1) ++ Z ++ (Y ++ X.take (i + 1)) := by
      intro Z
      have idx : (X ++ Z ++ Y).idxOf (Sum.inr m) = i := by
        rw [List.append_assoc]; exact List.idxOf_append_of_mem hX
      unfold afterMark
      rw [idx, List.rotate_eq_drop_append_take (by simp; omega), List.append_assoc,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      simp only [List.append_assoc]
    exact ⟨_, _, read Kb, read Kb', by simp [List.append_assoc]⟩
  · have hY : Sum.inr m ∈ Y := (List.mem_append.mp hm).resolve_left hX
    set j := Y.idxOf (Sum.inr m) with hj
    have hlt : j < Y.length := List.idxOf_lt_length_iff.mpr hY
    have read : ∀ Z : List Item, Sum.inr m ∉ Z →
        afterMark (X ++ Z ++ Y) m = (Y.drop (j + 1) ++ X) ++ Z ++ Y.take (j + 1) := by
      intro Z hZ
      have idx : (X ++ Z ++ Y).idxOf (Sum.inr m) = (X ++ Z).length + j :=
        List.idxOf_append_of_notMem fun h => (List.mem_append.mp h).elim hX hZ
      unfold afterMark
      rw [idx, List.rotate_eq_drop_append_take (by simp; omega),
        show (X ++ Z).length + j + 1 = (X ++ Z).length + (j + 1) by omega, List.drop_append, List.take_append]
      simp only [List.drop_eq_nil_of_le (show (X ++ Z).length ≤ (X ++ Z).length + (j + 1) by omega),
        List.nil_append, Nat.add_sub_cancel_left,
        List.take_of_length_le (show (X ++ Z).length ≤ (X ++ Z).length + (j + 1) by omega), List.append_assoc]
    exact ⟨_, _, read Kb hK, read Kb' hK', by simp [← List.append_assoc]⟩

/-- **The outer content after the shaded doubled leaf**, `W` outer, the marks stripped: read from the mark, the outer
reading before is the block `blK` between two parts `A` and `B` (which read `blH` and `blP` in turn), the outer reading
of the library's state after the move reads the new legs of the graft at the hub between them, and the outer content
with the marks stripped is the outer map with the closed tree retired at the block (`blMap`). -/
theorem SLCase.outer_value_sl {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (dat : BLBase S₀ pl s) (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) (fresh : BBFresh Kt S₀ pl)
    {w : D} {L : List D} (hWo : Piece.face (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L) ∈ S₀.pieces)
    {ds₀ : List D} (hp₀ : S₀.pieces = [.face ds₀]) (κ ℓ : ℕ → ℕ) :
    ∃ A B : List Item, S₀.frame.outerReading = A ++ (S₀.blK pl s).map Sum.inl ++ B ∧
      itemLegs B ++ itemLegs A = itemLegs (S₀.seg (S₀.blH pl s)) ++ S₀.blP pl s w L ∧
      itemLegs (SLCase.next Kt ⟨S₀, pl, s, move₁, S₀.whites, S₀.pieces,
          S₀.blOM pl Kt s (move₁.cut S₀.C) S₀.whites⟩).frame.outerReading =
        itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B ∧
      (SLCase.next Kt ⟨S₀, pl, s, move₁, S₀.whites, S₀.pieces,
          S₀.blOM pl Kt s (move₁.cut S₀.C) S₀.whites⟩).strip.frame.outerVal Kt κ ℓ =
        S₀.blMap pl Kt s S₀.outerMap (itemLegs A).length
          ((itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).map ℓ) := by
  set K := move₁.cut S₀.C with hKdef
  have hK : S₀.BBCut pl K := dat.leafCut inv move₁
  have hW := BLBase.memW_outer hWo
  obtain ⟨cyc, -⟩ := inv.white_face hW
  obtain ⟨r₁, r₂⟩ := dat.bl_readings inv (Kt := Kt) cyc
  set W := S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L with hWdef
  set X := S₀.deco.chain (S₀.blR pl s) (w :: L) ++ (S₀.deco.fringeLegs (S₀.S.right (S₀.blR pl s))).map Sum.inl
    with hXdef
  set Y := S₀.seg (S₀.blH pl s) with hYdef
  have eW : ds₀ = W := by
    rw [hp₀] at hWo
    have := List.mem_singleton.mp hWo
    simp only [Piece.face.injEq] at this
    exact this.symm
  subst eW
  -- the readings of `W` before and after
  have h₁ : S₀.deco.pieceReading (Piece.face W) = X ++ (S₀.blK pl s).map Sum.inl ++ Y := by
    simp only [Deco.pieceReading]
    rw [r₁, dat.seg_u_legs inv move₁.2.1]
    simp only [OState.blK, List.map_append, List.append_assoc]
    rfl
  have out₁ : ∀ e, K.flag e ≠ S₀.S.right (S₀.blU pl s) := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.S.right (S₀.blU pl s))).mpr (.inl rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have out₂ : ∀ e, K.flag e ≠ S₀.blR pl s := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.blR pl s)).mpr (.inr rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  set nxt := SLCase.next Kt ⟨S₀, pl, s, move₁, S₀.whites, S₀.pieces, S₀.blOM pl Kt s K S₀.whites⟩ with hnxt
  have hpN : nxt.pieces = [Piece.face (pullList K.flag W)] := by
    show S₀.pieces.map (Piece.pullTo K.flag) = _
    rw [hp₀]; rfl
  have h₂ : nxt.deco.pieceReading (Piece.face (pullList K.flag W)) =
      X ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ Y := by
    show (S₀.blNext pl Kt s K _ _ _).deco.pieceReading ((Piece.face W).pullTo K.flag) = _
    rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
    simp only [Piece.pullTo, Piece.map]
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂, pullList_map_of_surv _ (dat.surv_run inv hW hK)]
    show (S₀.bbDeco pl Kt).reading (w :: L) = _
    have hgi : (S₀.blGh pl Kt s).items = (S₀.blGh pl Kt s).legs.map Sum.inl := by
      have e := eq_map_inl_of_legs (items_legs_of_leaves (BLBase.leaves_gh inv (pl := pl) (Kt := Kt) (s := s)))
      rwa [show itemLegs (S₀.blGh pl Kt s).items = (S₀.blGh pl Kt s).legs from (CTree.legs_eq_items _).symm] at e
    rw [r₂, hgi, dat.legs_gh inv fresh, hXdef]
    simp only [List.map_append, List.append_assoc]
    rfl
  -- the mark lies outside the block
  obtain ⟨P, hP, hm₁, -⟩ | ⟨P₁, P₂, hP, -, -⟩ := inv.pieces_shape
  swap
  · rw [hp₀] at hP; simp at hP
  have eP : P = Piece.face W := by rw [hp₀] at hP; exact (List.cons.inj hP).1.symm
  subst eP
  have hmXY : Sum.inr markOne ∈ X ++ Y := by
    rw [h₁] at hm₁
    rcases List.mem_append.mp hm₁ with h' | h'
    · rcases List.mem_append.mp h' with h'' | h''
      · exact List.mem_append_left _ h''
      · exact absurd h'' (inr_not_mem_map_inl _ _)
    · exact List.mem_append_right _ h'
  obtain ⟨A, B, eA, eA', eBA⟩ := afterMark_block_replace X ((S₀.blK pl s).map Sum.inl)
    ((pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl) Y markOne hmXY (inr_not_mem_map_inl _ _)
    (inr_not_mem_map_inl _ _)
  have e₁ : S₀.frame.outerReading = A ++ (S₀.blK pl s).map Sum.inl ++ B := by
    rw [Frame.outerReading_one (fr := S₀.frame) hp₀, ← eA, ← h₁]; rfl
  have e₂ : nxt.frame.outerReading = A ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ B := by
    rw [Frame.outerReading_one (fr := nxt.frame) hpN, ← eA', ← h₂]; rfl
  have hO : itemLegs S₀.frame.outerReading = itemLegs A ++ S₀.blK pl s ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs nxt.frame.outerReading = itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]; simp only [List.append_assoc]
  obtain ⟨hnd, hout⟩ := dat.outer_legs_around inv fresh e₁
  refine ⟨A, B, e₁, ?_, hN, ?_⟩
  · rw [← itemLegs_append, eBA, itemLegs_append, hXdef, itemLegs_append, itemLegs_map_inl]
    rfl
  · rw [outerVal_strip hpN κ κ ℓ, outerVal_of_pieces Kt _ hpN]
    show S₀.blOM pl Kt s K S₀.whites _ = _
    unfold OState.blOM
    have hN' : itemLegs (S₀.blNext pl Kt s K S₀.whites S₀.pieces S₀.outerMap).frame.outerReading =
        itemLegs nxt.frame.outerReading := rfl
    rw [hN', hO, hN]
    exact dat.blOuterMap_split inv fresh S₀.outerMap hnd hout (by simp)

/-- **The outer content after the final digon of the shaded doubled leaf**, before the marks are stripped: read from
the mark, the outer reading before is the block `blK` between two parts `A` and `B` (which read the white corner of `x`
and the fringe of `e₁` in turn), the outer reading after (of the detached tree of `x` with its graft) reads the new
legs of the graft at the hub between them, and the outer map after the move at the outer reading is the outer map
with the closed tree of `y` retired at the block (`blMap`). -/
theorem SLCase.digon_value_sl {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D}
    (dat : LYDCore S₀ pl) (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl)
    (hone : ∃ ds₀ : List D, S₀.pieces = [.face ds₀]) (ℓ : ℕ → ℕ) :
    ∃ A B : List Item, S₀.frame.outerReading = A ++ (S₀.blK pl true).map Sum.inl ++ B ∧
      itemLegs B ++ itemLegs A = itemLegs (S₀.seg (S₀.blH pl true)) ++
        intervalLegs (S₀.fringes (S₀.S.right (S₀.blR pl true))) ∧
      itemLegs (SLCase.next Kt ⟨S₀, pl, true, move₁, S₀.whites, S₀.lydPieces pl Kt,
          S₀.lydOM pl Kt (move₁.cut S₀.C)⟩).frame.outerReading =
        itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B ∧
      (SLCase.next Kt ⟨S₀, pl, true, move₁, S₀.whites, S₀.lydPieces pl Kt,
          S₀.lydOM pl Kt (move₁.cut S₀.C)⟩).outerMap
          ((itemLegs (SLCase.next Kt ⟨S₀, pl, true, move₁, S₀.whites, S₀.lydPieces pl Kt,
            S₀.lydOM pl Kt (move₁.cut S₀.C)⟩).frame.outerReading).map ℓ) =
        S₀.blMap pl Kt true S₀.outerMap (itemLegs A).length
          ((itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B).map ℓ) := by
  set K := move₁.cut S₀.C with hKdef
  have hm : ¬ S₀.markedP (S₀.blU pl true) := move₁.2.1
  have h₁ := dat.reading_W_block inv hm
  have hR₁ : S₀.S.right (S₀.blR pl true) = pl.e₁ := S₀.C.pairInvolutive _
  have hH : S₀.blH pl true = pl.e₁ := by
    show S₀.S.left⁻¹ (S₀.S.right (S₀.bbE₂ pl)) = _
    rw [show S₀.S.right (S₀.bbE₂ pl) = S₀.bbRe₂ pl from rfl]
    exact dat.h₂_eq inv
  rcases dat.pieces_cases inv with ⟨h, hm₁, -⟩ | ⟨P₂, h, -⟩ | ⟨P₁, h, -⟩
  swap
  · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
  swap
  · obtain ⟨ds₀, hd₀⟩ := hone; rw [hd₀] at h; simp at h
  have e₁ := OState.bdMark_of_one (dat.marks_W inv hm hm₁)
  have hl : S₀.lydPieces pl Kt = [Piece.tree (S₀.bdMark pl) (S₀.bdTree pl Kt)] := by
    unfold OState.lydPieces
    rw [h, List.flatMap_cons, Piece.splitFace_self]
    rfl
  have hmXY : Sum.inr markOne ∈ (S₀.deco.fringeLegs pl.e₁).map Sum.inl ++ S₀.seg pl.e₁ :=
    List.mem_append_right _ (dat.marks_W inv hm hm₁)
  obtain ⟨A, B, rA, rA', eBA⟩ := afterMark_block_replace ((S₀.deco.fringeLegs pl.e₁).map Sum.inl) ((S₀.blK pl true).map Sum.inl)
    ((pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl) (S₀.seg pl.e₁) markOne hmXY (inr_not_mem_map_inl _ _)
    (inr_not_mem_map_inl _ _)
  set nxt := SLCase.next Kt ⟨S₀, pl, true, move₁, S₀.whites, S₀.lydPieces pl Kt, S₀.lydOM pl Kt K⟩ with hnxt
  have ea : S₀.frame.outerReading = A ++ (S₀.blK pl true).map Sum.inl ++ B := by
    rw [Frame.outerReading_one (fr := S₀.frame) h, ← rA]
    show afterMark (S₀.deco.pieceReading (Piece.face [S₀.bbRe₂ pl, S₀.bbRe₁ pl])) markOne = _
    rw [h₁]
  have hpN : nxt.frame.pieces = [(Piece.tree (S₀.bdMark pl) (S₀.bdTree pl Kt)).pullTo K.flag] := by
    show (S₀.lydPieces pl Kt).map (Piece.pullTo K.flag) = _
    rw [hl]; rfl
  have eb : nxt.frame.outerReading = A ++ (pl.blC₁ true ++ (pl.blC₂ true).reverse).map Sum.inl ++ B := by
    rw [Frame.outerReading_one hpN, ← rA']
    show afterMark ((S₀.bdTree pl Kt).items ++ [Sum.inr (S₀.bdMark pl)]) markOne = _
    rw [← e₁]
    exact dat.bdTree_reading inv fresh hm
  have hO : itemLegs S₀.frame.outerReading = itemLegs A ++ S₀.blK pl true ++ itemLegs B := by
    rw [ea, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs nxt.frame.outerReading = itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B := by
    rw [eb, itemLegs_append, itemLegs_append, itemLegs_map_inl]; simp only [List.append_assoc]
  obtain ⟨hnd, hout⟩ := dat.toBL.outer_legs_around inv fresh ea
  refine ⟨A, B, ea, ?_, hN, ?_⟩
  · rw [← itemLegs_append, eBA, itemLegs_append, itemLegs_map_inl, hH, hR₁]
    rfl
  · show S₀.lydOM pl Kt K _ = _
    unfold OState.lydOM
    have hN' : itemLegs (S₀.blNext pl Kt true K S₀.whites (S₀.lydPieces pl Kt) S₀.outerMap).frame.outerReading =
        itemLegs nxt.frame.outerReading := rfl
    rw [hN', hO, hN]
    exact dat.toBL.blOuterMap_split inv fresh S₀.outerMap hnd hout (by simp)

end SymPlGH.Decision.Even.Open
