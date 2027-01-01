module

public import SymPlGH.Decision.Even.Open.StateBLOuter

/-!
# The invariant after a black leaf petal retired into the outer face

Theorem 42.1 and Lemma 14.9: when `W` is the outer face, the state after the move
keeps the parts of the invariant read off the faces. The outer region stays plane: with one piece its map splits at the
second mark into two plane maps, the block lying in one of them, which retires the closed tree
(`BLBase.bl_outer_ok_outer`, by `retireMap_mul_left`, `retireMap_mul_right` and `retire_closed_mem`); with two pieces
its map is the retirement of the old one. The pieces read the marks as before, each mark is read once, the inner faces
are kept (`BLBase.bl_pieces_shape_outer`, `OState.MarksOnce.blNext_outer`, `BLBase.bl_region_mem_outer`,
`BLBase.bl_inner_marks_outer`), and every face keeps a dart (`BLBase.surv_whites_outer`, `BLBase.surv_outers_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section OuterInv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} (hWo : Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.pieces)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hWo hK in
/-- **The outer region after a black leaf petal into the outer face is plane.** -/
theorem BLBase.bl_outer_ok_outer (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) :
    (st.blNext pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites)).OuterPlane Kt PM := by
  obtain ⟨A, B, e₁, e₂⟩ := dat.bl_outer_replace inv hWo hK fresh hm (ws := st.whites) (om := st.outerMap)
  obtain ⟨hnd, hout⟩ := dat.outer_legs_around inv fresh e₁
  have hO : itemLegs st.frame.outerReading = itemLegs A ++ st.blK pl s ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs (st.blNext pl Kt s K st.whites st.pieces st.outerMap).frame.outerReading =
      itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    simp only [List.append_assoc]
  set ns := st.blNext pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites) with hns
  have hor : ns.frame.outerReading = (st.blNext pl Kt s K st.whites st.pieces st.outerMap).frame.outerReading := rfl
  have hom : ns.outerMap = st.blOuterMap pl Kt s (itemLegs A ++ st.blK pl s ++ itemLegs B)
      (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B) st.outerMap := by
    show st.blOM pl Kt s K st.whites = _
    unfold OState.blOM
    rw [hO, hN]
  have hsplit : ∀ l : List ℕ, l.length = (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length →
      ns.outerMap l = st.blMap pl Kt s st.outerMap (itemLegs A).length l := fun l hl => by
    rw [hom]
    exact dat.blOuterMap_split inv fresh st.outerMap hnd hout hl
  have hzero : ∀ l : List ℕ, l.length ≠ (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length →
      ns.outerMap l = 0 := fun l hl => by
    rw [hom]
    unfold OState.blOuterMap
    rw [ite_eq_right hl]
  have hlw : ns.legWord = st.legWord := rfl
  have hp : ns.pieces = st.pieces.map (Piece.pullTo K.flag) := rfl
  have lC : (pl.blC₁ s ++ (pl.blC₂ s).reverse).length = (pl.blC₁ s).length + (pl.blC₂ s).length := by simp
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rw [hp]
  rcases inv.pieces_shape with ⟨P₀, h, -, hm₂⟩ | ⟨P₁, P₂, h, -, -⟩
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    obtain ⟨k, g₁, g₂, hk', h₁, h₂, hR⟩ := old
    rw [hor, e₂, hlw]
    rw [e₁] at hk' h₁ h₂
    have hR' : st.outerMap = fun l₀ => g₁ (l₀.take k) * g₂ (l₀.drop k) := funext hR
    have m₂ : Sum.inr markTwo ∈ A ∨ Sum.inr markTwo ∈ B := by
      have hm : Sum.inr markTwo ∈ st.frame.outerReading := by
        rw [Frame.outerReading_one (fr := st.frame) h]
        exact List.mem_rotate.mpr hm₂
      rw [e₁] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact .inl hm
        · exact absurd hm (inr_not_mem_map_inl _ _)
      · exact .inr hm
    have OL : itemLegs (A ++ (st.blK pl s).map Sum.inl ++ B) = itemLegs A ++ st.blK pl s ++ itemLegs B := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
    have NL : itemLegs (A ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ B) =
        itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
      simp only [List.append_assoc]
    rw [OL] at h₁ h₂
    rw [NL]
    by_cases hA2 : Sum.inr markTwo ∈ A
    · -- the second mark lies before the block: the second interval holds it
      have pm : (fun x : Item => decide (x ≠ Sum.inr markTwo)) (Sum.inr markTwo) = false := by simp
      have tw : ∀ Z : List Item, (A ++ Z ++ B).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
          A.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun Z => by
        rw [List.append_assoc]
        exact takeWhile_append_of_not (p := fun x : Item => decide (x ≠ Sum.inr markTwo)) (a := Sum.inr markTwo)
          pm _ hA2
      rw [tw] at hk'
      have hkle : k ≤ (itemLegs A).length := by
        rw [hk']
        conv_rhs => rw [← List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ Sum.inr markTwo)) (l := A)]
        rw [itemLegs_append, List.length_append]
        omega
      set a := (itemLegs A).take k with ha
      set b := (itemLegs A).drop k with hb
      have hla : a.length = k := by simp only [ha, List.length_take]; omega
      have hPab : itemLegs A = a ++ b := (List.take_append_drop k _).symm
      have Ot : (itemLegs A ++ st.blK pl s ++ itemLegs B).take k = a := by
        rw [hPab, List.append_assoc, List.append_assoc]; exact List.take_left' hla
      have Od : (itemLegs A ++ st.blK pl s ++ itemLegs B).drop k = b ++ st.blK pl s ++ itemLegs B := by
        rw [hPab, List.append_assoc, List.append_assoc, List.drop_left' hla, List.append_assoc]
      have Nt : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).take k = a := by
        rw [hPab]; simp only [List.append_assoc]; exact List.take_left' hla
      have Nd : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).drop k =
          b ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
        rw [hPab]; simp only [List.append_assoc]; rw [List.drop_left' hla]
      refine ⟨k, fun l₁ => if l₁.length = a.length then g₁ l₁ else 0,
        fun l₂ => if l₂.length = (b ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length then
          st.blMap pl Kt s g₂ b.length l₂ else 0, ?_, ?_, ?_, ?_⟩
      · rw [tw]; exact hk'
      · rw [Nt]
        rw [Ot] at h₁
        exact PM.ext h₁ fun l₁ hl₁ => by
          rw [ite_eq_left (by rw [← hl₁.length_eq]; simp [OState.legWord])]
      · rw [Nd]
        rw [Od] at h₂
        have hmem := dat.blMap_mem inv laws hcl fresh hm h₂
        exact PM.ext hmem fun l₂ hl₂ => by
          rw [ite_eq_left (by rw [← hl₂.length_eq]; simp [OState.legWord])]
      · intro l
        have hNl : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length =
            a.length + (b ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length := by
          rw [hPab]; simp only [List.length_append, List.length_reverse]; omega
        by_cases hl : l.length = (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length
        · rw [hsplit l hl]
          have hl' : l.length = a.length + (b.length + (((pl.blC₁ s).length + (pl.blC₂ s).length) +
              (itemLegs B).length)) := by
            rw [hl, hNl]; simp only [List.length_append, List.length_reverse]; omega
          obtain ⟨la, r₁, rfl, hla', hr₁⟩ := split_len _ hl'
          obtain ⟨lb, r₂, rfl, hlb, hr₂⟩ := split_len _ hr₁
          obtain ⟨lc, ls, rfl, hlc, hls⟩ := split_len _ hr₂
          have hPl : (itemLegs A).length = la.length + lb.length := by
            have := congrArg List.length hPab; simp only [List.length_append] at this; omega
          have hkl : k = la.length := by omega
          have e : la ++ (lb ++ (lc ++ ls)) = la ++ lb ++ lc ++ ls := by simp only [List.append_assoc]
          unfold OState.blMap
          rw [hPl, hR', e, hkl, retireMap_mul_left]
          dsimp only
          have t₁ : (la ++ lb ++ lc ++ ls).take la.length = la := by
            simp only [List.append_assoc]; exact List.take_left' rfl
          have t₂ : (la ++ lb ++ lc ++ ls).drop la.length = lb ++ lc ++ ls := by
            simp only [List.append_assoc]; rw [List.drop_left' rfl]
          have g₂ok : (lb ++ lc ++ ls).length = (b ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length := by
            simp only [List.length_append, List.length_reverse]; omega
          rw [t₁, t₂, ite_eq_left hla', ite_eq_left g₂ok, show b.length = lb.length by omega]
        · rw [hzero l hl]
          dsimp only
          by_cases hlk : l.length < k
          · rw [ite_eq_right (show ¬ (l.take k).length = a.length by rw [List.length_take]; omega), zero_mul]
          · rw [ite_eq_right (show ¬ (l.drop k).length = (b ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length by
              rw [List.length_drop]; omega), mul_zero]
    · -- the second mark lies after the block: the first interval holds it
      have hB2 : Sum.inr markTwo ∈ B := m₂.resolve_left hA2
      have allA : ∀ x ∈ A, (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun x hx => by
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact hA2 hx
      have allZ : ∀ (l : List ℕ), ∀ x ∈ l.map (Sum.inl : ℕ → Item),
          (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun l x hx => by
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
        simp
      have tw : ∀ l : List ℕ, (A ++ l.map Sum.inl ++ B).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
          A ++ l.map Sum.inl ++ B.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun l => by
        rw [List.append_assoc, List.takeWhile_append_of_pos allA, List.takeWhile_append_of_pos (allZ l),
          List.append_assoc]
      rw [tw] at hk'
      set tB := B.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) with htB
      set dB := B.dropWhile (fun x => decide (x ≠ Sum.inr markTwo)) with hdB
      have hBtd : itemLegs B = itemLegs tB ++ itemLegs dB := by
        rw [← itemLegs_append, htB, hdB, List.takeWhile_append_dropWhile]
      have hk₂ : k = (itemLegs A ++ st.blK pl s ++ itemLegs tB).length := by
        rw [hk']
        congr 1
        rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
      have eO : itemLegs A ++ st.blK pl s ++ itemLegs B =
          (itemLegs A ++ st.blK pl s ++ itemLegs tB) ++ itemLegs dB := by
        rw [hBtd]; simp only [List.append_assoc]
      have Ot : (itemLegs A ++ st.blK pl s ++ itemLegs B).take k = itemLegs A ++ st.blK pl s ++ itemLegs tB := by
        rw [eO]; exact List.take_left' hk₂.symm
      have Od : (itemLegs A ++ st.blK pl s ++ itemLegs B).drop k = itemLegs dB := by
        rw [eO]; exact List.drop_left' hk₂.symm
      set k' := (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs tB).length with hk'def
      have eN : itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B =
          (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs tB) ++ itemLegs dB := by
        rw [hBtd]; simp only [List.append_assoc]
      have Nt : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).take k' =
          itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs tB := by
        rw [eN]; exact List.take_left' rfl
      have Nd : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).drop k' = itemLegs dB := by
        rw [eN]; exact List.drop_left' rfl
      have hNk : (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length = k' + (itemLegs dB).length := by
        rw [eN, List.length_append]
      refine ⟨k', fun l₁ => if l₁.length = k' then st.blMap pl Kt s g₁ (itemLegs A).length l₁ else 0,
        fun l₂ => if l₂.length = (itemLegs dB).length then g₂ l₂ else 0, ?_, ?_, ?_, ?_⟩
      · rw [tw, hk'def]
        congr 1
        rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
        simp only [List.append_assoc]
      · rw [Nt]
        rw [Ot] at h₁
        have hmem := dat.blMap_mem inv laws hcl fresh hm h₁
        exact PM.ext hmem fun l₁ hl₁ => by
          rw [ite_eq_left (by rw [← hl₁.length_eq]; simp [OState.legWord, hk'def])]
      · rw [Nd]
        rw [Od] at h₂
        exact PM.ext h₂ fun l₂ hl₂ => by
          rw [ite_eq_left (by rw [← hl₂.length_eq]; simp [OState.legWord])]
      · intro l
        by_cases hl : l.length = (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length
        · rw [hsplit l hl]
          have hl' : l.length = (itemLegs A).length + (((pl.blC₁ s).length + (pl.blC₂ s).length) +
              ((itemLegs tB).length + (itemLegs dB).length)) := by
            rw [hl, hBtd]; simp only [List.length_append, List.length_reverse]; omega
          obtain ⟨lp, r₁, rfl, hlp, hr₁⟩ := split_len _ hl'
          obtain ⟨lc, r₂, rfl, hlc, hr₂⟩ := split_len _ hr₁
          obtain ⟨lt, ld, rfl, hlt, hld⟩ := split_len _ hr₂
          have hk'l : (lp ++ lc ++ lt).length = k' := by
            simp only [hk'def, List.length_append, List.length_reverse]; omega
          have hkk : k = lp.length + ((st.blK pl s).map st.ltr).length + lt.length := by
            rw [hk₂]; simp only [List.length_append, List.length_map]; omega
          have e : lp ++ (lc ++ (lt ++ ld)) = lp ++ lc ++ lt ++ ld := by simp only [List.append_assoc]
          unfold OState.blMap
          rw [hR', e, hkk, ← hlp, retireMap_mul_right _ _ _ _ _ lp lc lt ld _ _ hlc]
          dsimp only
          rw [List.take_left' hk'l, List.drop_left' hk'l, ite_eq_left hk'l, ite_eq_left hld]
        · rw [hzero l hl]
          dsimp only
          by_cases hlk : l.length < k'
          · rw [ite_eq_right (show ¬ (l.take k').length = k' by rw [List.length_take]; omega), zero_mul]
          · rw [ite_eq_right (show ¬ (l.drop k').length = (itemLegs dB).length by
              rw [List.length_drop]; omega), mul_zero]
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    rw [hor, hlw, hN]
    change PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap at old
    rw [hO] at old
    exact PM.ext (dat.blMap_mem inv laws hcl fresh hm old) fun l hl => (hsplit l (by
      rw [← hl.length_eq]; simp [OState.legWord])).symm

include inv dat hWo hK in
/-- **The pieces after the move read the marks they read**, `W` outer. -/
theorem BLBase.bl_piece_marks_outer (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s))
    {ws : List (WRec D)} {om : List ℕ → ℂ} {P : Piece D} (hP : P ∈ st.pieces) {m : ℕ}
    (hx : Sum.inr m ∈ st.deco.pieceReading P) :
    Sum.inr m ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading (P.pullTo K.flag) := by
  have hW := BLBase.memW_outer hWo
  by_cases hPW : P = Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)
  · subst hPW
    obtain ⟨X, Y, h₁, h₂⟩ := dat.bl_W_pieceReading inv hWo hK fresh hm (ws := ws) (om := om)
    rw [h₁] at hx
    rw [h₂]
    simp only [List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    · exact .inl (.inl h)
    · exact absurd h (inr_not_mem_map_inl _ _)
    · exact .inr h
  · rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
    cases P with
    | face L' =>
        have hL' : L' ∈ facePieces st.pieces := mem_facePieces hP
        have hne : L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L := fun e => hPW (by rw [e])
        simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_right _ hL') hne)]
        change Sum.inr m ∈ (st.bbDeco pl Kt).reading L'
        rw [inv.bl_reading_other hW (List.mem_append_right _ hL') hne]
        exact hx
    | tree m' t => exact hx

include inv dat hWo hK in
/-- **The outer pieces after the move read the two marks as before**, `W` outer. -/
theorem BLBase.bl_pieces_shape_outer (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s))
    {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (∃ P, (st.blNext pl Kt s K ws st.pieces om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.blNext pl Kt s K ws st.pieces om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P₂ := by
  have hp : (st.blNext pl Kt s K ws st.pieces om).pieces = st.pieces.map (Piece.pullTo K.flag) := rfl
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    exact .inl ⟨P.pullTo K.flag, by rw [hp, h]; rfl, dat.bl_piece_marks_outer inv hWo hK fresh hm hP h₁,
      dat.bl_piece_marks_outer inv hWo hK fresh hm hP h₂⟩
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact .inr ⟨P₁.pullTo K.flag, P₂.pullTo K.flag, by rw [hp, h]; rfl,
      dat.bl_piece_marks_outer inv hWo hK fresh hm hP₁ h₁, dat.bl_piece_marks_outer inv hWo hK fresh hm hP₂ h₂⟩

include inv dat hWo hK in
/-- **A black leaf petal into the outer face keeps each mark read once**: the block and the new legs read in its
place are legs. -/
theorem OState.MarksOnce.blNext_outer (h : st.MarksOnce) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl s)) {om : List ℕ → ℂ} :
    (st.blNext pl Kt s K st.whites st.pieces om).MarksOnce := by
  obtain ⟨A, B, e₁, e₂⟩ := dat.bl_outer_replace inv hWo hK fresh hm (ws := st.whites) (om := om)
  exact h.of_legs e₁ e₂

include inv dat hWo hK in
/-- **The region maps after the move are plane**, `W` outer: the inner faces are kept. -/
theorem BLBase.bl_region_mem_outer {om : List ℕ → ℂ} :
    ∀ w' ∈ (st.blNext pl Kt s K st.whites st.pieces om).whites,
      PM.mem ((st.blNext pl Kt s K st.whites st.pieces om).legWord
        (itemLegs ((st.blNext pl Kt s K st.whites st.pieces om).deco.reading w'.ds))) w'.R := by
  have hW := BLBase.memW_outer hWo
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag)))) w₀.R
  have hL' : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw₀
  rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')),
    inv.bl_reading_other hW (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')]
  exact inv.region_mem _ hw₀

include inv dat hWo hK in
/-- **The inner white faces after the move read no mark**, `W` outer: they are kept. -/
theorem BLBase.bl_inner_marks_outer {om : List ℕ → ℂ} :
    ∀ w' ∈ (st.blNext pl Kt s K st.whites st.pieces om).whites,
      Sum.inr markOne ∉ (st.blNext pl Kt s K st.whites st.pieces om).deco.reading w'.ds ∧
        Sum.inr markTwo ∉ (st.blNext pl Kt s K st.whites st.pieces om).deco.reading w'.ds := by
  have hW := BLBase.memW_outer hWo
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag) ∧
    Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag)
  have hL' : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw₀
  rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')),
    inv.bl_reading_other hW (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')]
  exact inv.inner_marks _ hw₀

include inv dat hWo hK in
/-- Every inner white face keeps its darts, `W` being outer. -/
theorem BLBase.surv_whites_outer : ∀ L' ∈ st.whites.map (·.ds), ∃ x ∈ L', ∃ e, K.flag e = x := by
  have hW := BLBase.memW_outer hWo
  intro L' hL'
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (inv.white_face (List.mem_append_left _ hL')).1.ne_nil
  exact ⟨x, hx, dat.surv_face inv hW hK (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL') x hx⟩

include inv dat hWo hK in
/-- Every outer face keeps a dart, `W` its run. -/
theorem BLBase.surv_outers_outer : ∀ L' ∈ facePieces st.pieces, ∃ x ∈ L', ∃ e, K.flag e = x := by
  have hW := BLBase.memW_outer hWo
  intro L' hL'
  by_cases hne : L' = st.S.right (st.blU pl s) :: st.blR pl s :: w :: L
  · rw [hne]
    exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      dat.surv_run inv hW hK w List.mem_cons_self⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (inv.white_face (List.mem_append_right _ hL')).1.ne_nil
    exact ⟨x, hx, dat.surv_face inv hW hK (List.mem_append_right _ hL') hne x hx⟩

end OuterInv

end SymPlGH.Decision.Even.Open
