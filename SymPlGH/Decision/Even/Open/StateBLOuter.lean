module

public import SymPlGH.Decision.Even.Open.StateBLInv
public import SymPlGH.Decision.Even.Open.StateMergeOuterMap

/-!
# A black leaf petal retired into the outer face

Lemma 14.9 and Theorem 42.1: when the face `W` on the other side of `u` is the outer face
of its component, the closed tree of `u` is retired into the outer map. Read from a mark, the outer reading loses the
block of `W` (the white corner of `u` and the fringes of its edge) and gains the new legs of the graft at the hub in
its place (`BLBase.bl_outer_replace`, by `afterMark_replace`). The new outer map sums the old one against the closed
tree over the summed legs, read by the names of the legs (`OState.blOuterMap`); on the lists of the length of the new
outer reading it is the retirement at the block (`blOuterMap_split`), and it splits with the old map at the second
mark (`retireMap_mul_left`, `retireMap_mul_right`). The regions after the move are the old ones with the closed tree
retired (`BLBase.region_outer`, the field `region` of the frame steps of `LPStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The retirement into one of two factors -/

/-- **A retirement into the second of two factors** of a split map, the block lying after the split. -/
theorem retireMap_mul_left (dim : ℕ → ℕ) (WK : Word) (g₁ g₂ X : List ℕ → ℂ) (a b c s : List ℕ) (n₁ n₂ : ℕ) :
    retireMap dim WK (fun m => g₁ (m.take a.length) * g₂ (m.drop a.length)) X (a.length + b.length) n₁ n₂
        (a ++ b ++ c ++ s) =
      g₁ a * retireMap dim WK g₂ X b.length n₁ n₂ (b ++ c ++ s) := by
  unfold retireMap
  rw [← sumOver_mul_left]
  have hab : (a ++ b).length = a.length + b.length := List.length_append
  have e₁ : (a ++ b ++ c ++ s).take (a.length + b.length) = a ++ b := by
    rw [List.append_assoc (a ++ b)]; exact List.take_left' hab
  have e₂ : (a ++ b ++ c ++ s).drop (a.length + b.length) = c ++ s := by
    rw [List.append_assoc (a ++ b)]; exact List.drop_left' hab
  have e₃ : (b ++ c ++ s).take b.length = b := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have e₄ : (b ++ c ++ s).drop b.length = c ++ s := by
    rw [List.append_assoc]; exact List.drop_left' rfl
  rw [e₁, e₂, e₃, e₄]
  refine sumOver_congr dim WK fun w _ => ?_
  dsimp only
  have f₁ : (a ++ b ++ w ++ ((c ++ s).drop n₁).drop n₂).take a.length = a := by
    rw [List.append_assoc, List.append_assoc]; exact List.take_left' rfl
  have f₂ : (a ++ b ++ w ++ ((c ++ s).drop n₁).drop n₂).drop a.length = b ++ w ++ ((c ++ s).drop n₁).drop n₂ := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' rfl, List.append_assoc]
  rw [f₁, f₂]
  ring

/-- **A retirement into the first of two factors** of a split map, the block lying before the split. -/
theorem retireMap_mul_right (dim : ℕ → ℕ) (WK : Word) (g₁ g₂ X : List ℕ → ℂ) (p c t s : List ℕ) (n₁ n₂ : ℕ)
    (hc : c.length = n₁ + n₂) :
    retireMap dim WK (fun m => g₁ (m.take (p.length + WK.length + t.length)) *
        g₂ (m.drop (p.length + WK.length + t.length))) X p.length n₁ n₂ (p ++ c ++ t ++ s) =
      retireMap dim WK g₁ X p.length n₁ n₂ (p ++ c ++ t) * g₂ s := by
  unfold retireMap
  rw [← sumOver_mul_right]
  have e₁ : (p ++ c ++ t ++ s).take p.length = p := by
    rw [List.append_assoc, List.append_assoc]; exact List.take_left' rfl
  have e₂ : (p ++ c ++ t ++ s).drop p.length = c ++ (t ++ s) := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' rfl]
  have e₃ : (p ++ c ++ t).take p.length = p := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have e₄ : (p ++ c ++ t).drop p.length = c ++ t := by
    rw [List.append_assoc]; exact List.drop_left' rfl
  have hc₁ : n₁ ≤ c.length := by omega
  have ld : (c.drop n₁).length = n₂ := by rw [List.length_drop]; omega
  have t₁ : ∀ r : List ℕ, (c ++ r).take n₁ = c.take n₁ := fun r => List.take_append_of_le_length hc₁
  have t₂ : ∀ r : List ℕ, ((c ++ r).drop n₁).take n₂ = c.drop n₁ := fun r => by
    rw [List.drop_append_of_le_length hc₁]; exact List.take_left' ld
  have t₃ : ∀ r : List ℕ, ((c ++ r).drop n₁).drop n₂ = r := fun r => by
    rw [List.drop_append_of_le_length hc₁]; exact List.drop_left' ld
  rw [e₁, e₂, e₃, e₄, t₁, t₂, t₃, t₁, t₂, t₃]
  refine sumOver_congr dim WK fun w hw => ?_
  have lw : w.length = WK.length := hw.length_eq.symm
  have hl : (p ++ w ++ t).length = p.length + WK.length + t.length := by simp only [List.length_append, lw]
  dsimp only
  have f₁ : (p ++ w ++ (t ++ s)).take (p.length + WK.length + t.length) = p ++ w ++ t := by
    rw [← List.append_assoc]; exact List.take_left' hl
  have f₂ : (p ++ w ++ (t ++ s)).drop (p.length + WK.length + t.length) = s := by
    rw [← List.append_assoc]; exact List.drop_left' hl
  rw [f₁, f₂]
  ring

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The outer map after the retirement -/

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (s : Bool)

/-- **The outer map after a black leaf petal retired into the outer face**, read by the names of the legs: on the
index lists `l` of the length of the new outer reading `N`, the sum over the summed legs of the closed tree of the old
map `R` on the old outer reading `O`, the closed tree and the indicators joining its new legs to those of `N`. -/
def blOuterMap (O N : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ := fun l =>
  if l.length = N.length then
    sumVars (fun n => Kt.dim (st.ltr n).1) (st.blKc pl s) (fun ℓ'' => R (O.map ℓ'') *
      closedState (Kt.strand s) (pl.blT s) (st.blG pl Kt s) (st.blKc pl s) ((st.blKc pl s).map ℓ'') *
        (joinVal (pl.blD₁ s) (pl.blC₁ s) ℓ'' * joinVal (pl.blD₂ s) (pl.blC₂ s) ℓ'')) (assign (fun _ => 0) N l)
  else 0

variable (K : OpenCut st.S st.C)

/-- **The outer map after a black leaf petal retired into the outer face**: `blOuterMap` from the old outer reading
to the new one, the inner white faces `ws` and the pieces kept. -/
def blOM (ws : List (WRec D)) : List ℕ → ℂ :=
  st.blOuterMap pl Kt s (itemLegs st.frame.outerReading)
    (itemLegs (st.blNext pl Kt s K ws st.pieces st.outerMap).frame.outerReading) st.outerMap

end OState

section Split

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The outer map after the retirement is the retirement at the block** on the lists of the length of the new
outer reading. -/
theorem BLBase.blOuterMap_split (fresh : BBFresh Kt st pl) {P S : List ℕ} (R : List ℕ → ℂ)
    (hnd : (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S).Nodup)
    (hout : ∀ n ∈ P ++ S ++ pl.blC₁ s ++ pl.blC₂ s, n ∉ st.blKc pl s) {l : List ℕ}
    (hl : l.length = (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S).length) :
    st.blOuterMap pl Kt s (P ++ st.blK pl s ++ S) (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S) R l =
      st.blMap pl Kt s R P.length l := by
  unfold OState.blOuterMap
  rw [ite_eq_left hl]
  set ℓ := assign (fun _ => 0) (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S) l
  have hmap : (P ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ S).map ℓ = l := map_assign _ _ l hnd hl
  have hd₁ : (pl.blC₁ s).map (fun n => (st.ltr n).1) = (pl.blD₁ s).map (fun n => (st.ltr n).1) := by
    have h := fresh.letters_c₁ s
    have e₁ : (pl.blC₁ s).map (fun n => (st.ltr n).1) = ((pl.blC₁ s).map st.ltr).map Prod.fst := by
      rw [List.map_map]; rfl
    have e₂ : (pl.blD₁ s).map (fun n => (st.ltr n).1) = (((pl.blD₁ s).map st.ltr).map flipLetter).map Prod.fst := by
      rw [List.map_map, List.map_map]; rfl
    rw [e₁, e₂, h]
  conv_rhs => rw [← hmap]
  exact (retireMap_closedOn_value Kt.dim st.ltr (Kt.strand s) (pl.blT s) (st.blG pl Kt s) R P (st.blK pl s) S
    (pl.blC₁ s) (pl.blC₂ s) (pl.blD₁ s) (pl.blD₂ s) ℓ (dat.blKc_nodup inv fresh) hout hd₁).symm

end Split

/-! ### The outer reading after the move, `W` outer -/

section OuterRead

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} (hWo : Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.pieces)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include hWo in
/-- `W` is an outer face. -/
theorem BLBase.memW_outer :
    (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
  List.mem_append_right _ (mem_facePieces hWo)

include inv hWo in
/-- The inner white faces are not `W`. -/
theorem BLBase.white_ne_outer {L' : List D} (hL' : L' ∈ st.whites.map (·.ds)) :
    L' ≠ st.S.right (st.blU pl s) :: st.blR pl s :: w :: L := by
  intro e
  rw [e] at hL'
  exact inv.face_parts.2.2.2 (st.S.right (st.blU pl s)) (List.mem_flatten.mpr ⟨_, hL', List.mem_cons_self⟩)
    (List.mem_flatten.mpr ⟨_, mem_facePieces hWo, List.mem_cons_self⟩)

include inv dat in
/-- **The white corner of `u` holds legs only**, `u` carrying no mark. -/
theorem BLBase.seg_u_legs (hm : ¬ st.markedP (st.blU pl s)) :
    st.seg (st.blU pl s) = (itemLegs (st.seg (st.blU pl s))).map Sum.inl := by
  refine eq_map_inl_of_legs fun x hx => ?_
  rcases inv.seg_items _ (dat.white_u inv) x hx with h | h | h
  · exact h
  · exact absurd ⟨_, dat.memU, .inr List.mem_cons_self, .inl (by rw [dat.items_u inv, ← h]; exact hx)⟩ hm
  · exact absurd ⟨_, dat.memU, .inr List.mem_cons_self, .inr (by rw [dat.items_u inv, ← h]; exact hx)⟩ hm

include inv dat hWo hK in
/-- **The reading of `W` before and after the move**: the block in the middle replaced by the new legs of the graft
at the hub. -/
theorem BLBase.bl_W_pieceReading (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) {ws : List (WRec D)}
    {om : List ℕ → ℂ} :
    ∃ X Y, st.deco.pieceReading (Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)) =
        X ++ (st.blK pl s).map Sum.inl ++ Y ∧
      (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading
          ((Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)).pullTo K.flag) =
        X ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ Y := by
  have hW := BLBase.memW_outer hWo
  obtain ⟨cyc, -⟩ := inv.white_face hW
  obtain ⟨r₁, r₂⟩ := dat.bl_readings inv (Kt := Kt) cyc
  refine ⟨st.deco.chain (st.blR pl s) (w :: L) ++ (st.deco.fringeLegs (st.S.right (st.blR pl s))).map Sum.inl,
    st.seg (st.blH pl s), ?_, ?_⟩
  · change st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) = _
    rw [r₁, dat.seg_u_legs inv hm]
    simp only [OState.blK, List.map_append, List.append_assoc]
    rfl
  · rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
    have out₁ : ∀ e, K.flag e ≠ st.S.right (st.blU pl s) := fun e he => by
      have hk := (hK _).mp ⟨e, he⟩
      rcases (st.bl_re_iff pl s (st.S.right (st.blU pl s))).mpr (.inl rfl) with h' | h'
      · exact hk.2.2.1 h'
      · exact hk.2.2.2 h'
    have out₂ : ∀ e, K.flag e ≠ st.blR pl s := fun e he => by
      have hk := (hK _).mp ⟨e, he⟩
      rcases (st.bl_re_iff pl s (st.blR pl s)).mpr (.inr rfl) with h' | h'
      · exact hk.2.2.1 h'
      · exact hk.2.2.2 h'
    simp only [Piece.pullTo, Piece.map]
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂, pullList_map_of_surv _ (dat.surv_run inv hW hK)]
    show (st.bbDeco pl Kt).reading (w :: L) = _
    have hgi : (st.blGh pl Kt s).items = (st.blGh pl Kt s).legs.map Sum.inl := by
      have e := eq_map_inl_of_legs (items_legs_of_leaves (BLBase.leaves_gh inv (pl := pl) (Kt := Kt) (s := s)))
      rwa [show itemLegs (st.blGh pl Kt s).items = (st.blGh pl Kt s).legs from (CTree.legs_eq_items _).symm] at e
    rw [r₂, hgi, dat.legs_gh inv fresh]
    simp only [List.map_append, List.append_assoc]
    rfl

include inv dat hWo hK in
/-- **The outer reading after the move, `W` outer**: read from the marks, the block of `W` replaced by the new legs
of the graft at the hub, away from the marks (`afterMark_replace`). -/
theorem BLBase.bl_outer_replace (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) {ws : List (WRec D)}
    {om : List ℕ → ℂ} :
    ∃ A B, st.frame.outerReading = A ++ (st.blK pl s).map Sum.inl ++ B ∧
      (st.blNext pl Kt s K ws st.pieces om).frame.outerReading =
        A ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ B := by
  have hW := BLBase.memW_outer hWo
  obtain ⟨X, Y, h₁, h₂⟩ := dat.bl_W_pieceReading inv hWo hK fresh hm (ws := ws) (om := om)
  set W := st.S.right (st.blU pl s) :: st.blR pl s :: w :: L with hWdef
  have hWp : W ∈ facePieces st.pieces := mem_facePieces hWo
  have all : ∀ {M : List D}, M ∈ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => List.mem_append_right _ hM
  have same : ∀ P ∈ st.pieces, P ≠ Piece.face W →
      (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading (P.pullTo K.flag) = st.deco.pieceReading P := by
    intro P hP' hne
    rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
    cases P with
    | face L' =>
        have hL' : L' ∈ facePieces st.pieces := mem_facePieces hP'
        have hne' : L' ≠ W := fun e => hne (by rw [e])
        simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_right _ hL') hne')]
        exact inv.bl_reading_other hW (List.mem_append_right _ hL') hne'
    | tree m t => rfl
  have markOff : ∀ m, Sum.inr m ∈ st.deco.pieceReading (Piece.face W) → Sum.inr m ∈ X ++ Y := fun m hm' => by
    rw [h₁] at hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · rcases List.mem_append.mp hm' with hm' | hm'
      · exact List.mem_append_left _ hm'
      · exact absurd hm' (inr_not_mem_map_inl _ _)
    · exact List.mem_append_right _ hm'
  have hp : ∀ {ps : List (Piece D)}, st.pieces = ps →
      (st.blNext pl Kt s K ws st.pieces om).frame.pieces = ps.map (Piece.pullTo K.flag) := fun h => by
    show st.pieces.map (Piece.pullTo K.flag) = _
    rw [h]
  rcases inv.pieces_shape with ⟨P, h, hm₁, -⟩ | ⟨P₁, P₂, h, hm₁, hm₂⟩
  · have eP : P = Piece.face W := by rw [h] at hWo; exact (List.mem_singleton.mp hWo).symm
    subst eP
    obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace X Y ((st.blK pl s).map Sum.inl)
      ((pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl) markOne (markOff _ hm₁) (inr_not_mem_map_inl _ _)
      (inr_not_mem_map_inl _ _)
    refine ⟨A', B', ?_, ?_⟩
    · rw [Frame.outerReading_one (fr := st.frame) h]
      show afterMark (st.deco.pieceReading (Piece.face W)) markOne = _
      rw [h₁, e₁]
    · rw [Frame.outerReading_one (hp h)]
      show afterMark ((st.blNext pl Kt s K ws st.pieces om).deco.pieceReading ((Piece.face W).pullTo K.flag))
        markOne = _
      rw [h₂, e₂]
  · have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rcases List.mem_cons.mp (show Piece.face W ∈ [P₁, P₂] from h ▸ hWo) with e | e
    · subst e
      have hne : P₂ ≠ Piece.face W := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace X Y ((st.blK pl s).map Sum.inl)
        ((pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl) markOne (markOff _ hm₁) (inr_not_mem_map_inl _ _)
        (inr_not_mem_map_inl _ _)
      have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨A', B' ++ afterMark (st.deco.pieceReading P₂) markTwo, ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading (Piece.face W)) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo = _
        rw [h₁, e₁]
        simp only [List.append_assoc]
      · rw [Frame.outerReading_two (hp h)]
        show afterMark ((st.blNext pl Kt s K ws st.pieces om).deco.pieceReading ((Piece.face W).pullTo K.flag))
            markOne ++ afterMark ((st.blNext pl Kt s K ws st.pieces om).deco.pieceReading (P₂.pullTo K.flag))
            markTwo = _
        rw [h₂, e₂, same P₂ hP₂ hne]
        simp only [List.append_assoc]
    · rw [List.mem_singleton] at e
      subst e
      have hne : P₁ ≠ Piece.face W := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace X Y ((st.blK pl s).map Sum.inl)
        ((pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl) markTwo (markOff _ hm₂) (inr_not_mem_map_inl _ _)
        (inr_not_mem_map_inl _ _)
      have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
      refine ⟨afterMark (st.deco.pieceReading P₁) markOne ++ A', B', ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading (Piece.face W)) markTwo = _
        rw [h₁, e₁]
        simp only [List.append_assoc]
      · rw [Frame.outerReading_two (hp h)]
        show afterMark ((st.blNext pl Kt s K ws st.pieces om).deco.pieceReading (P₁.pullTo K.flag)) markOne ++
            afterMark ((st.blNext pl Kt s K ws st.pieces om).deco.pieceReading ((Piece.face W).pullTo K.flag))
              markTwo = _
        rw [h₂, e₂, same P₁ hP₁ hne]
        simp only [List.append_assoc]

end OuterRead

/-! ### The regions after the move, `W` outer -/

section RegionOuter

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} (hWo : Piece.face (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∈ st.pieces)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include inv dat hWo hK in
/-- **The inner white faces after the move at the original addresses** are kept, `W` being outer. -/
theorem BLBase.frameD_whites_outer {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD K (st.blData pl Kt s K st.whites ps om)).whites = st.whites := by
  have hW := BLBase.memW_outer hWo
  show (st.whites.map (fun w => (⟨pullList K.flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map K.flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.whites]
  refine List.map_congr_left fun w' hw' => ?_
  have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_left _ hL')
    (BLBase.white_ne_outer inv hWo hL'))]

include inv dat in
/-- **The legs of the outer reading around the block**: those before and after the block are old legs, distinct and
apart from the block, and with the new legs read in place of the block they are distinct. -/
theorem BLBase.outer_legs_around (fresh : BBFresh Kt st pl) {A B : List Item}
    (e₁ : st.frame.outerReading = A ++ (st.blK pl s).map Sum.inl ++ B) :
    (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).Nodup ∧
      ∀ n ∈ itemLegs A ++ itemLegs B ++ pl.blC₁ s ++ pl.blC₂ s, n ∉ st.blKc pl s := by
  have nd := inv.outer_legs_nodup
  rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at nd
  have legsO := inv.outer_legs
  rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at legsO
  have ndF := (pl.bl_fresh_perm s).nodup_iff.mpr fresh.fresh_nodup
  have hfC : ∀ n ∈ pl.blC₁ s ++ pl.blC₂ s, n ∈ pl.fresh := fun n hn =>
    (pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_right _ hn)
  have hfD : ∀ n ∈ pl.blD₁ s ++ pl.blD₂ s, n ∈ pl.fresh := fun n hn =>
    (pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ hn)
  have ndC : (pl.blC₁ s ++ (pl.blC₂ s).reverse).Nodup := by
    have h := (List.nodup_append.mp ndF).2.1
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp h).1, List.nodup_reverse.mpr (List.nodup_append.mp h).2.1,
      fun a ha b hb e => (List.nodup_append.mp h).2.2 a ha b (List.mem_reverse.mp hb) e⟩
  have ndAB := List.nodup_append.mp nd
  have ndA := List.nodup_append.mp ndAB.1
  have oldA : ∀ n ∈ itemLegs A, n ∈ st.legs := fun n hn => legsO n (List.mem_append_left _ (List.mem_append_left _ hn))
  have oldB : ∀ n ∈ itemLegs B, n ∈ st.legs := fun n hn => legsO n (List.mem_append_right _ hn)
  have Coff : ∀ n ∈ pl.blC₁ s ++ (pl.blC₂ s).reverse, n ∉ st.legs := fun n hn h => by
    refine fresh.fresh n h (hfC n ?_)
    rcases List.mem_append.mp hn with hn | hn
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (List.mem_reverse.mp hn)
  refine ⟨?_, ?_⟩
  · have e : itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B =
        itemLegs A ++ ((pl.blC₁ s ++ (pl.blC₂ s).reverse) ++ itemLegs B) := by simp only [List.append_assoc]
    rw [e]
    refine List.nodup_append.mpr ⟨ndA.1, List.nodup_append.mpr ⟨ndC, ndAB.2.1, fun a ha b hb e => Coff a ha
      (by rw [e]; exact oldB b hb)⟩, fun a ha b hb e => ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact Coff b hb (by rw [← e]; exact oldA a ha)
    · exact ndAB.2.2 a (List.mem_append_left _ ha) b hb e
  · intro n hn hKc
    unfold OState.blKc at hKc
    rw [List.append_assoc] at hKc
    have hcases : n ∈ itemLegs A ∨ n ∈ itemLegs B ∨ n ∈ pl.blC₁ s ++ pl.blC₂ s := by
      simp only [List.mem_append] at hn ⊢
      tauto
    rcases hcases with h | h | h
    · rcases List.mem_append.mp hKc with h' | h'
      · exact ndA.2.2 n h n h' rfl
      · exact fresh.fresh n (oldA n h) (hfD n h')
    · rcases List.mem_append.mp hKc with h' | h'
      · exact ndAB.2.2 n (List.mem_append_right _ h') n h rfl
      · exact fresh.fresh n (oldB n h) (hfD n h')
    · rcases List.mem_append.mp hKc with h' | h'
      · exact fresh.fresh n (dat.blK_mem inv n h') (hfC n h)
      · exact (List.nodup_append.mp ndF).2.2 n h' n h rfl

include inv dat hWo hK in
/-- **The regions after a black leaf petal into the outer face** (the field `region` of `LPStepX` and `LPStepY`): the
outer map retires the closed tree of `u`, the rest is kept. -/
theorem BLBase.region_outer (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) (κ ℓ' : ℕ → ℕ) :
    (st.frameD K (st.blData pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites))).regionProd ℓ' *
      (st.frameD K (st.blData pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites))).outerVal Kt κ ℓ' =
    sumVars ((st.frameD K (st.blData pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites))).ldim Kt)
      (st.blKc pl s)
      (fun ℓ'' => (∑ c : Fin Kt.q, (pl.blT s).val (Kt.strand s) c.val κ ℓ'' *
          (st.blG pl Kt s).val (Kt.strand s) c.val κ ℓ'') *
        (st.frame.regionProd ℓ'' * st.frame.outerVal Kt κ ℓ'' *
          (joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ''))) ℓ' := by
  have hW := BLBase.memW_outer hWo
  obtain ⟨A, B, e₁, e₂⟩ := dat.bl_outer_replace inv hWo hK fresh hm (ws := st.whites) (om := st.outerMap)
  obtain ⟨hnd, hout⟩ := dat.outer_legs_around inv fresh e₁
  have hj : ∀ ℓ'' : ℕ → ℕ, joinVal pl.zpx pl.zpy ℓ'' * joinVal pl.zLx pl.zLy ℓ'' =
      joinVal (pl.blD₁ s) (pl.blC₁ s) ℓ'' * joinVal (pl.blD₂ s) (pl.blC₂ s) ℓ'' := fun ℓ'' => (pl.bl_joins s ℓ'').symm
  simp only [hj]
  have hO : itemLegs st.frame.outerReading = itemLegs A ++ st.blK pl s ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs (st.blNext pl Kt s K st.whites st.pieces st.outerMap).frame.outerReading =
      itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    simp only [List.append_assoc]
  have hR : (st.frameD K (st.blData pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites))).outerReading =
      (st.blNext pl Kt s K st.whites st.pieces st.outerMap).frame.outerReading :=
    Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)
  have hlegsC := dat.legs_closed inv fresh
  have inKc : ∀ n ∈ (pl.blT s).legs ++ (st.blG pl Kt s).legs, n ∈ st.blKc pl s := fun n hn => by
    rw [hlegsC] at hn
    unfold OState.blKc
    simp only [List.mem_append, List.mem_reverse] at hn ⊢
    tauto
  refine bl_region_outer (Kt.strand s) κ ℓ' (itemLegs A) (st.blK pl s) (itemLegs B) (pl.blC₁ s) (pl.blC₂ s)
    (pl.blD₁ s) (pl.blD₂ s) (pl.blT s) (st.blG pl Kt s) (dat.frameD_whites_outer inv hWo hK)
    (fun w' hw' => ⟨?_, ?_⟩) ?_ hO (by rw [hR, hN]) ?_ ?_ (dat.blKc_nodup inv fresh) hout ?_
    (dat.leavesU inv hm) (BLBase.leaves_g inv) (fun n hn => inKc n (List.mem_append_left _ hn))
    (fun n hn => inKc n (List.mem_append_right _ hn))
  · have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
    exact inv.bl_reading_other hW (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')
  · have hL' : w'.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw'
    exact dat.Kc_off_face inv fresh hW (List.mem_append_left _ hL') (BLBase.white_ne_outer inv hWo hL')
  · show st.blOM pl Kt s K st.whites ((itemLegs (st.frameD K (st.blData pl Kt s K st.whites st.pieces
      (st.blOM pl Kt s K st.whites))).outerReading).map ℓ') = _
    rw [hR, hN]
    unfold OState.blOM
    rw [hO, hN]
    exact dat.blOuterMap_split inv fresh st.outerMap hnd hout (by simp only [List.length_map])
  · show ((st.frameD K (st.blData pl Kt s K st.whites st.pieces (st.blOM pl Kt s K st.whites))).pieces.map
      fun Q => pieceVal Kt Q κ ℓ').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod
    show (((st.pieces.map (Piece.pullTo K.flag)).map (Piece.map K.flag)).map fun Q => pieceVal Kt Q κ ℓ').prod = _
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun P _ => ?_
    cases P <;> rfl
  · intro ℓ'' h
    show (st.pieces.map fun Q => pieceVal Kt Q κ ℓ'').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod
    congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L' => rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ'' = t.val (Kt.strand false) (κ m) κ ℓ'
        exact CTree.val_congr_legs t _ κ fun n hn => h n (dat.Kc_off_piece inv fresh hP n hn)
  · have h := fresh.letters_c₁ s
    show (pl.blC₁ s).map (fun n => (st.ltr n).1) = (pl.blD₁ s).map (fun n => (st.ltr n).1)
    have e₁' : (pl.blC₁ s).map (fun n => (st.ltr n).1) = ((pl.blC₁ s).map st.ltr).map Prod.fst := by
      rw [List.map_map]; rfl
    have e₂' : (pl.blD₁ s).map (fun n => (st.ltr n).1) =
        (((pl.blD₁ s).map st.ltr).map flipLetter).map Prod.fst := by
      rw [List.map_map, List.map_map]; rfl
    rw [e₁', e₂', h]

end RegionOuter

end SymPlGH.Decision.Even.Open
