module

public import SymPlGH.Decision.Even.Open.StateBLStep

/-!
# The invariant after a black leaf petal, the parts read off the faces

Lemmas 14.5 and 14.9 and Theorem 42.1: the facts of the invariant after a black leaf petal
that do not read the records of the two ends. The corner names are kept, so the black corners after the move have
distinct names, never marks, and the summed names are the names of the corners of the black faces after the move;
the white corners hold legs and marks; the fringes and the detached trees are kept (`bl_cname_inj`, `bl_cname_mark`,
`BLBase.bl_corners`, `BLBase.bl_seg_items`, `bl_fringe_ok`, `bl_piece_ok`). When `W` is inner, `W` reads the new
legs of the graft at the hub in place of the block, so its new map is plane and it reads no mark, the other faces are
kept, and the outer region with its pieces, reading and map is kept (`BLBase.bl_region_mem_inner`,
`BLBase.bl_inner_marks_inner`, `BLBase.bl_outerReading_inner`, `BLBase.bl_pieces_shape_inner`,
`BLBase.bl_outer_ok_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool}
  {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv in
/-- **The black corners after the move have distinct names**: the names are kept. -/
theorem bl_cname_inj : ∀ e e', (st.blNext pl Kt s K ws ps om).black e = true →
    (st.blNext pl Kt s K ws ps om).black e' = true →
      (st.blNext pl Kt s K ws ps om).cname e = (st.blNext pl Kt s K ws ps om).cname e' → e = e' := by
  intro e e' he he' h
  rw [OState.blNext, OState.onCut_black] at he he'
  exact K.flag.injective (inv.cname_inj _ _ he he' h)

include inv in
/-- **The black corners after the move are not named as marks.** -/
theorem bl_cname_mark : ∀ e, (st.blNext pl Kt s K ws ps om).black e = true →
    (st.blNext pl Kt s K ws ps om).cname e ≠ markOne ∧ (st.blNext pl Kt s K ws ps om).cname e ≠ markTwo := by
  intro e he
  rw [OState.blNext, OState.onCut_black] at he
  exact inv.cname_mark _ he

include inv in
/-- **The fringes after the move** are fringes of the state. -/
theorem bl_fringe_ok : ∀ e, ∀ f ∈ (st.blNext pl Kt s K ws ps om).fringes e, f.2.leaves = [] ∧
    f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = (st.blNext pl Kt s K ws ps om).legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) :=
  fun e f hf => inv.fringe_ok (K.flag e) f hf

include inv in
/-- **The detached trees after the move** are detached trees of the state, when the pieces after the move carry no
new tree. -/
theorem bl_piece_ok (hps : ∀ m t, Piece.tree m t ∈ ps → Piece.tree m t ∈ st.pieces) :
    ∀ m t, Piece.tree m t ∈ (st.blNext pl Kt s K ws ps om).pieces → (m = markOne ∨ m = markTwo) ∧
      (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
      t.word (Kt.strand false) = (st.blNext pl Kt s K ws ps om).legWord t.legs ∧ t.DecsIn (decs false) :=
  fun m t ht => inv.piece_ok m t (hps m t (mem_pullTo_tree K.flag ht))

variable (dat : BLBase st pl s) (hK : st.BBCut pl K)

include inv dat hK in
/-- **The summed names after the move** are the names of the corners of the black faces after the move. -/
theorem BLBase.bl_corners : (st.blNext pl Kt s K ws ps om).corners.Perm
    ((st.blNext pl Kt s K ws ps om).blacks.flatten.map
      fun e => (st.blNext pl Kt s K ws ps om).cname ((st.blNext pl Kt s K ws ps om).S.right e)) :=
  dat.toBBBase.bb_corners inv hK (ws := ws) (ps := ps) (om := om)

include inv dat in
/-- **The white corners after the move hold legs and marks only.** -/
theorem BLBase.bl_seg_items :
    ∀ e, (st.blNext pl Kt s K ws ps om).black e = false → ∀ x ∈ (st.blNext pl Kt s K ws ps om).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo :=
  dat.toBBBase.bb_seg_items inv (K := K) (ws := ws) (ps := ps) (om := om)

end Names

/-! ### `W` inner -/

section Inner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
  (hWi : st.whites = ⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ :: restW)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

/-- The readings after the move, at the original addresses. -/
theorem OState.blNext_reading {st : OState D} {pl : BBPlan D} {Kt : OpenKit} {s : Bool} {K : OpenCut st.S st.C}
    {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ} (L' : List K.Dart) :
    (st.blNext pl Kt s K ws ps om).deco.reading L' = (st.bbDeco pl Kt).reading (L'.map K.flag) :=
  OState.onCut_reading st K (st.blData pl Kt s K ws ps om) rfl L'

include inv dat hWi hK in
/-- **The outer reading after the move** is the outer reading of the state, `W` being inner. -/
theorem BLBase.bl_outerReading_inner {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.blNext pl Kt s K ws st.pieces om).frame.outerReading = st.frame.outerReading := by
  rw [← dat.frameD_outerReading inv hWi hK (ws := ws) (om := om)]
  exact (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat hWi hK in
/-- The reading of an outer piece after the move, at the original addresses, is its reading in the state. -/
theorem BLBase.bl_pieceReading_inner {ws : List (WRec D)} {om : List ℕ → ℂ} {P : Piece D} (hP : P ∈ st.pieces) :
    (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading (P.pullTo K.flag) = st.deco.pieceReading P := by
  have hW := BLBase.memW_inner hWi
  rw [OState.blNext, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L' =>
      have hL := mem_facePieces hP
      simp only [Piece.pullTo, Piece.map]
      rw [pullList_map_of_surv _ (dat.surv_face inv hW hK (List.mem_append_right _ hL) (BLBase.outer_ne inv hWi hL))]
      exact inv.bl_reading_other hW (List.mem_append_right _ hL) (BLBase.outer_ne inv hWi hL)
  | tree m t => rfl

include inv dat hWi hK in
/-- **The outer pieces after the move read the two marks as before**, `W` being inner. -/
theorem BLBase.bl_pieces_shape_inner {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (∃ P, (st.blNext pl Kt s K ws st.pieces om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.blNext pl Kt s K ws st.pieces om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.blNext pl Kt s K ws st.pieces om).deco.pieceReading P₂ := by
  have hp : (st.blNext pl Kt s K ws st.pieces om).pieces = st.pieces.map (Piece.pullTo K.flag) := rfl
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    refine .inl ⟨P.pullTo K.flag, by rw [hp, h]; rfl, ?_, ?_⟩ <;>
      rw [dat.bl_pieceReading_inner inv hWi hK hP]
    · exact h₁
    · exact h₂
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine .inr ⟨P₁.pullTo K.flag, P₂.pullTo K.flag, by rw [hp, h]; rfl, ?_, ?_⟩
    · rw [dat.bl_pieceReading_inner inv hWi hK hP₁]
      exact h₁
    · rw [dat.bl_pieceReading_inner inv hWi hK hP₂]
      exact h₂

include inv dat hWi hK in
/-- **The outer region after the move is plane**: its reading and its map are kept, `W` being inner. -/
theorem BLBase.bl_outer_ok_inner {ws : List (WRec D)} :
    (st.blNext pl Kt s K ws st.pieces st.outerMap).OuterPlane Kt PM := by
  have hor := dat.bl_outerReading_inner inv hWi hK (ws := ws) (om := st.outerMap)
  have hom : (st.blNext pl Kt s K ws st.pieces st.outerMap).outerMap = st.outerMap := rfl
  have hlw : (st.blNext pl Kt s K ws st.pieces st.outerMap).legWord = st.legWord := rfl
  have hp : (st.blNext pl Kt s K ws st.pieces st.outerMap).pieces = st.pieces.map (Piece.pullTo K.flag) := rfl
  have old := inv.outer_ok
  set ns := st.blNext pl Kt s K ws st.pieces st.outerMap with hns
  unfold OState.OuterPlane at old ⊢
  rw [hp]
  rcases inv.pieces_one_two with ⟨P, h⟩ | ⟨P₁, P₂, h⟩
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    rw [hor, hom, hlw]
    exact old
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    rw [hor, hom, hlw]
    exact old

include inv dat hWi hK in
/-- **The region maps after the move are plane**: `W` by `retire_closed_mem`, the other faces as before. -/
theorem BLBase.bl_region_mem_inner (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) {om : List ℕ → ℂ} :
    ∀ w' ∈ (st.blNext pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
        st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces om).whites,
      PM.mem ((st.blNext pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
        st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces om).legWord
          (itemLegs ((st.blNext pl Kt s K (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L,
            st.blMap pl Kt s R (st.blP pl s w L).length⟩ :: restW) st.pieces om).deco.reading w'.ds))) w'.R := by
  have hW := BLBase.memW_inner hWi
  obtain ⟨cyc, -⟩ := inv.white_face hW
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag)))) w₀.R
  rcases List.mem_cons.mp hw₀ with h | h
  · rw [h]
    change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading
      ((pullList K.flag (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)).map K.flag))))
      (st.blMap pl Kt s R (st.blP pl s w L).length)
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
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂, pullList_map_of_surv _ (dat.surv_run inv hW hK)]
    obtain ⟨r₁, r₂⟩ := dat.bl_reading_legs inv fresh (Kt := Kt) cyc
    have hR := inv.region_mem _ (show (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ : WRec D) ∈ st.whites by
      rw [hWi]; exact List.mem_cons_self)
    change PM.mem (st.legWord (itemLegs (st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L)))) R
      at hR
    rw [r₁] at hR
    rw [r₂]
    exact dat.blMap_mem inv laws hcl fresh hm hR
  · have hL' : w₀.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
      rw [hWi]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w₀, h, rfl⟩))
    rw [pullList_map_of_surv _ (dat.surv_face inv hW hK hL' (BLBase.restW_ne inv hWi h)),
      inv.bl_reading_other hW hL' (BLBase.restW_ne inv hWi h)]
    exact inv.region_mem _ (by rw [hWi]; exact List.mem_cons_of_mem _ h)

include inv dat hWi hK in
/-- **The inner white faces after the move read no mark**, `W` reading the graft at the hub in place of the block. -/
theorem BLBase.bl_inner_marks_inner {ws : List (WRec D)} (hws : ws.map (·.ds) = st.whites.map (·.ds))
    {om : List ℕ → ℂ} :
    ∀ w' ∈ (st.blNext pl Kt s K ws st.pieces om).whites,
      Sum.inr markOne ∉ (st.blNext pl Kt s K ws st.pieces om).deco.reading w'.ds ∧
        Sum.inr markTwo ∉ (st.blNext pl Kt s K ws st.pieces om).deco.reading w'.ds := by
  have hW := BLBase.memW_inner hWi
  obtain ⟨cyc, -⟩ := inv.white_face hW
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag) ∧
    Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList K.flag w₀.ds).map K.flag)
  have hds : w₀.ds ∈ st.whites.map (·.ds) := by rw [← hws]; exact List.mem_map_of_mem hw₀
  obtain ⟨w₁, hw₁, e₁⟩ := List.mem_map.mp hds
  rw [← e₁]
  by_cases hne : w₁.ds = st.S.right (st.blU pl s) :: st.blR pl s :: w :: L
  · rw [hne]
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
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂, pullList_map_of_surv _ (dat.surv_run inv hW hK)]
    obtain ⟨r₁, r₂⟩ := dat.bl_readings inv (Kt := Kt) cyc
    have o := inv.inner_marks _ (show (⟨st.S.right (st.blU pl s) :: st.blR pl s :: w :: L, R⟩ : WRec D) ∈ st.whites by
      rw [hWi]; exact List.mem_cons_self)
    change Sum.inr markOne ∉ st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) ∧
      Sum.inr markTwo ∉ st.deco.reading (st.S.right (st.blU pl s) :: st.blR pl s :: w :: L) at o
    rw [r₁] at o
    rw [r₂]
    have noMark : ∀ m, Sum.inr m ∉ st.deco.chain (st.blR pl s) (w :: L) ++
        (st.deco.fringeLegs (st.S.right (st.blR pl s))).map Sum.inl ++
        (st.seg (st.blU pl s) ++ (st.deco.fringeLegs (st.blU pl s)).map Sum.inl) ++ st.seg (st.blH pl s) →
        Sum.inr m ∉ st.deco.chain (st.blR pl s) (w :: L) ++ (st.blGh pl Kt s).items ++ st.seg (st.blH pl s) := by
      intro m n hm
      simp only [List.mem_append] at hm n
      rcases hm with (h' | h') | h'
      · exact n (.inl (.inl (.inl h')))
      · obtain ⟨k, hk⟩ := items_legs_of_leaves (BLBase.leaves_gh inv) _ h'
        cases hk
      · exact n (.inr h')
    exact ⟨noMark _ o.1, noMark _ o.2⟩
  · have hL' : w₁.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hw₁)
    rw [pullList_map_of_surv _ (dat.surv_face inv hW hK hL' hne), inv.bl_reading_other hW hL' hne]
    exact inv.inner_marks _ hw₁

end Inner

end SymPlGH.Decision.Even.Open
