module

public import SymPlGH.Decision.Even.Open.StateLYDStep

/-!
# The invariant after a black leaf petal whose two ends have degree two

Theorem 42.1 (a detached marked tree is retained) and Lemma 14.9, with the data `LYDCore`: the state after the move
(`OState.lydNext`) keeps the invariant of the open state
(`StateInv.lydNext`). The inner white faces are kept (`LYDCore.lyd_whites`, `LYDCore.lyd_region_mem`,
`LYDCore.lyd_inner_marks`), the outer faces are those of the cut, `W` gone with its component
(`LYDCore.lyd_outers`); the detached tree of `x` is a tree piece of the shore `L` rooted at its mark, whose leaves are
marks (`LYDCore.lyd_piece_ok`); the legs of the trees are the old and the new legs without the summed legs of the
closed tree of `y` (`LYDCore.lyd_legs_obj`); the pieces read the two marks as before (`LYDCore.lyd_pieces_shape`), each
once (`OState.MarksOnce.lydNext`), and a detached tree at `markTwo` has no leaves (`OState.RootsFirst.lydNext`). The
outer region stays plane (`LYDCore.lyd_outer_ok`, from `BLBase.outerPlane_of_replace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Replace

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The outer region after a retirement into the outer face is plane**, for any state with as many outer pieces
whose outer reading is the outer reading of the state with the block of the closed tree replaced by the new legs of the
graft at the hub, read with the letters of the state, and whose outer map retires the closed tree: with one piece its
map splits at the second mark into two plane maps, the block lying in one of them; with two pieces its map is the
retirement of a plane map. -/
theorem BLBase.outerPlane_of_replace (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl s)) {E : Type} [Fintype E] [DecidableEq E]
    {ns : OState E} {A B : List Item} (e₁ : st.frame.outerReading = A ++ (st.blK pl s).map Sum.inl ++ B)
    (e₂ : ns.frame.outerReading = A ++ (pl.blC₁ s ++ (pl.blC₂ s).reverse).map Sum.inl ++ B)
    (hlw : ns.legWord = st.legWord)
    (hom : ns.outerMap = st.blOuterMap pl Kt s (itemLegs A ++ st.blK pl s ++ itemLegs B)
      (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B) st.outerMap)
    (hlen : ns.pieces.length = st.pieces.length) :
    ns.OuterPlane Kt PM := by
  obtain ⟨hnd, hout⟩ := dat.outer_legs_around inv fresh e₁
  have hO : itemLegs st.frame.outerReading = itemLegs A ++ st.blK pl s ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs ns.frame.outerReading = itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    simp only [List.append_assoc]
  have hsplit : ∀ l : List ℕ, l.length = (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length →
      ns.outerMap l = st.blMap pl Kt s st.outerMap (itemLegs A).length l := fun l hl => by
    rw [hom]
    exact dat.blOuterMap_split inv fresh st.outerMap hnd hout hl
  have hzero : ∀ l : List ℕ, l.length ≠ (itemLegs A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs B).length →
      ns.outerMap l = 0 := fun l hl => by
    rw [hom]
    unfold OState.blOuterMap
    rw [ite_eq_right hl]
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rcases inv.pieces_shape with ⟨P₀, h, -, hm₂⟩ | ⟨P₁, P₂, h, -, -⟩
  · obtain ⟨Q, hQ⟩ := List.length_eq_one_iff.mp (show ns.pieces.length = 1 by rw [hlen, h]; rfl)
    rw [h] at old
    rw [hQ]
    dsimp only
    obtain ⟨k, g₁, g₂, hk', h₁, h₂, hR⟩ := old
    rw [e₂, hlw]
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
  · obtain ⟨Q₁, Q₂, hQ⟩ := List.length_eq_two.mp (show ns.pieces.length = 2 by rw [hlen, h]; rfl)
    rw [h] at old
    rw [hQ]
    dsimp only
    rw [hlw, hN]
    change PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap at old
    rw [hO] at old
    exact PM.ext (dat.blMap_mem inv laws hcl fresh hm old) fun l hl => (hsplit l (by
      rw [← hl.length_eq]; simp [OState.legWord])).symm

end Replace

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include inv dat move in
/-- The inner white faces after the move are those of the cut. -/
theorem LYDCore.lyd_whites : (st.lydNext Kt move).whites.map (·.ds) =
    restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) :=
  bl_whites_eq rfl fun L' hL' => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (inv.white_face (List.mem_append_left _ hL')).1.ne_nil
    exact ⟨x, hx, dat.surv_face inv (dat.toBL.leafCut inv move) (List.mem_append_left _ hL')
      (dat.white_ne_W inv hL') x hx⟩

include inv dat move in
/-- **The outer faces after the move are those of the cut**: `W` loses all its darts, the others keep theirs. -/
theorem LYDCore.lyd_outers : facePieces (st.lydNext Kt move).pieces =
    restrictLists (move.cut st.C).flag (facePieces st.pieces) := by
  show facePieces ((st.lydPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_map_pullTo, OState.lydPieces, facePieces_flatMap_splitFace, restrictLists, List.map_flatMap]
  refine List.flatMap_congr fun L hL => ?_
  by_cases e : L = [st.bbRe₂ pl, st.bbRe₁ pl]
  · rw [ite_eq_left e, e]
    have hK := dat.toBL.leafCut inv move
    have out₁ : ∀ x, (move.cut st.C).flag x ≠ st.bbRe₂ pl := fun x h => ((hK _).mp ⟨x, h⟩).2.2.2 rfl
    have out₂ : ∀ x, (move.cut st.C).flag x ≠ st.bbRe₁ pl := fun x h => ((hK _).mp ⟨x, h⟩).2.2.1 rfl
    have hnil : pullList (move.cut st.C).flag [st.bbRe₂ pl, st.bbRe₁ pl] = [] := by
      rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂]
      rfl
    unfold nonemptyPull
    rw [ite_eq_left hnil]
    rfl
  · rw [ite_eq_right e]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.outerCycle L hL).1.ne_nil fun x hx =>
      dat.surv_face inv (dat.toBL.leafCut inv move) (List.mem_append_right _ hL) e x hx)]
    rfl

include inv dat move in
/-- The vertex records after the move are the records of the cut. -/
theorem LYDCore.lyd_verts : (st.lydNext Kt move).verts.map (fun v => (v.root, v.ds)) =
    (move.cut st.C).rootVerts (restrictLists (move.cut st.C).flag (vertLists (st.verts.map fun v => (v.root, v.ds)))) :=
  dat.lyd_verts_eq inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))

include inv dat move in
/-- A record after the move carries a mark exactly when one of its darts is an old marked dart. -/
theorem LYDCore.lyd_rec : ∀ v ∈ (st.lydNext Kt move).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP ((move.cut st.C).flag f) :=
  fun _ hv => dat.lyd_marked_rec inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C)) hv

include inv dat move in
/-- **The region maps after the move are plane**: the inner faces are kept. -/
theorem LYDCore.lyd_region_mem : ∀ w' ∈ (st.lydNext Kt move).whites,
    PM.mem ((st.lydNext Kt move).legWord (itemLegs ((st.lydNext Kt move).deco.reading w'.ds))) w'.R := by
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map
    (move.cut st.C).flag)))) w₀.R
  have hL' : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw₀
  rw [pullList_map_of_surv _ (dat.surv_face inv (dat.toBL.leafCut inv move) (List.mem_append_left _ hL')
    (dat.white_ne_W inv hL')), dat.reading_other inv (List.mem_append_left _ hL') (dat.white_ne_W inv hL')]
  exact inv.region_mem _ hw₀

include inv dat move in
/-- **The inner white faces after the move read no mark**: they are kept. -/
theorem LYDCore.lyd_inner_marks : ∀ w' ∈ (st.lydNext Kt move).whites,
    Sum.inr markOne ∉ (st.lydNext Kt move).deco.reading w'.ds ∧
      Sum.inr markTwo ∉ (st.lydNext Kt move).deco.reading w'.ds := by
  intro w' hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
  rw [OState.blNext_reading]
  change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map
      (move.cut st.C).flag) ∧
    Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)
  have hL' : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map_of_mem hw₀
  rw [pullList_map_of_surv _ (dat.surv_face inv (dat.toBL.leafCut inv move) (List.mem_append_left _ hL')
    (dat.white_ne_W inv hL')), dat.reading_other inv (List.mem_append_left _ hL') (dat.white_ne_W inv hL')]
  exact inv.inner_marks _ hw₀

end Faces

/-! ### The detached tree as a piece -/

section Piece

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)

include inv dat in
/-- **The leaves of the detached tree** are the marks of the white corner of `x` other than its own. -/
theorem LYDCore.bdTree_leaves (hm : ¬ st.markedP (st.blU pl true)) {P Q : List Item}
    (hPQ : st.seg pl.e₁ = P ++ Sum.inr (st.bdMark pl) :: Q) :
    (st.bdTree pl Kt).leaves = itemRights Q ++ itemRights P := by
  obtain ⟨-, hnd, hnx, -⟩ := dat.leaves_x inv hm
  rw [OState.bdTree, CTree.leaves_detach (by rw [dat.itemsX inv, hPQ]) hnd hnx,
    (inv.bb_graft_leaves (pl := pl) (Kt := Kt)).1, List.append_nil]

include inv dat in
/-- The leaves of the detached tree are marks. -/
theorem LYDCore.bdTree_leaves_marks (hm : ¬ st.markedP (st.blU pl true)) :
    ∀ k ∈ (st.bdTree pl Kt).leaves, k = markOne ∨ k = markTwo := by
  intro k hk
  obtain ⟨P, Q, hPQ, -, -⟩ := dat.seg_x_split inv hm
  rw [dat.bdTree_leaves inv hm hPQ] at hk
  refine dat.rights_x_marks inv (mem_itemRights.mp ?_)
  rw [hPQ, itemRights_append]
  rcases List.mem_append.mp hk with h | h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_left _ h

include inv dat in
/-- **The detached tree rooted at `markTwo` has no leaves**: then the white corner of `x` reads `markTwo` only. -/
theorem LYDCore.bdTree_leaves_two (hm : ¬ st.markedP (st.blU pl true)) (h₂ : st.bdMark pl = markTwo) :
    (st.bdTree pl Kt).leaves = [] := by
  obtain ⟨P, Q, hPQ, nP, nQ⟩ := dat.seg_x_split inv hm
  have notOne : Sum.inr markOne ∉ st.seg pl.e₁ := fun h => by
    have := OState.bdMark_of_one h
    rw [h₂] at this
    exact absurd this (by decide)
  have onlyTwo : ∀ k, Sum.inr k ∈ P ++ Q → False := fun k hk => by
    have hk' : Sum.inr k ∈ st.seg pl.e₁ := by
      rw [hPQ]
      rcases List.mem_append.mp hk with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rcases dat.rights_x_marks inv hk' with rfl | rfl
    · exact notOne hk'
    · rcases List.mem_append.mp hk with h | h
      · exact nP (h₂ ▸ h)
      · exact nQ (h₂ ▸ h)
  rw [dat.bdTree_leaves inv hm hPQ]
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  rcases List.mem_append.mp hk with h | h
  · exact onlyTwo k (List.mem_append_right _ (mem_itemRights.mp h))
  · exact onlyTwo k (List.mem_append_left _ (mem_itemRights.mp h))

include inv dat in
/-- **The detached tree is a piece of the outer region**: rooted at a mark, its leaves marks, well formed on the shore
`L`, reading the letters of its legs, with listed decoders. -/
theorem LYDCore.bdTree_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) :
    (∀ k ∈ (st.bdTree pl Kt).leaves, k = markOne ∨ k = markTwo) ∧ (st.bdTree pl Kt).WF (Kt.strand false) letters ∧
      (st.bdTree pl Kt).word (Kt.strand false) = st.legWord (st.bdTree pl Kt).legs ∧
      (st.bdTree pl Kt).DecsIn (decs false) := by
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memX
  change pl.Tx.WF (Kt.strand (st.C.shore (st.bbRe₂ pl))) letters at hwf
  change pl.Tx.word (Kt.strand (st.C.shore (st.bbRe₂ pl))) = st.legWord pl.Tx.legs at hword
  change pl.Tx.DecsIn (decs (st.C.shore (st.bbRe₂ pl))) at hdec
  rw [dat.shore_re₂ inv] at hwf hword hdec
  obtain ⟨xw, xd, xr⟩ := fresh.xg_ok inv laws
  obtain ⟨hmx, -, -, -⟩ := dat.leaves_x inv hm
  obtain ⟨dw, dword, ddec⟩ := CTree.detach_ok st.ltr (decs false) hwf hword hdec hmx xw xr xd
  exact ⟨dat.bdTree_leaves_marks inv hm, dw, dword, ddec⟩

end Piece

/-! ### The outer pieces after the move -/

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
  (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true))

include inv dat move in
/-- **The detached trees after the move** are those of the state and the detached tree of `x`. -/
theorem LYDCore.lyd_piece_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) :
    ∀ m t, Piece.tree m t ∈ (st.lydNext Kt move).pieces → (m = markOne ∨ m = markTwo) ∧
      (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
      t.word (Kt.strand false) = (st.lydNext Kt move).legWord t.legs ∧ t.DecsIn (decs false) := by
  intro m t ht
  have h : Piece.tree m t ∈ st.lydPieces pl Kt := mem_pullTo_tree (move.cut st.C).flag ht
  obtain ⟨P₀, hP₀, hPP⟩ := List.mem_flatMap.mp h
  by_cases e : P₀ = Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]
  · rw [e, Piece.splitFace_self, List.mem_singleton] at hPP
    cases hPP
    exact ⟨st.bdMark_is pl, dat.bdTree_ok inv laws fresh hm⟩
  · rw [Piece.splitFace_ne e, List.mem_singleton] at hPP
    rw [← hPP] at hP₀
    exact inv.piece_ok m t hP₀

include inv dat in
/-- **The detached trees after the move**: the detached tree of `x` and those of the state. -/
theorem LYDCore.lyd_treePieces :
    (treePieces (st.lydPieces pl Kt)).Perm (st.bdTree pl Kt :: treePieces st.pieces) := by
  unfold OState.lydPieces
  rcases dat.pieces_cases inv with ⟨h, -, -⟩ | ⟨P₂, h, hne, -, -⟩ | ⟨P₁, h, hne, -, -⟩
  · rw [h, List.flatMap_cons, Piece.splitFace_self, List.flatMap_nil, List.append_nil]
    exact List.Perm.refl _
  · rw [h, List.flatMap_cons, Piece.splitFace_self, List.flatMap_cons, Piece.splitFace_ne hne, List.flatMap_nil,
      List.append_nil]
    exact List.Perm.refl _
  · rw [h, List.flatMap_cons, Piece.splitFace_ne hne, List.flatMap_cons, Piece.splitFace_self, List.flatMap_nil,
      List.append_nil]
    cases P₁ with
    | face L => exact List.Perm.refl _
    | tree m t => exact List.Perm.swap _ _ _

include inv dat move in
/-- **The legs of the trees after the move are the summed legs**: the old legs and the new legs, without the summed
legs of the closed tree of `y`. -/
theorem LYDCore.lyd_legs_obj (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) :
    (st.lydNext Kt move).objLegs.Perm (st.lydNext Kt move).legs := by
  have hK := dat.toBL.leafCut inv move
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, (move.cut st.C).flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv hK hL hxL
  have hnew : (st.lydNext Kt move).objLegs = (pl.restV.flatMap fun v => v.tree.legs) ++
      pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) ++
        (treePieces (st.lydPieces pl Kt)).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [show (st.lydNext Kt move).verts.flatMap (fun v => v.tree.legs) =
      (st.bbNextG pl Kt (move.cut st.C) st.whites (st.lydPieces pl Kt) (st.lydOM pl Kt (move.cut st.C))).verts.flatMap
        (fun v => v.tree.legs) from rfl, dat.lyd_trees inv hK CTree.legs]
    have hf : (st.lydNext Kt move).blacks.flatten.flatMap (fun e => (st.lydNext Kt move).deco.fringeLegs e) =
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) := by
      change ((pl.restB.map (pullList (move.cut st.C).flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs ((move.cut st.C).flag e))) = _
      rw [flatten_map_pullList]
      conv_rhs => rw [← pullList_map_of_surv (move.cut st.C).flag survB]
      rw [List.flatMap_map]
    have hp : (treePieces (st.lydNext Kt move).pieces).flatMap CTree.legs =
        (treePieces (st.lydPieces pl Kt)).flatMap CTree.legs := by
      change (treePieces ((st.lydPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag))).flatMap CTree.legs = _
      rw [treePieces_map_pullTo]
    rw [hf, hp]
  have hold : st.objLegs = (pl.Tx.legs ++ (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs)) ++
      (intervalLegs (st.bbI pl) ++ (intervalLegs (st.bbJ pl) ++
        pl.restB.flatten.flatMap fun e => st.deco.fringeLegs e)) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [dat.verts, dat.blacks]
    simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rfl
  obtain ⟨P, Q, hPQ, -, -⟩ := dat.seg_x_split inv hm
  have il : ∀ t : CTree, t.legs = itemLegs t.items := CTree.legs_eq_items
  have tx : pl.Tx.legs = itemLegs P ++ itemLegs Q := by
    rw [il, dat.itemsX inv, hPQ, itemLegs_append]
    rfl
  have tD : (st.bdTree pl Kt).legs = itemLegs Q ++ (st.bbXg pl Kt).legs ++ itemLegs P := by
    rw [il, dat.bdTree_items inv hm hPQ, itemLegs_append, itemLegs_append, ← il]
  have ty : pl.Ty.legs = itemLegs (st.seg (st.bbE₂ pl)) := by
    rw [il, dat.itemsY inv]
  have hKc : st.blKc pl true = itemLegs (st.seg (st.bbE₂ pl)) ++ intervalLegs (st.bbJ pl) ++ pl.zLy ++ pl.zpy := rfl
  have tp : ((treePieces (st.lydPieces pl Kt)).flatMap CTree.legs).Perm
      ((st.bdTree pl Kt).legs ++ (treePieces st.pieces).flatMap CTree.legs) := by
    have h := (dat.lyd_treePieces inv (Kt := Kt)).flatMap_right CTree.legs
    rwa [List.flatMap_cons] at h
  have hperm : ((st.lydNext Kt move).objLegs ++ st.blKc pl true).Perm (st.objLegs ++ pl.fresh) := by
    rw [hnew, hold, tx, ty, hKc]
    refine List.perm_iff_count.mpr fun n => ?_
    have c := tp.count_eq n
    rw [tD, fresh.xg_legs] at c
    simp only [List.count_append, List.count_reverse, BBPlan.fresh] at c ⊢
    omega
  have h₂ := (hperm.trans (inv.legs_obj.append_right _)).trans (dat.toBL.bl_legs inv fresh)
  exact List.perm_append_right_iff _ |>.mp h₂

include inv dat move in
/-- **The outer pieces after the move read the two marks**: the detached tree of `x` reads the marks of `W`, the other
piece its mark as before. -/
theorem LYDCore.lyd_pieces_shape (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce) :
    (∃ P, (st.lydNext Kt move).pieces = [P] ∧
      Sum.inr markOne ∈ (st.lydNext Kt move).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.lydNext Kt move).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.lydNext Kt move).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.lydNext Kt move).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.lydNext Kt move).deco.pieceReading P₂ := by
  have hK := dat.toBL.leafCut inv move
  have hp : (st.lydNext Kt move).pieces = (st.lydPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag) := rfl
  have rdT : (st.lydNext Kt move).deco.pieceReading
      ((Piece.tree (st.bdMark pl) (st.bdTree pl Kt)).pullTo (move.cut st.C).flag) =
        (st.bdTree pl Kt).items ++ [Sum.inr (st.bdMark pl)] := rfl
  have own : Sum.inr (st.bdMark pl) ∈ (st.bdTree pl Kt).items ++ [Sum.inr (st.bdMark pl)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have other : ∀ k, Sum.inr k ∈ st.seg pl.e₁ → k ≠ st.bdMark pl → Sum.inr k ∈ (st.bdTree pl Kt).items := by
    intro k hk hne
    obtain ⟨P, Q, hPQ, -, -⟩ := dat.seg_x_split inv hm
    rw [dat.bdTree_items inv hm hPQ]
    rw [hPQ] at hk
    rcases List.mem_append.mp hk with h | h
    · exact List.mem_append_right _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (Sum.inr.inj h) hne
      · exact List.mem_append_left _ (List.mem_append_left _ h)
  have flatW : ∀ ps : List (Piece D), (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl] :: ps).flatMap
      (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl] [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) =
        Piece.tree (st.bdMark pl) (st.bdTree pl Kt) ::
          ps.flatMap (Piece.splitFace [st.bbRe₂ pl, st.bbRe₁ pl]
            [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)]) := fun ps => by
    rw [List.flatMap_cons, Piece.splitFace_self]
    rfl
  rcases dat.pieces_cases inv with ⟨h, hm₁, hm₂⟩ | ⟨P₂, h, hne, hm₁, hm₂⟩ | ⟨P₁, h, hne, hm₁, hm₂⟩
  · have e₁ := OState.bdMark_of_one (dat.marks_W inv hm hm₁)
    have hl : st.lydPieces pl Kt = [Piece.tree (st.bdMark pl) (st.bdTree pl Kt)] := by
      unfold OState.lydPieces
      rw [h, flatW]
      rfl
    refine .inl ⟨_, by rw [hp, hl, List.map_cons, List.map_nil], ?_, ?_⟩
    · rw [rdT, ← e₁]
      exact own
    · rw [rdT]
      exact List.mem_append_left _ (other _ (dat.marks_W inv hm hm₂) (by rw [e₁]; decide))
  · have e₁ := OState.bdMark_of_one (dat.marks_W inv hm hm₁)
    have hl : st.lydPieces pl Kt = [Piece.tree (st.bdMark pl) (st.bdTree pl Kt), P₂] := by
      unfold OState.lydPieces
      rw [h, flatW, List.flatMap_cons, Piece.splitFace_ne hne]
      rfl
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine .inr ⟨_, _, by rw [hp, hl, List.map_cons, List.map_cons, List.map_nil], ?_, ?_⟩
    · rw [rdT, ← e₁]
      exact own
    · rw [dat.pieceReading_other inv hK hP₂ hne]
      exact hm₂
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hl : st.lydPieces pl Kt = [P₁, Piece.tree (st.bdMark pl) (st.bdTree pl Kt)] := by
      unfold OState.lydPieces
      rw [h, List.flatMap_cons, Piece.splitFace_ne hne, flatW]
      rfl
    have e₂ : st.bdMark pl = markTwo := by
      have hmW := dat.marks_W inv hm hm₂
      rcases dat.rights_x_marks inv (dat.mark_mem inv hm) with e | e
      · exfalso
        have nd : (itemRights st.frame.outerReading).Nodup := hmo.nodup_iff.mpr (by decide)
        rw [Frame.outerReading_two (fr := st.frame) h, itemRights_append] at nd
        have a : markOne ∈ itemRights (afterMark (st.deco.pieceReading P₁) markOne) :=
          (itemRights_afterMark _ _).mem_iff.mpr (mem_itemRights.mpr hm₁)
        have b : markOne ∈ itemRights (afterMark (st.deco.pieceReading
            (Piece.face [st.bbRe₂ pl, st.bbRe₁ pl])) markTwo) := by
          refine (itemRights_afterMark _ _).mem_iff.mpr (mem_itemRights.mpr ?_)
          rw [dat.reading_W_block inv hm]
          exact List.mem_append_right _ (e ▸ dat.mark_mem inv hm)
        exact (List.nodup_append.mp nd).2.2 _ a _ b rfl
      · exact e
    refine .inr ⟨_, _, by rw [hp, hl, List.map_cons, List.map_cons, List.map_nil], ?_, ?_⟩
    · rw [dat.pieceReading_other inv hK hP₁ hne]
      exact hm₁
    · rw [rdT, ← e₂]
      exact own

include inv dat move in
/-- **The marks are read once after the move**: the block and the new legs read in its place are legs. -/
theorem OState.MarksOnce.lydNext (h : st.MarksOnce) (fresh : BBFresh Kt st pl)
    (hm : ¬ st.markedP (st.blU pl true)) : (st.lydNext Kt move).MarksOnce := by
  obtain ⟨A, B, e₁, e₂⟩ := dat.lyd_outer_replace inv (dat.toBL.leafCut inv move) fresh hm h
    (om := st.lydOM pl Kt (move.cut st.C))
  exact h.of_legs e₁ e₂

include inv dat move in
/-- **A detached tree at `markTwo` after the move has no leaves**: the detached tree of `x` at `markTwo` has none. -/
theorem OState.RootsFirst.lydNext (h : st.RootsFirst) (hm : ¬ st.markedP (st.blU pl true)) :
    (st.lydNext Kt move).RootsFirst := by
  intro t ht
  have h' : Piece.tree markTwo t ∈ st.lydPieces pl Kt := mem_pullTo_tree (move.cut st.C).flag ht
  obtain ⟨P₀, hP₀, hPP⟩ := List.mem_flatMap.mp h'
  by_cases e : P₀ = Piece.face [st.bbRe₂ pl, st.bbRe₁ pl]
  · rw [e, Piece.splitFace_self, List.mem_singleton] at hPP
    injection hPP with e₂ et
    rw [et]
    exact dat.bdTree_leaves_two inv hm e₂.symm
  · rw [Piece.splitFace_ne e, List.mem_singleton] at hPP
    rw [← hPP] at hP₀
    exact h t hP₀

include inv dat in
/-- The outer pieces after the move are as many as before. -/
theorem LYDCore.lydPieces_length : (st.lydPieces pl Kt).length = st.pieces.length := by
  unfold OState.lydPieces
  rcases dat.pieces_cases inv with ⟨h, -, -⟩ | ⟨P₂, h, hne, -, -⟩ | ⟨P₁, h, hne, -, -⟩
  · rw [h, List.flatMap_cons, Piece.splitFace_self, List.flatMap_nil]
    rfl
  · rw [h, List.flatMap_cons, Piece.splitFace_self, List.flatMap_cons, Piece.splitFace_ne hne, List.flatMap_nil]
    rfl
  · rw [h, List.flatMap_cons, Piece.splitFace_ne hne, List.flatMap_cons, Piece.splitFace_self, List.flatMap_nil]
    rfl

include inv dat move in
/-- **The outer region after the move is plane**: the outer reading replaces the block of the closed tree of `y` by
the new legs of the graft at `P_x`, the outer map retires the closed tree, and the outer pieces are as many. -/
theorem LYDCore.lyd_outer_ok (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce) :
    (st.lydNext Kt move).OuterPlane Kt PM := by
  obtain ⟨A, B, e₁, e₂⟩ := dat.lyd_outer_replace inv (dat.toBL.leafCut inv move) fresh hm hmo (om := st.outerMap)
  have hO : itemLegs st.frame.outerReading = itemLegs A ++ st.blK pl true ++ itemLegs B := by
    rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hN : itemLegs
      (st.blNext pl Kt true (move.cut st.C) st.whites (st.lydPieces pl Kt) st.outerMap).frame.outerReading =
      itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B := by
    rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    simp only [List.append_assoc]
  refine dat.toBL.outerPlane_of_replace inv laws hcl fresh hm e₁ e₂ rfl ?_ ?_
  · show st.lydOM pl Kt (move.cut st.C) = _
    unfold OState.lydOM
    rw [hO, hN]
  · show ((st.lydPieces pl Kt).map (Piece.pullTo (move.cut st.C).flag)).length = _
    rw [List.length_map, dat.lydPieces_length inv]

include inv dat move in
/-- **The invariant after a black leaf petal whose two ends have degree two** (Lemma 14.9 and
Theorem 42.1): the detached
tree of `x` in place of `W` and the closed tree of `y` retired into the outer map keep every region plane when closed
trees are. -/
theorem StateInv.lydNext (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (fresh : BBFresh Kt st pl) (hm : ¬ st.markedP (st.blU pl true)) (hmo : st.MarksOnce) :
    StateInv Kt letters decs PM (st.lydNext Kt move) where
  records := dat.toBL.bl_records inv move (dat.lyd_verts inv move) (dat.lyd_whites inv move) (dat.lyd_outers inv move)
  cname_inj := bl_cname_inj inv
  cname_mark := bl_cname_mark inv
  corners := dat.toBL.bl_corners inv (dat.toBL.leafCut inv move)
  items := dat.lyd_items inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  seg_items := dat.toBL.bl_seg_items inv
  tree_ok := dat.lyd_tree_ok inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  leaves_nodup := dat.lyd_leaves_nodup inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  marks_left := dat.lyd_marks_left inv (dat.toBL.leafCut inv move) (ws := st.whites) (ps := st.lydPieces pl Kt)
    (om := st.lydOM pl Kt (move.cut st.C))
  fringe_ok := bl_fringe_ok inv
  piece_ok := dat.lyd_piece_ok inv move laws fresh hm
  legs_nodup := BLBase.bl_legs_nodup inv fresh
  legs_obj := dat.lyd_legs_obj inv move fresh hm
  region_mem := dat.lyd_region_mem inv move
  inner_marks := dat.lyd_inner_marks inv move
  pieces_shape := dat.lyd_pieces_shape inv move hm hmo
  outer_ok := dat.lyd_outer_ok inv move laws hcl fresh hm hmo
  sel := bl_sel inv move (dat.lyd_verts inv move) (dat.lyd_rec inv move) (dat.lyd_outers inv move)

end Next

/-- **The invariant of the open induction after a black leaf petal whose two ends have degree two.** -/
theorem OpenInv.lydNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : BBPlan D} (dat : LYDCore st pl)
    (move : LeafAt st.S st.OuterP st.markedP (st.blU pl true)) (laws : KitLaws Kt letters decs)
    (hcl : ClosedPlane Kt letters decs PM) (fresh : BBFresh Kt st pl) :
    OpenInv Kt letters decs PM (st.lydNext Kt move) where
  inv := hst.inv.lydNext dat move laws hcl fresh move.2.1 hst.marks
  marks := hst.marks.lydNext hst.inv dat move fresh move.2.1
  roots := hst.roots.lydNext hst.inv dat move move.2.1
  supply := hst.supply

end SymPlGH.Decision.Even.Open
