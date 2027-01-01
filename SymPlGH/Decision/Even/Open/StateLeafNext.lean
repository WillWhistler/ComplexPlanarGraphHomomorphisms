module

public import SymPlGH.Decision.Even.Open.StateLeafOuter

/-!
# The invariant after the move of a folded white petal

Lemma 14.5, Theorem 42.1 and Lemma 14.11 (the unshaded leaf with repeated host): the state after the move
(`OState.lpNext`) keeps the invariant of the open state (`StateInv.lpNext`,
`OpenInv.lpNext`), when the emitted state of the term is plane (`LeafPlan.EmitMem`). When the face beyond the stem of
`P_i` is outer, the outer reading replaces the second sides of the stack by the renamed interval and the legs of the
decoder, away from the marks (`LeafData.outer_replace`), and the outer region stays plane (`LeafData.lp_outer_ok`):
with two pieces the outer map is the composite of the old one with the emitted state; with one piece the replaced
block lies in one of the two intervals between the marks, whose map becomes the composite, the other map kept
(`OState.lpCompose_mul`, `OState.lpCompose_mul'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The map reading the term on a product -/

/-- The map reading the term is the kernel composite of `c · L` at the second sides of the stack. -/
theorem OState.lpCompose_eq (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (old new : List ℕ)
    (R : List ℕ → ℂ) (l : List ℕ) :
    st.lpCompose pl Kt old new R l = kernelCompose (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁)) old new R l :=
  rfl

omit [Fintype D] [DecidableEq D] in
/-- The term `c · L` reads the second sides of the stack, the renamed interval and the legs of the decoder. -/
theorem LeafPlan.cL_reads (pl : LeafPlan D) (ℓ₁ ℓ₂ : ℕ → ℕ)
    (h : ∀ n, n ∈ stackSecond pl.ps ∨ n ∈ pl.y' ++ pl.n → ℓ₁ n = ℓ₂ n) :
    pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) =
      pl.c * pl.L (((stackSecond pl.ps).map ℓ₂).reverse ++ pl.y'.map ℓ₂) (pl.n.map ℓ₂) := by
  rw [List.map_congr_left fun n hn => h n (.inl hn),
    List.map_congr_left fun n hn => h n (.inr (List.mem_append_left _ hn)),
    List.map_congr_left fun n hn => h n (.inr (List.mem_append_right _ hn))]

/-- **The composite of a product whose first factor reads no second side of the stack** is the first factor, on lists
of its length, beside the composite of the second. -/
theorem OState.lpCompose_mul (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (old₁ old₂ new₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (old₁ ++ new₂).Nodup)
    (h₁ : ∀ m ∈ old₁, m ∉ stackSecond pl.ps) (hold : ∀ m ∈ old₂, m ∈ stackSecond pl.ps ∨ m ∈ new₂)
    (hyn : ∀ m ∈ pl.y' ++ pl.n, m ∈ new₂) :
    st.lpCompose pl Kt (old₁ ++ old₂) (old₁ ++ new₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      (if (l.take old₁.length).length = old₁.length then g₁ (l.take old₁.length) else 0) *
        st.lpCompose pl Kt old₂ new₂ g₂ (l.drop old₁.length) := by
  simp only [OState.lpCompose_eq]
  exact kernelCompose_mul _ _ _ _ pl.cL_reads old₁ old₂ new₂ g₁ g₂ l hnd h₁ hold hyn

/-- **The composite of a product whose second factor reads no second side of the stack** is the composite of the
first beside the second, on lists of its length. -/
theorem OState.lpCompose_mul' (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (old₁ new₁ old₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (new₁ ++ old₂).Nodup)
    (h₂ : ∀ m ∈ old₂, m ∉ stackSecond pl.ps) (hold : ∀ m ∈ old₁, m ∈ stackSecond pl.ps ∨ m ∈ new₁)
    (hyn : ∀ m ∈ pl.y' ++ pl.n, m ∈ new₁) :
    st.lpCompose pl Kt (old₁ ++ old₂) (new₁ ++ old₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      st.lpCompose pl Kt old₁ new₁ g₁ (l.take new₁.length) *
        (if (l.drop new₁.length).length = old₂.length then g₂ (l.drop new₁.length) else 0) := by
  simp only [OState.lpCompose_eq]
  exact kernelCompose_mul' _ _ _ _ pl.cL_reads old₁ new₁ old₂ g₁ g₂ l hnd h₂ hold hyn

/-! ### The outer map after the move -/

section OuterOk

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat in
/-- **The outer reading when the face beyond the stem of `P_i` is outer**: it replaces the second sides of the stack by
the renamed interval and the legs of the decoder, away from the marks. -/
theorem LeafData.outer_replace (hk : st.lpKi pl ∈ (facePieces st.pieces).flatten) :
    ∃ X Y, st.frame.outerReading = X ++ (stackSecond pl.ps).map Sum.inl ++ Y ∧
      st.lpOuterReading pl = X ++ (pl.y' ++ pl.n).map Sum.inl ++ Y := by
  obtain ⟨L, hLp, hkL⟩ := List.mem_flatten.mp hk
  have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
  obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hkL
  have hP : Piece.face L ∈ st.pieces := face_mem_of_mem_facePieces hLp
  have all : ∀ {M : List D}, M ∈ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => List.mem_append_right _ hM
  have same : ∀ P ∈ st.pieces, P ≠ Piece.face L → (st.lpDeco pl).pieceReading P = st.deco.pieceReading P := by
    intro P hP' hne
    cases P with
    | face L' =>
        have hL' : L' ∈ facePieces st.pieces := mem_facePieces hP'
        exact inv.lpReading_same (List.mem_append_right _ hL')
          fun h => hne (by rw [inv.face_eq (all hL') (all hLp) h hkL])
    | tree m t => rfl
  have markOff : ∀ m, Sum.inr m ∈ st.deco.pieceReading (Piece.face L) → Sum.inr m ∈ A ++ B := fun m hm => by
    change Sum.inr m ∈ st.deco.reading L at hm
    rw [h₁] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact absurd hm (inr_not_mem_map_inl _ _)
    · exact List.mem_append_right _ hm
  have rd₁ : st.deco.pieceReading (Piece.face L) = A ++ (stackSecond pl.ps).map Sum.inl ++ B := h₁
  have rd₂ : (st.lpDeco pl).pieceReading (Piece.face L) = A ++ (pl.y' ++ pl.n).map Sum.inl ++ B := h₂
  have nlFrame : ∀ {ps : List (Piece D)}, st.pieces = ps →
      (⟨st.lpDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩ : Frame D).pieces = ps := fun h => h
  rcases inv.pieces_shape with ⟨P, h, hm₁, -⟩ | ⟨P₁, P₂, h, hm₁, hm₂⟩
  · have eP : P = Piece.face L := by rw [h] at hP; exact (List.mem_singleton.mp hP).symm
    subst eP
    obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl)
      ((pl.y' ++ pl.n).map Sum.inl) markOne (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
    refine ⟨A', B', ?_, ?_⟩
    · rw [Frame.outerReading_one (fr := st.frame) h]
      show afterMark (st.deco.pieceReading (Piece.face L)) markOne = _
      rw [rd₁, e₁]
    · unfold OState.lpOuterReading
      rw [Frame.outerReading_one (nlFrame h)]
      show afterMark ((st.lpDeco pl).pieceReading (Piece.face L)) markOne = _
      rw [rd₂, e₂]
  · have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rcases List.mem_cons.mp (show Piece.face L ∈ [P₁, P₂] from h ▸ hP) with e | e
    · subst e
      have hne : P₂ ≠ Piece.face L := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl)
        ((pl.y' ++ pl.n).map Sum.inl) markOne (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
      have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨A', B' ++ afterMark (st.deco.pieceReading P₂) markTwo, ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading (Piece.face L)) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo = _
        rw [rd₁, e₁]
        simp only [List.append_assoc]
      · unfold OState.lpOuterReading
        rw [Frame.outerReading_two (nlFrame h)]
        show afterMark ((st.lpDeco pl).pieceReading (Piece.face L)) markOne ++
          afterMark ((st.lpDeco pl).pieceReading P₂) markTwo = _
        rw [rd₂, e₂, same P₂ hP₂ hne]
        simp only [List.append_assoc]
    · rw [List.mem_singleton] at e
      subst e
      have hne : P₁ ≠ Piece.face L := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl)
        ((pl.y' ++ pl.n).map Sum.inl) markTwo (markOff _ hm₂) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
      have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
      refine ⟨afterMark (st.deco.pieceReading P₁) markOne ++ A', B', ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading (Piece.face L)) markTwo = _
        rw [rd₁, e₁]
        simp only [List.append_assoc]
      · unfold OState.lpOuterReading
        rw [Frame.outerReading_two (nlFrame h)]
        show afterMark ((st.lpDeco pl).pieceReading P₁) markOne ++
          afterMark ((st.lpDeco pl).pieceReading (Piece.face L)) markTwo = _
        rw [rd₂, e₂, same P₁ hP₁ hne]
        simp only [List.append_assoc]

include inv dat in
/-- **The legs read by the outer region after the move are distinct and apart from the second sides of the
stack.** -/
theorem LeafData.outer_beyond_legs {X Y : List Item}
    (e₁ : st.frame.outerReading = X ++ (stackSecond pl.ps).map Sum.inl ++ Y) :
    (itemLegs X ++ (pl.y' ++ pl.n) ++ itemLegs Y).Nodup ∧ (stackSecond pl.ps).Nodup ∧
      ∀ m ∈ stackSecond pl.ps, m ∉ itemLegs X ++ (pl.y' ++ pl.n) ++ itemLegs Y := by
  have nd := inv.outer_legs_nodup
  rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at nd
  have legsO := inv.outer_legs
  rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at legsO
  have ndb : (stackSecond pl.ps).Nodup := (List.nodup_append.mp (dat.del_nodup inv)).1
  have ndAB := List.nodup_append.mp nd
  have ndA := List.nodup_append.mp ndAB.1
  have offN : ∀ m ∈ itemLegs X ++ itemLegs Y, m ∉ pl.y' ++ pl.n := fun m hm h => by
    refine dat.fresh m h (legsO m ?_)
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact List.mem_append_right _ hm
  refine ⟨?_, ndb, fun m hm h => ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndA.1, dat.nodup, fun x hx y hy e =>
      offN x (List.mem_append_left _ hx) (by rw [e]; exact hy)⟩, ndAB.2.1, fun x hx y hy e => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ndAB.2.2 x (List.mem_append_left _ hx) y hy e
    · exact offN y (List.mem_append_right _ hy) (by rw [← e]; exact hx)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ndA.2.2 m h m hm rfl
      · exact dat.fresh m h (dat.del_legs inv m (List.mem_append_left _ hm))
    · exact ndAB.2.2 m (List.mem_append_right _ hm) m h rfl

include inv dat move in
/-- **The outer region after the move is plane**, when the emitted state is. -/
theorem LeafData.lp_outer_ok (hE : pl.EmitMem st Kt PM) : (st.lpNext Kt move).OuterPlane Kt PM := by
  have hor := dat.lp_outerReading inv move
  have hom : (st.lpNext Kt move).outerMap = st.lpOuterMap pl Kt := rfl
  have hlw : (st.lpNext Kt move).legWord = st.legWord := rfl
  have hp : (st.lpNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rw [hp]
  by_cases hk : st.lpKi pl ∈ (facePieces st.pieces).flatten
  · obtain ⟨X, Y, e₁, e₂⟩ := dat.outer_replace inv hk
    have hmap : st.lpOuterMap pl Kt = st.lpCompose pl Kt (itemLegs st.frame.outerReading)
        (itemLegs (st.lpOuterReading pl)) st.outerMap := by
      unfold OState.lpOuterMap
      rw [ite_eq_left hk]
    have OL : itemLegs st.frame.outerReading = itemLegs X ++ stackSecond pl.ps ++ itemLegs Y := by
      rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    have NL : itemLegs (st.lpOuterReading pl) = itemLegs X ++ (pl.y' ++ pl.n) ++ itemLegs Y := by
      rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    obtain ⟨hnd, hdd, hdisj⟩ := dat.outer_beyond_legs inv e₁
    have hread := (inv.stack_first dat.mem_h).2
    rcases inv.pieces_shape with ⟨P, h, -, hm₂⟩ | ⟨P₁, P₂, h, -, -⟩
    · rw [h] at old ⊢
      obtain ⟨k, g₁, g₂, hk', h₁, h₂, hR⟩ := old
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      have m₂ : Sum.inr markTwo ∈ X ∨ Sum.inr markTwo ∈ Y := by
        have hm : Sum.inr markTwo ∈ st.frame.outerReading := by
          rw [Frame.outerReading_one (fr := st.frame) h]
          exact List.mem_rotate.mpr hm₂
        rw [e₁] at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact .inl hm
          · exact absurd hm (inr_not_mem_map_inl _ _)
        · exact .inr hm
      have hR' : st.outerMap = fun l₀ => g₁ (l₀.take k) * g₂ (l₀.drop k) := funext hR
      have ndNL : (itemLegs (st.lpOuterReading pl)).Nodup := by rw [NL]; exact hnd
      have offNL : ∀ m ∈ itemLegs (st.lpOuterReading pl), m ∉ stackSecond pl.ps := fun m hm hd' => by
        rw [NL] at hm
        exact hdisj m hd' hm
      by_cases hX2 : Sum.inr markTwo ∈ X
      · -- the second mark lies before the block: the second interval holds it
        have pm : (fun x : Item => decide (x ≠ Sum.inr markTwo)) (Sum.inr markTwo) = false := by simp
        have tw : ∀ Z : List Item, (X ++ Z ++ Y).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
            X.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun Z => by
          rw [List.append_assoc]
          exact takeWhile_append_of_not (p := fun x : Item => decide (x ≠ Sum.inr markTwo)) (a := Sum.inr markTwo)
            pm _ hX2
        rw [e₁, tw] at hk'
        have hkle : k ≤ (itemLegs X).length := by
          rw [hk']
          conv_rhs => rw [← List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ Sum.inr markTwo)) (l := X)]
          rw [itemLegs_append, List.length_append]
          omega
        set O₁ := (itemLegs X).take k with hO₁def
        set A₂ := (itemLegs X).drop k with hA₂def
        have hO₁ : O₁.length = k := by simp only [hO₁def, List.length_take]; omega
        have OL' : itemLegs st.frame.outerReading = O₁ ++ (A₂ ++ stackSecond pl.ps ++ itemLegs Y) := by
          rw [OL, hO₁def, hA₂def]
          conv_lhs => rw [← List.take_append_drop k (itemLegs X)]
          simp only [List.append_assoc]
        have NL' : itemLegs (st.lpOuterReading pl) = O₁ ++ (A₂ ++ (pl.y' ++ pl.n) ++ itemLegs Y) := by
          rw [NL, hO₁def, hA₂def]
          conv_lhs => rw [← List.take_append_drop k (itemLegs X)]
          simp only [List.append_assoc]
        refine ⟨k, fun l₁ => if l₁.length = O₁.length then g₁ l₁ else 0,
          st.lpCompose pl Kt (A₂ ++ stackSecond pl.ps ++ itemLegs Y) (A₂ ++ (pl.y' ++ pl.n) ++ itemLegs Y) g₂,
          ?_, ?_, ?_, ?_⟩
        · rw [e₂, tw, hk']
        · rw [NL', List.take_left' hO₁]
          rw [OL', List.take_left' hO₁] at h₁
          exact PM.ext h₁ fun l₁ hl₁ => by
            rw [ite_eq_left (by rw [← hl₁.length_eq]; simp [OState.legWord])]
        · rw [NL', List.drop_left' hO₁]
          rw [OL', List.drop_left' hO₁] at h₂
          rw [NL'] at ndNL offNL
          exact st.lpCompose_mem pl Kt PM h₂ hE hread (List.nodup_append.mp ndNL).2.1 hdd
            fun m hm h' => offNL m (List.mem_append_right _ h') hm
        · intro l
          rw [hR', NL', OL', ← hO₁]
          rw [NL'] at ndNL offNL
          refine st.lpCompose_mul pl Kt O₁ _ _ g₁ g₂ l ndNL (fun m hm => offNL m (List.mem_append_left _ hm))
            (fun m hm => ?_) (fun m hm => List.mem_append_left _ (List.mem_append_right _ hm))
          rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact .inr (List.mem_append_left _ (List.mem_append_left _ hm))
            · exact .inl hm
          · exact .inr (List.mem_append_right _ hm)
      · -- the second mark lies after the block: the first interval holds it
        have hY2 : Sum.inr markTwo ∈ Y := m₂.resolve_left hX2
        have allX : ∀ x ∈ X, (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun x hx => by
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          exact hX2 hx
        have allZ : ∀ (l : List ℕ), ∀ x ∈ l.map (Sum.inl : ℕ → Item),
            (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun l x hx => by
          obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
          simp
        have tw : ∀ l : List ℕ, (X ++ l.map Sum.inl ++ Y).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
            X ++ l.map Sum.inl ++ Y.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun l => by
          rw [List.append_assoc, List.takeWhile_append_of_pos allX, List.takeWhile_append_of_pos (allZ l),
            List.append_assoc]
        rw [e₁, tw] at hk'
        set tY := Y.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) with htY
        set dY := Y.dropWhile (fun x => decide (x ≠ Sum.inr markTwo)) with hdY
        have hY : itemLegs Y = itemLegs tY ++ itemLegs dY := by
          rw [← itemLegs_append, htY, hdY, List.takeWhile_append_dropWhile]
        set O₁ := itemLegs X ++ stackSecond pl.ps ++ itemLegs tY with hO₁def
        set N₁ := itemLegs X ++ (pl.y' ++ pl.n) ++ itemLegs tY with hN₁def
        have hO₁ : O₁.length = k := by
          rw [hk', hO₁def, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        have OL' : itemLegs st.frame.outerReading = O₁ ++ itemLegs dY := by
          rw [OL, hY, hO₁def]
          simp only [List.append_assoc]
        have NL' : itemLegs (st.lpOuterReading pl) = N₁ ++ itemLegs dY := by
          rw [NL, hY, hN₁def]
          simp only [List.append_assoc]
        refine ⟨N₁.length, st.lpCompose pl Kt O₁ N₁ g₁,
          fun l₂ => if l₂.length = (itemLegs dY).length then g₂ l₂ else 0, ?_, ?_, ?_, ?_⟩
        · rw [e₂, tw, hN₁def, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        · rw [NL', List.take_left' rfl]
          rw [OL', List.take_left' hO₁] at h₁
          rw [NL', hN₁def] at ndNL offNL
          rw [hO₁def] at h₁
          rw [hO₁def, hN₁def]
          exact st.lpCompose_mem pl Kt PM h₁ hE hread (List.nodup_append.mp ndNL).1 hdd
            fun m hm h' => offNL m (List.mem_append_left _ h') hm
        · rw [NL', List.drop_left' rfl]
          rw [OL', List.drop_left' hO₁] at h₂
          exact PM.ext h₂ fun l₂ hl₂ => by
            rw [ite_eq_left (by rw [← hl₂.length_eq]; simp [OState.legWord])]
        · intro l
          rw [hR', NL', OL', ← hO₁]
          rw [NL'] at ndNL offNL
          refine st.lpCompose_mul' pl Kt O₁ N₁ (itemLegs dY) g₁ g₂ l ndNL
            (fun m hm => offNL m (List.mem_append_right _ hm)) (fun m hm => ?_) (fun m hm => ?_)
          · rw [hO₁def] at hm
            rw [hN₁def]
            rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · exact .inr (List.mem_append_left _ (List.mem_append_left _ hm))
              · exact .inl hm
            · exact .inr (List.mem_append_right _ hm)
          · rw [hN₁def]
            exact List.mem_append_left _ (List.mem_append_right _ hm)
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap, NL, OL]
      change PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap at old
      rw [OL] at old
      exact st.lpCompose_mem pl Kt PM old hE hread hnd hdd hdisj
  · have hmap : st.lpOuterMap pl Kt = st.outerMap := by
      unfold OState.lpOuterMap
      rw [ite_eq_right hk]
    rw [inv.lpOuterReading_same hk] at hor
    rcases inv.pieces_one_two with ⟨P, h⟩ | ⟨P₁, P₂, h⟩
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      exact old
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      exact old

/-! ### The invariant after the move -/

include inv dat move in
/-- **The invariant after the move of a folded white petal** (Lemma 14.11, the unshaded leaf with repeated
host): the state after the move keeps the invariant of the open state, when the emitted state is plane. -/
theorem StateInv.lpNext (hE : pl.EmitMem st Kt PM) : StateInv Kt letters decs PM (st.lpNext Kt move) where
  records := dat.lp_records inv move
  cname_inj := dat.lp_cname_inj inv move
  cname_mark := dat.lp_cname_mark inv move
  corners := dat.lp_corners inv move
  items := dat.lp_items inv move
  seg_items := dat.lp_seg_items inv move
  tree_ok := dat.lp_tree_ok inv move
  leaves_nodup := dat.lp_leaves_nodup inv move
  marks_left := dat.lp_marks_left inv move
  fringe_ok := dat.lp_fringe_ok inv move
  piece_ok := inv.lpNext_piece_ok move
  legs_nodup := dat.legs'_nodup inv
  legs_obj := dat.lp_legs_obj inv move
  region_mem := dat.lp_region_mem inv move hE
  inner_marks := dat.lp_inner_marks inv move
  pieces_shape := dat.lp_pieces_shape inv move
  outer_ok := dat.lp_outer_ok inv move hE
  sel := dat.lp_sel inv move

include inv dat move in
/-- **The move keeps each mark read once by the outer region**: the outer reading only trades legs. -/
theorem OState.MarksOnce.lpNext (h : st.MarksOnce) : (st.lpNext Kt move).MarksOnce := by
  by_cases hk : st.lpKi pl ∈ (facePieces st.pieces).flatten
  · obtain ⟨X, Y, e₁, e₂⟩ := dat.outer_replace inv hk
    exact h.of_legs e₁ (by rw [dat.lp_outerReading inv move, e₂])
  · exact h.of_eq (by rw [dat.lp_outerReading inv move, inv.lpOuterReading_same hk])

include move in
/-- The move keeps the tree pieces. -/
theorem OState.RootsFirst.lpNext (h : st.RootsFirst) : (st.lpNext Kt move).RootsFirst :=
  h.of_subset fun _ ht => mem_pullTo_tree (move.cut st.C).flag ht

end OuterOk

/-- **The invariant of the open induction after the move of a folded white petal**, when the emitted state is plane. -/
theorem OpenInv.lpNext {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {st : OState D} (hst : OpenInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
    (move : LeafAt st.S st.OuterP st.markedP pl.d) (hE : pl.EmitMem st Kt PM) :
    OpenInv Kt letters decs PM (st.lpNext Kt move) :=
  ⟨StateInv.lpNext hst.inv dat move hE, OState.MarksOnce.lpNext hst.inv dat move hst.marks,
    OState.RootsFirst.lpNext move hst.roots, hst.supply⟩

end SymPlGH.Decision.Even.Open
