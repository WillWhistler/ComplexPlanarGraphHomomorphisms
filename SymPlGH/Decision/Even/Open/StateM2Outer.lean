module

public import SymPlGH.Decision.Even.Open.StateM2Regions

/-!
# The outer region and the selector data after M2

Lemma 14.8 (the contraction), Lemma 14.5 and Theorem 42.1: after M2 (`OState.m2Next`) the outer pieces keep
their marks (`m2_pieces_shape`), the outer content with the cup inserted where `ra` is read stays plane, split at the
second mark when there is one piece (`m2_outer_ok`, by `split_insertCup`), and the selector data pass to the surviving
darts (`m2_sel`, by `M2At.cut_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- `takeWhile` stops in the first part of a list holding an entry it stops at. -/
theorem takeWhile_append_of_not {α : Type} {p : α → Bool} {a : α} (hpa : p a = false) :
    ∀ {l₁ : List α} (l₂ : List α), a ∈ l₁ → (l₁ ++ l₂).takeWhile p = l₁.takeWhile p
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, l₂, h => by
      simp only [List.cons_append, List.takeWhile_cons]
      split
      · rcases List.mem_cons.mp h with rfl | h
        · simp_all
        · rw [takeWhile_append_of_not hpa l₂ h]
      · rfl

/-- **An insertion into an outer content split at the second mark**: with the block of the new legs `yf` (the letters
`Y`) and `ys` reversed (the flipped letters) inserted after `A`, the content stays split at the second mark into two
plane maps; the block joins the first map when it lies before the mark, the second otherwise. -/
theorem split_insertCup {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} {yf ys : List ℕ} {Y : Word}
    (hf : yf.map ltr = Y) (hs : ys.map ltr = Y.map flipLetter) (A B : List Item) {R g₁ g₂ : List ℕ → ℂ} {k : ℕ}
    (hA : ∀ y, yf.head? = some y → y ∉ itemLegs A)
    (hk : k = (itemLegs ((A ++ B).takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length)
    (h₁ : PM.mem (((itemLegs (A ++ B)).take k).map ltr) g₁) (h₂ : PM.mem (((itemLegs (A ++ B)).drop k).map ltr) g₂)
    (hR : ∀ l, R l = g₁ (l.take k) * g₂ (l.drop k)) :
    ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
      k' = (itemLegs ((A ++ (yf ++ ys.reverse).map Sum.inl ++ B).takeWhile
        fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).take k').map ltr) g₁' ∧
      PM.mem (((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).drop k').map ltr) g₂' ∧
      ∀ l, insertCup yf.head? yf.length (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)) R l =
        g₁' (l.take k') * g₂' (l.drop k') := by
  set p : Item → Bool := fun x => decide (x ≠ Sum.inr markTwo) with hp
  cases yf with
  | nil =>
    have hY0 : Y = [] := by rw [← hf, List.map_nil]
    subst hY0
    have hys : ys = [] := by simpa using hs
    subst hys
    simp only [List.reverse_nil, List.map_nil, List.append_nil, List.head?_nil, insertCup]
    exact ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩
  | cons y rest =>
    set blk : List ℕ := (y :: rest) ++ ys.reverse with hblk
    have hlenY : Y.length = (y :: rest).length := by rw [← hf, List.length_map]
    have hblkW : blk.map ltr = Y ++ WordNode.dualWord Y := by
      rw [hblk, List.map_append, hf, List.map_reverse, hs, dualWord_eq_map_flip]
    have hWlen : (Y ++ WordNode.dualWord Y).length = 2 * (y :: rest).length := by
      rw [List.length_append, dualWord_length, hlenY]; ring
    have hblkLen : blk.length = 2 * (y :: rest).length := by
      rw [← hWlen, ← hblkW, List.length_map]
    have hy : y ∉ itemLegs A := hA y rfl
    have hmem : y ∈ itemLegs (A ++ blk.map Sum.inl ++ B) := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hidx : (itemLegs (A ++ blk.map Sum.inl ++ B)).idxOf y = (itemLegs A).length := by
      have := idxOf_insert A B y (rest ++ ys.reverse) hy
      rw [hblk, List.cons_append]
      exact this
    have hins : ∀ l, insertCup (y :: rest).head? (y :: rest).length (itemLegs (A ++ blk.map Sum.inl ++ B)) R l =
        PlaneMaps.insertF (itemLegs A).length (2 * (y :: rest).length) (fun l' => g₁ (l'.take k) * g₂ (l'.drop k))
          (cupLen (y :: rest).length) l := by
      intro l
      simp only [insertCup, List.head?_cons, hmem, ↓reduceIte, hidx]
      rw [show R = fun l' => g₁ (l'.take k) * g₂ (l'.drop k) from funext hR]
    have legsNew : itemLegs (A ++ blk.map Sum.inl ++ B) = itemLegs A ++ blk ++ itemLegs B := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
    have legsOld : itemLegs (A ++ B) = itemLegs A ++ itemLegs B := itemLegs_append A B
    have blkProgram : ∀ x ∈ blk.map (Sum.inl : ℕ → Item), p x = true := by
      intro x hx
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
      simp [hp]
    by_cases hA2 : Sum.inr markTwo ∈ A
    · -- the second mark lies before the block
      have hpm : p (Sum.inr markTwo) = false := by simp [hp]
      set tw := A.takeWhile p with htw
      set dw := A.dropWhile p with hdw
      have hAsplit : A = tw ++ dw := List.takeWhile_append_dropWhile.symm
      have t₁ : (A ++ B).takeWhile p = tw := takeWhile_append_of_not hpm B hA2
      have t₂ : (A ++ blk.map Sum.inl ++ B).takeWhile p = tw := by
        rw [takeWhile_append_of_not hpm B (List.mem_append_left _ hA2), takeWhile_append_of_not hpm _ hA2]
      have hkA : k = (itemLegs tw).length := by rw [hk, t₁]
      have legsA : itemLegs A = itemLegs tw ++ itemLegs dw := by
        conv_lhs => rw [hAsplit]
        exact itemLegs_append _ _
      have hka : k ≤ (itemLegs A).length := by rw [legsA, List.length_append, hkA]; omega
      have hda : (itemLegs dw).length = (itemLegs tw ++ itemLegs dw).length - k := by
        rw [List.length_append, hkA]; omega
      refine ⟨k, g₁, PlaneMaps.insertF ((itemLegs A).length - k) (2 * (y :: rest).length) g₂
        (cupLen (y :: rest).length), by rw [t₂, hkA], ?_, ?_, ?_⟩
      · rw [legsNew, legsA, List.append_assoc, List.append_assoc, List.take_left' hkA.symm]
        rw [legsOld, legsA, List.append_assoc, List.take_left' hkA.symm] at h₁
        exact h₁
      · rw [legsNew, legsA, List.append_assoc, List.append_assoc, List.drop_left' hkA.symm]
        rw [legsOld, legsA, List.append_assoc, List.drop_left' hkA.symm, List.map_append] at h₂
        have key := cup_insertF_mem PM (Y := Y) h₂
        rw [List.length_map, hda, hWlen, hlenY] at key
        rw [← List.append_assoc, List.map_append, List.map_append, hblkW]
        exact key
      · intro l
        rw [hins]
        exact insertF_prod_right g₁ g₂ _ hka l
    · -- the second mark lies after the block
      have allA : ∀ x ∈ A, p x = true := by
        intro x hx
        simp only [hp, decide_eq_true_eq]
        rintro rfl
        exact hA2 hx
      set tw := B.takeWhile p with htw
      set dw := B.dropWhile p with hdw
      have hBsplit : B = tw ++ dw := List.takeWhile_append_dropWhile.symm
      have t₁ : (A ++ B).takeWhile p = A ++ tw := List.takeWhile_append_of_pos allA
      have t₂ : (A ++ blk.map Sum.inl ++ B).takeWhile p = A ++ blk.map Sum.inl ++ tw := by
        rw [List.takeWhile_append_of_pos]
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact allA x h
        · exact blkProgram x h
      have legsB : itemLegs B = itemLegs tw ++ itemLegs dw := by
        conv_lhs => rw [hBsplit]
        exact itemLegs_append _ _
      have hkB : k = (itemLegs A).length + (itemLegs tw).length := by
        rw [hk, t₁, itemLegs_append, List.length_append]
      have hk' : (itemLegs (A ++ blk.map Sum.inl ++ tw)).length = k + 2 * (y :: rest).length := by
        rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, List.length_append, List.length_append, hblkLen, hkB]
        ring
      refine ⟨k + 2 * (y :: rest).length, PlaneMaps.insertF (itemLegs A).length (2 * (y :: rest).length) g₁
        (cupLen (y :: rest).length), g₂, by rw [t₂, hk'], ?_, ?_, ?_⟩
      · have e : (itemLegs (A ++ blk.map Sum.inl ++ B)).take (k + 2 * (y :: rest).length) =
            itemLegs A ++ blk ++ itemLegs tw := by
          rw [legsNew, legsB, ← List.append_assoc,
            List.take_left' (by rw [List.length_append, List.length_append, hblkLen, hkB]; ring)]
        have e₁ : (itemLegs (A ++ B)).take k = itemLegs A ++ itemLegs tw := by
          rw [legsOld, legsB, ← List.append_assoc, List.take_left' (by rw [List.length_append, hkB])]
        rw [e]
        rw [e₁, List.map_append] at h₁
        have key := cup_insertF_mem PM (Y := Y) h₁
        rw [List.length_map, hWlen, hlenY] at key
        rw [List.map_append, List.map_append, hblkW]
        exact key
      · have e : (itemLegs (A ++ blk.map Sum.inl ++ B)).drop (k + 2 * (y :: rest).length) = itemLegs dw := by
          rw [legsNew, legsB, ← List.append_assoc,
            List.drop_left' (by rw [List.length_append, List.length_append, hblkLen, hkB]; ring)]
        have e₂ : (itemLegs (A ++ B)).drop k = itemLegs dw := by
          rw [legsOld, legsB, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hkB])]
        rw [e]
        rw [e₂] at h₂
        exact h₂
      · intro l
        rw [hins]
        exact insertF_prod_left g₁ g₂ _ (by rw [hkB]; omega) l

/-- The tree of a detached piece is among the detached trees. -/
theorem mem_treePieces {E : Type} {m : ℕ} {t : CTree} : ∀ {ps : List (Piece E)}, Piece.tree m t ∈ ps →
    t ∈ treePieces ps
  | [], h => absurd h List.not_mem_nil
  | .face _ :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
      · show t ∈ treePieces ps
        exact mem_treePieces h
  | .tree _ _ :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_treePieces h)

variable {D : Type} [Fintype D] [DecidableEq D]

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

include inv move hd normal in
/-- **An outer piece after M2** is read as the new reading of the old piece read anew, at the original addresses. -/
theorem m2_next_pieceReading (Kt' : OpenKit) {P : Piece D} (hP : P ∈ st.pieces) :
    (st.m2Next Kt' d move yf ys).deco.pieceReading ((P.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag) =
      (st.m2Deco d yf ys).pieceReading (P.mapFace (OState.m2Tr d)) := by
  rw [OState.m2Next, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
    have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ (mem_facePieces hP)
    have all := (m2_white_list inv move hd normal hL).1
    simp only [Piece.mapFace, Piece.pullTo, Piece.map]
    rw [pullList_map_of_surv _ fun x hx => (move.cut_flag_iff st.C x).mpr (all x hx)]
    rfl
  | tree m t => rfl

include inv move hd normal in
/-- **The marks of an outer piece are kept by M2.** -/
theorem m2_piece_marks (hren : (intervalLegs (st.m2Fz d)).map (renameTo (intervalLegs (st.m2Fz d)) yf) = yf)
    {P : Piece D} (hP : P ∈ st.pieces) {k : ℕ} (hk : Sum.inr k ∈ st.deco.pieceReading P) :
    Sum.inr k ∈ (st.m2Deco d yf ys).pieceReading (P.mapFace (OState.m2Tr d)) := by
  cases P with
  | face L =>
    have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ (mem_facePieces hP)
    have ch := m2_readChange inv move hd normal yf ys hren hL
    simp only [Piece.mapFace, Deco.pieceReading] at hk ⊢
    by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ L
    · obtain ⟨A, B, h₁, h₂⟩ := ch.2 hra
      rw [h₂]
      rw [h₁] at hk
      simp only [List.mem_append] at hk ⊢
      (first | (clear * -; tauto) | tauto)
    · rw [ch.1 hra]
      exact hk
  | tree m t => exact hk

include inv move hd normal in
/-- **The outer pieces after M2 keep their marks.** -/
theorem m2_pieces_shape (fresh : M2Fresh Kt st d yf ys) :
    (∃ P, (st.m2Next Kt d move yf ys).pieces = [P] ∧
      Sum.inr markOne ∈ (st.m2Next Kt d move yf ys).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.m2Next Kt d move yf ys).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.m2Next Kt d move yf ys).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.m2Next Kt d move yf ys).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.m2Next Kt d move yf ys).deco.pieceReading P₂ := by
  have hren := m2_rename inv move hd normal yf ys fresh
  have pieces : (st.m2Next Kt d move yf ys).pieces =
      (st.pieces.map (Piece.mapFace (OState.m2Tr d))).map (Piece.pullTo (move.cut st.C).flag) := rfl
  rcases inv.pieces_shape with ⟨P, hP, h1, h2⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    refine Or.inl ⟨(P.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag, by rw [pieces, hP]; rfl, ?_, ?_⟩
    · rw [m2_next_pieceReading inv move hd normal yf ys Kt mem]
      exact m2_piece_marks inv move hd normal yf ys hren mem h1
    · rw [m2_next_pieceReading inv move hd normal yf ys Kt mem]
      exact m2_piece_marks inv move hd normal yf ys hren mem h2
  · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine Or.inr ⟨(P₁.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag,
      (P₂.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag, by rw [pieces, hP]; rfl, ?_, ?_⟩
    · rw [m2_next_pieceReading inv move hd normal yf ys Kt mem₁]
      exact m2_piece_marks inv move hd normal yf ys hren mem₁ h1
    · rw [m2_next_pieceReading inv move hd normal yf ys Kt mem₂]
      exact m2_piece_marks inv move hd normal yf ys hren mem₂ h2

include inv move hd normal in
/-- **The outer reading after M2** at the original addresses: kept when `ra` lies on no outer face, the block of the
new legs inserted in the entry of `ra` when it does. -/
theorem m2_outer_change (hren : (intervalLegs (st.m2Fz d)).map (renameTo (intervalLegs (st.m2Fz d)) yf) = yf) :
    (st.S.left⁻¹ (st.S.right d) ∉ (facePieces st.pieces).flatten →
      st.m2OuterReading d yf ys = st.frame.outerReading) ∧
    (st.S.left⁻¹ (st.S.right d) ∈ (facePieces st.pieces).flatten → ∃ A B, st.frame.outerReading = A ++ B ∧
      st.m2OuterReading d yf ys = A ++ (yf ++ ys.reverse).map Sum.inl ++ B) := by
  have hnd : (facePieces st.pieces).flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append] at h
    exact (List.nodup_append.mp h).2.1
  have hshape : (∃ P, st.pieces = [P] ∧ Sum.inr markOne ∈ st.deco.pieceReading P) ∨
      ∃ P₁ P₂, st.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ st.deco.pieceReading P₁ ∧
        Sum.inr markTwo ∈ st.deco.pieceReading P₂ := by
    rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
    · exact Or.inl ⟨P, hP, h1⟩
    · exact Or.inr ⟨P₁, P₂, hP, h1, h2⟩
  exact outerReading_m2 (fr := st.frame)
    (fr' := ⟨st.m2Deco d yf ys, [], [], [], st.m2PiecesD d, fun _ => 0, st.ltr, [], []⟩)
    (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩) rfl
    (fun L hL => m2_readChange inv move hd normal yf ys hren (List.mem_append_right _ hL)) hnd hshape

include inv move hd normal in
/-- **The outer reading after M2** is the new outer reading at the original addresses. -/
theorem m2_next_outerReading (Kt' : OpenKit) :
    (st.m2Next Kt' d move yf ys).frame.outerReading = st.m2OuterReading d yf ys := by
  have pieces : (st.m2Next Kt' d move yf ys).pieces =
      (st.pieces.map (Piece.mapFace (OState.m2Tr d))).map (Piece.pullTo (move.cut st.C).flag) := rfl
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have e : (st.m2Next Kt' d move yf ys).pieces = [(P.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag] := by
      rw [pieces, hP]; rfl
    simp only [Frame.outerReading, OState.frame, e, OState.m2OuterReading, OState.m2PiecesD, hP, List.map_cons,
      List.map_nil]
    rw [m2_next_pieceReading inv move hd normal yf ys Kt' mem]
  · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have e : (st.m2Next Kt' d move yf ys).pieces = [(P₁.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag,
        (P₂.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag] := by
      rw [pieces, hP]; rfl
    simp only [Frame.outerReading, OState.frame, e, OState.m2OuterReading, OState.m2PiecesD, hP, List.map_cons,
      List.map_nil]
    rw [m2_next_pieceReading inv move hd normal yf ys Kt' mem₁,
      m2_next_pieceReading inv move hd normal yf ys Kt' mem₂]

include inv in
/-- **The legs read in the outer region are legs of the state.** -/
theorem StateInv.outer_legs : ∀ n ∈ itemLegs st.frame.outerReading, n ∈ st.legs := by
  have hpiece : ∀ P ∈ st.pieces, ∀ n ∈ itemLegs (st.deco.pieceReading P), n ∈ st.legs := by
    intro P hP n hn
    cases P with
    | face L => exact inv.reading_legs (List.mem_append_right _ (mem_facePieces hP)) n hn
    | tree m t =>
      rw [← inv.legs_obj.mem_iff]
      simp only [Deco.pieceReading, itemLegs_append] at hn
      have hn' : n ∈ t.legs := by
        rcases List.mem_append.mp hn with h | h
        · rw [CTree.legs_eq_items]; exact h
        · simp [itemLegs] at h
      have ht : t ∈ treePieces st.pieces := mem_treePieces hP
      unfold OState.objLegs
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hn'⟩)
  have rot : ∀ (rd : List Item) (m : ℕ), ∀ n, n ∈ itemLegs (afterMark rd m) → n ∈ itemLegs rd := by
    intro rd m n hn
    unfold afterMark itemLegs at hn
    exact ((List.rotate_perm rd _).filterMap _).mem_iff.mp hn
  intro n hn
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    simp only [Frame.outerReading, OState.frame, hP] at hn
    exact hpiece P mem n (rot _ _ n hn)
  · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
    simp only [Frame.outerReading, OState.frame, hP, itemLegs_append, List.mem_append] at hn
    rcases hn with h | h
    · exact hpiece P₁ mem₁ n (rot _ _ n h)
    · exact hpiece P₂ mem₂ n (rot _ _ n h)

include inv move hd normal in
/-- **The outer content after M2 is plane**: with one piece split at the second mark, with two pieces whole. -/
theorem m2_outer_ok (fresh : M2Fresh Kt st d yf ys) : (st.m2Next Kt d move yf ys).OuterPlane Kt PM := by
  have hren := m2_rename inv move hd normal yf ys fresh
  have hread := m2_outer_change inv move hd normal yf ys hren
  have hnew := m2_next_outerReading inv move hd normal yf ys Kt
  have legs := inv.outer_legs
  have yfHead : ∀ y, yf.head? = some y → y ∈ yf := fun y hy => by
    cases yf with
    | nil => simp at hy
    | cons y' r => simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; exact List.mem_cons_self
  have hmap : (st.m2Next Kt d move yf ys).outerMap =
      insertCup yf.head? yf.length (itemLegs (st.m2OuterReading d yf ys)) st.outerMap := rfl
  have pieces : (st.m2Next Kt d move yf ys).pieces =
      (st.pieces.map (Piece.mapFace (OState.m2Tr d))).map (Piece.pullTo (move.cut st.C).flag) := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · have e : (st.m2Next Kt d move yf ys).pieces = [(P.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag] := by
      rw [pieces, hP]; rfl
    simp only [hP] at old
    simp only [e]
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    rw [hnew, hmap]
    change ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
      k' = (itemLegs ((st.m2OuterReading d yf ys).takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (((itemLegs (st.m2OuterReading d yf ys)).take k').map st.ltr) g₁' ∧
      PM.mem (((itemLegs (st.m2OuterReading d yf ys)).drop k').map st.ltr) g₂' ∧
      ∀ l, insertCup yf.head? yf.length (itemLegs (st.m2OuterReading d yf ys)) st.outerMap l =
        g₁' (l.take k') * g₂' (l.drop k')
    change PM.mem (((itemLegs st.frame.outerReading).take k).map st.ltr) g₁ at h₁
    change PM.mem (((itemLegs st.frame.outerReading).drop k).map st.ltr) g₂ at h₂
    by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hra
      rw [e₂]
      rw [e₁] at hk h₁ h₂ legs
      exact split_insertCup PM fresh.letters_f fresh.letters_s A B (fun y hy hyA =>
        (fresh.fresh y (legs y (by rw [itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy))
        hk h₁ h₂ hR
    · rw [hread.1 hra]
      refine ⟨k, g₁, g₂, hk, h₁, h₂, fun l => ?_⟩
      rw [insertCup_keep _ _ _ _ (fun y hy hmem => (fresh.fresh y (legs y hmem)).1 (yfHead y hy))]
      exact hR l
  · have e : (st.m2Next Kt d move yf ys).pieces = [(P₁.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag,
        (P₂.mapFace (OState.m2Tr d)).pullTo (move.cut st.C).flag] := by
      rw [pieces, hP]; rfl
    simp only [hP] at old
    simp only [e]
    rw [hnew, hmap]
    change PM.mem ((itemLegs (st.m2OuterReading d yf ys)).map st.ltr)
      (insertCup yf.head? yf.length (itemLegs (st.m2OuterReading d yf ys)) st.outerMap)
    change PM.mem ((itemLegs st.frame.outerReading).map st.ltr) st.outerMap at old
    by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hra
      rw [e₂]
      rw [e₁] at old legs
      exact mem_insertCup PM fresh.letters_f fresh.letters_s A B (fun y hy hyA =>
        (fresh.fresh y (legs y (by rw [itemLegs_append]; exact List.mem_append_left _ hyA))).1 (yfHead y hy)) old
    · rw [hread.1 hra, insertCup_keep _ _ _ _ (fun y hy hmem => (fresh.fresh y (legs y hmem)).1 (yfHead y hy))]
      exact old

end Outer

end SymPlGH.Decision.Even.Open
