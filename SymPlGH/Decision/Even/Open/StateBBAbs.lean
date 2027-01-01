module

public import SymPlGH.Decision.Even.Open.StateBBMove
public import SymPlGH.Decision.Even.Open.StateMergeOuterMap

/-!
# A black bigon with one opposite face outer

Lemma 14.9 (the shaded bigon; when a cut hits the outer region, the two marked intervals keep their
old order; the rule is local to the host and does not depend on which faces are
opposite). When one of the two opposite faces of a black bigon is the outer face, the merged face takes its place
among the outer pieces (`Piece.replaceFace`), the inner face is absorbed into the outer content, and the reading of
the outer face gains a block of legs: the cups joining the new legs around the old content of the inner face
(`bb_region_absorb`). A block of legs inserted into the reading of one outer face is inserted into the outer reading
(`outerReading_insert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### A face piece replaced by another -/

/-- **The face piece `old` replaced by the face piece `new`**, every other piece kept. -/
def Piece.replaceFace {E : Type} [DecidableEq E] (old new : List E) : Piece E → Piece E
  | .face L => if L = old then .face new else .face L
  | .tree m t => .tree m t

section Replace

variable {E : Type} [DecidableEq E]

/-- Replacing a face list does not change the tree pieces. -/
theorem treePieces_replaceFace (old new : List E) : ∀ ps : List (Piece E),
    treePieces (ps.map (Piece.replaceFace old new)) = treePieces ps
  | [] => rfl
  | .face L :: ps => by
      simp only [List.map_cons, Piece.replaceFace]
      split_ifs <;> simp only [treePieces, treePieces_replaceFace old new ps]
  | .tree m t :: ps => by simp only [List.map_cons, Piece.replaceFace, treePieces, treePieces_replaceFace old new ps]

/-- Replacing a face list replaces it among the face pieces. -/
theorem facePieces_replaceFace (old new : List E) : ∀ ps : List (Piece E),
    facePieces (ps.map (Piece.replaceFace old new)) = (facePieces ps).map fun L => if L = old then new else L
  | [] => rfl
  | .face L :: ps => by
      simp only [List.map_cons, Piece.replaceFace]
      split_ifs with h <;> simp only [facePieces, facePieces_replaceFace old new ps, List.map_cons, h, ↓reduceIte]
  | .tree m t :: ps => by
      simp only [List.map_cons, Piece.replaceFace, facePieces, facePieces_replaceFace old new ps]

/-- A tree piece of the pieces after replacing a face is a tree piece before. -/
theorem mem_tree_of_replaceFace {old new : List E} {m : ℕ} {t : CTree} :
    ∀ {ps : List (Piece E)}, Piece.tree m t ∈ ps.map (Piece.replaceFace old new) → Piece.tree m t ∈ ps
  | [], h => absurd h List.not_mem_nil
  | P :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases P with
        | face L =>
            simp only [Piece.replaceFace] at h
            split_ifs at h
        | tree m' t' =>
            simp only [Piece.replaceFace, Piece.tree.injEq] at h
            rw [h.1, h.2]
            exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_tree_of_replaceFace h)

end Replace

/-! ### A block of legs inserted into an outer reading -/

/-- **A block without marks inserted into the reading of one outer face is inserted into the outer reading**: the
other pieces read as before, and the reading of the face, read from its mark, is `X ++ Y` before and `X ++ blk ++ Y`
after. -/
theorem outerReading_insert {E : Type} [DecidableEq E] {fr fr' : Frame E} {L L' : List E} {blk : List Item}
    (hblk : ∀ m, Sum.inr m ∉ blk) (hps : fr'.pieces = fr.pieces.map (Piece.replaceFace L L'))
    (hL : Piece.face L ∈ fr.pieces)
    (hnd : ∀ Q₁ Q₂, fr.pieces = [Q₁, Q₂] → Q₁ = Piece.face L ∨ Q₂ = Piece.face L → Q₁ ≠ Q₂)
    (same : ∀ Q ∈ fr.pieces, Q ≠ Piece.face L → fr'.dc.pieceReading (Q.replaceFace L L') = fr.dc.pieceReading Q)
    (shape : (∃ P, fr.pieces = [P] ∧ Sum.inr markOne ∈ fr.dc.pieceReading P) ∨
      ∃ P₁ P₂, fr.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ fr.dc.pieceReading P₁ ∧
        Sum.inr markTwo ∈ fr.dc.pieceReading P₂)
    (rd : ∀ m, Sum.inr m ∈ fr.dc.reading L → ∃ X Y, Sum.inr m ∈ X ++ Y ∧
      afterMark (fr.dc.reading L) m = afterMark (X ++ Y) m ∧
        afterMark (fr'.dc.reading L') m = afterMark (X ++ blk ++ Y) m) :
    ∃ A B, fr.outerReading = A ++ B ∧ fr'.outerReading = A ++ blk ++ B := by
  have self : Piece.replaceFace L L' (Piece.face L) = Piece.face L' := by simp [Piece.replaceFace]
  have block : ∀ m, Sum.inr m ∈ fr.dc.reading L → ∃ A' B', afterMark (fr.dc.reading L) m = A' ++ B' ∧
      afterMark (fr'.dc.reading L') m = A' ++ blk ++ B' := by
    intro m hm
    obtain ⟨X, Y, hXY, e₁, e₂⟩ := rd m hm
    obtain ⟨A', B', f₁, f₂⟩ := afterMark_replace X Y [] blk m hXY (by simp) (hblk m)
    refine ⟨A', B', ?_, ?_⟩
    · rw [e₁, show X ++ Y = X ++ [] ++ Y by simp, f₁]
      simp
    · rw [e₂, f₂]
  rcases shape with ⟨P, h, hm⟩ | ⟨P₁, P₂, h, hm₁, hm₂⟩
  · have eP : P = Piece.face L := by rw [h] at hL; exact (List.mem_singleton.mp hL).symm
    subst eP
    obtain ⟨A', B', f₁, f₂⟩ := block markOne hm
    have h' : fr'.pieces = [Piece.face L'] := by rw [hps, h, List.map_singleton, self]
    refine ⟨A', B', ?_, ?_⟩
    · rw [Frame.outerReading_one h]
      exact f₁
    · rw [Frame.outerReading_one h']
      exact f₂
  · rcases List.mem_cons.mp (show Piece.face L ∈ [P₁, P₂] from h ▸ hL) with e | e
    · subst e
      have hne := hnd _ _ h (.inl rfl)
      obtain ⟨A', B', f₁, f₂⟩ := block markOne hm₁
      have hP₂ : P₂ ∈ fr.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have h' : fr'.pieces = [Piece.face L', P₂.replaceFace L L'] := by rw [hps, h]; simp [self]
      refine ⟨A', B' ++ afterMark (fr.dc.pieceReading P₂) markTwo, ?_, ?_⟩
      · rw [Frame.outerReading_two h]
        show afterMark (fr.dc.reading L) markOne ++ _ = _
        rw [f₁, List.append_assoc]
      · rw [Frame.outerReading_two h', same P₂ hP₂ (Ne.symm hne)]
        show afterMark (fr'.dc.reading L') markOne ++ _ = _
        rw [f₂]
        simp only [List.append_assoc]
    · rw [List.mem_singleton] at e
      subst e
      have hne := hnd _ _ h (.inr rfl)
      obtain ⟨A', B', f₁, f₂⟩ := block markTwo hm₂
      have hP₁ : P₁ ∈ fr.pieces := by rw [h]; exact List.mem_cons_self
      have h' : fr'.pieces = [P₁.replaceFace L L', Piece.face L'] := by rw [hps, h]; simp [self]
      refine ⟨afterMark (fr.dc.pieceReading P₁) markOne ++ A', B', ?_, ?_⟩
      · rw [Frame.outerReading_two h]
        show _ ++ afterMark (fr.dc.reading L) markTwo = _
        rw [f₁, List.append_assoc]
      · rw [Frame.outerReading_two h', same P₁ hP₁ hne]
        show _ ++ afterMark (fr'.dc.reading L') markTwo = _
        rw [f₂]
        simp only [List.append_assoc]

/-! ### Contours holding legs only -/

/-- The contour of a tree without leaves is the list of its legs. -/
theorem CTree.items_eq_of_leaves {t : CTree} (h : t.leaves = []) : t.items = t.legs.map Sum.inl := by
  have e := eq_map_inl_of_legs (items_legs_of_leaves h)
  rwa [show itemLegs t.items = t.legs from (CTree.legs_eq_items t).symm] at e

/-- The indicator joining two lists of legs is symmetric. -/
theorem joinVal_comm (u v : List ℕ) (ℓ : ℕ → ℕ) : joinVal u v ℓ = joinVal v u ℓ :=
  ite_eq_comm_one (u.map ℓ) (v.map ℓ)

/-! ### A block of legs inserted into the outer region -/

/-- **A block of legs inserted into the outer region keeps it plane**: the outer reading gains the block after `A`,
and the outer map is the old map with a plane map on the block inserted there. -/
theorem OState.outerPlane_insert {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {Kt : OpenKit} {PM : PlaneMaps Kt.dim ℂ} {st : OState E} {st' : OState E'} {A B : List Item} {blk : List ℕ}
    {s : List ℕ → ℂ} (hlen : st'.pieces.length = st.pieces.length) (ho : st.frame.outerReading = A ++ B)
    (ho' : st'.frame.outerReading = A ++ blk.map Sum.inl ++ B)
    (hmap : st'.outerMap = SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length blk.length st.outerMap s)
    (hs : PM.mem (blk.map st.ltr) s) (hltr : st'.ltr = st.ltr) (old : st.OuterPlane Kt PM) :
    st'.OuterPlane Kt PM := by
  have hw : ∀ l, st'.legWord l = st.legWord l := fun l => by simp only [OState.legWord, hltr]
  have OL : itemLegs st.frame.outerReading = itemLegs A ++ itemLegs B := by rw [ho, itemLegs_append]
  have NL : itemLegs st'.frame.outerReading = itemLegs A ++ blk ++ itemLegs B := by
    rw [ho', itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have hs' : PM.mem (st.legWord blk) s := hs
  unfold OState.OuterPlane at old ⊢
  rcases hP : st.pieces with _ | ⟨P, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩
  · rw [hP] at old
    exact False.elim old
  · rw [hP] at old hlen
    obtain ⟨P', hP'⟩ : ∃ P', st'.pieces = [P'] := by
      rcases h' : st'.pieces with _ | ⟨P', _ | ⟨Q, rest⟩⟩
      · rw [h'] at hlen; simp at hlen
      · exact ⟨P', rfl⟩
      · rw [h'] at hlen; simp at hlen
    rw [hP']
    dsimp only
    dsimp only at old
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    have hR' : st.outerMap = fun l₀ => g₁ (l₀.take k) * g₂ (l₀.drop k) := funext hR
    by_cases hA2 : Sum.inr markTwo ∈ A
    · have pm : (fun x : Item => decide (x ≠ Sum.inr markTwo)) (Sum.inr markTwo) = false := by simp
      have tw : ∀ Z : List Item, (A ++ Z ++ B).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
          A.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun Z => by
        rw [List.append_assoc]
        exact takeWhile_append_of_not (p := fun x : Item => decide (x ≠ Sum.inr markTwo)) pm _ hA2
      have hk' : k = (itemLegs (A.takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length := by
        rw [hk, ho, show A ++ B = A ++ [] ++ B by simp, tw]
      have hkle : k ≤ (itemLegs A).length := by
        rw [hk']
        exact ((List.takeWhile_prefix _).sublist.filterMap _).length_le
      refine ⟨k, g₁, SymPlGH.Decision.Even.PlaneMaps.insertF ((itemLegs A).length - k) blk.length g₂ s, ?_, ?_, ?_,
        ?_⟩
      · rw [ho', tw]
        exact hk'
      · rw [NL, hw, List.append_assoc, List.take_append_of_le_length hkle]
        rw [OL, List.take_append_of_le_length hkle] at h₁
        exact h₁
      · rw [NL, hw, List.append_assoc, List.drop_append_of_le_length hkle]
        rw [OL, List.drop_append_of_le_length hkle] at h₂
        have := PM.insert' (U := st.legWord ((itemLegs A).drop k)) (V := st.legWord (itemLegs B))
          (by simpa only [OState.legWord, List.map_append] using h₂) hs'
        simpa only [OState.legWord, List.map_append, List.length_map, List.length_drop, List.append_assoc] using this
      · intro l
        rw [hmap, hR', insertF_prod_right g₁ g₂ s hkle l]
    · have allA : ∀ x ∈ A, (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun x hx => by
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact hA2 hx
      have allZ : ∀ x ∈ blk.map (Sum.inl : ℕ → Item), (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true :=
        fun x hx => by
          obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
          simp
      have tw₀ : (A ++ B).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
          A ++ B.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := List.takeWhile_append_of_pos allA
      have tw₁ : (A ++ blk.map Sum.inl ++ B).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
          A ++ blk.map Sum.inl ++ B.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := by
        rw [List.append_assoc, List.takeWhile_append_of_pos allA, List.takeWhile_append_of_pos allZ,
          List.append_assoc]
      set tB := B.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) with htB
      set dB := B.dropWhile (fun x => decide (x ≠ Sum.inr markTwo)) with hdB
      have hB : itemLegs B = itemLegs tB ++ itemLegs dB := by
        rw [← itemLegs_append, htB, hdB, List.takeWhile_append_dropWhile]
      have hk' : k = (itemLegs A).length + (itemLegs tB).length := by
        rw [hk, ho, tw₀, itemLegs_append, List.length_append]
      refine ⟨k + blk.length, SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length blk.length g₁ s, g₂,
        ?_, ?_, ?_, ?_⟩
      · rw [ho', tw₁, itemLegs_append, itemLegs_append, itemLegs_map_inl, List.length_append, List.length_append,
          hk']
        omega
      · have n₁ : itemLegs st'.frame.outerReading = (itemLegs A ++ blk ++ itemLegs tB) ++ itemLegs dB := by
          rw [NL, hB]
          simp only [List.append_assoc]
        have n₀ : itemLegs st.frame.outerReading = (itemLegs A ++ itemLegs tB) ++ itemLegs dB := by
          rw [OL, hB, List.append_assoc]
        have e₁ : (itemLegs st'.frame.outerReading).take (k + blk.length) = itemLegs A ++ blk ++ itemLegs tB := by
          rw [n₁]
          exact List.take_left' (by simp only [List.length_append]; omega)
        have e₀ : (itemLegs st.frame.outerReading).take k = itemLegs A ++ itemLegs tB := by
          rw [n₀]
          exact List.take_left' (by simp only [List.length_append]; omega)
        rw [e₁, hw]
        rw [e₀] at h₁
        have := PM.insert' (U := st.legWord (itemLegs A)) (V := st.legWord (itemLegs tB))
          (by simpa only [OState.legWord, List.map_append] using h₁) hs'
        simpa only [OState.legWord, List.map_append, List.length_map] using this
      · have n₁ : itemLegs st'.frame.outerReading = (itemLegs A ++ blk ++ itemLegs tB) ++ itemLegs dB := by
          rw [NL, hB]
          simp only [List.append_assoc]
        have n₀ : itemLegs st.frame.outerReading = (itemLegs A ++ itemLegs tB) ++ itemLegs dB := by
          rw [OL, hB, List.append_assoc]
        have e₁ : (itemLegs st'.frame.outerReading).drop (k + blk.length) = itemLegs dB := by
          rw [n₁]
          exact List.drop_left' (by simp only [List.length_append]; omega)
        have e₀ : (itemLegs st.frame.outerReading).drop k = itemLegs dB := by
          rw [n₀]
          exact List.drop_left' (by simp only [List.length_append]; omega)
        rw [e₁, hw]
        rw [e₀] at h₂
        exact h₂
      · intro l
        rw [hmap, hR', insertF_prod_left g₁ g₂ s (by rw [hk']; omega) l]
  · rw [hP] at old hlen
    obtain ⟨Q₁, Q₂, hQ⟩ : ∃ Q₁ Q₂, st'.pieces = [Q₁, Q₂] := by
      rcases h' : st'.pieces with _ | ⟨Q₁, _ | ⟨Q₂, _ | ⟨Q₃, rest⟩⟩⟩
      · rw [h'] at hlen; simp at hlen
      · rw [h'] at hlen; simp at hlen
      · exact ⟨Q₁, Q₂, rfl⟩
      · rw [h'] at hlen; simp at hlen
    rw [hQ]
    change PM.mem (st'.legWord (itemLegs st'.frame.outerReading)) st'.outerMap
    change PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap at old
    rw [NL, hmap, hw]
    rw [OL] at old
    have := PM.insert' (U := st.legWord (itemLegs A)) (V := st.legWord (itemLegs B))
      (by simpa only [OState.legWord, List.map_append] using old) hs'
    simpa only [OState.legWord, List.map_append, List.length_map] using this
  · rw [hP] at old
    exact False.elim old

variable {D : Type} [Fintype D] [DecidableEq D]

section Inner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **An inner white face reads legs only**: its corners hold legs and marks, and it reads no mark. -/
theorem StateInv.inner_reading_inl {w : WRec D} (hw : w ∈ st.whites) :
    ∀ x ∈ st.deco.reading w.ds, ∃ n, x = Sum.inl n := by
  intro x hx
  obtain ⟨cyc, white⟩ := inv.records.whiteCycle _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hx' := hx
  unfold Deco.reading at hx'
  rw [List.getLast?_eq_some_getLast cyc.ne_nil] at hx'
  obtain ⟨a, -, w', hw', hxe⟩ := Deco.mem_chain hx'
  have hw'L : w' ∈ w.ds := by
    rcases List.mem_cons.mp hw' with h | h
    · rw [h]; exact List.getLast_mem _
    · exact h
  rcases List.mem_append.mp hxe with h | h
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h
    exact ⟨n, rfl⟩
  · rcases inv.seg_items _ (inv.right_white cyc white hw'L).1 x h with h' | h' | h'
    · exact h'
    · exact absurd (h' ▸ hx) (inv.inner_marks w hw).1
    · exact absurd (h' ▸ hx) (inv.inner_marks w hw).2

end Inner

/-! ### The first opposite face outer -/

/-- **The data of a black bigon whose first opposite face is outer**: the core data, `W₂` first among the inner white
faces listed to end at `re₂`, and `W₁` an outer face listed to end at `re₁`. -/
structure BBOut₁ (st : OState D) (pl : BBPlan D) : Prop extends BBCore st pl where
  whites : st.whites = ⟨pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], pl.R₂⟩ :: pl.restW
  piece : Piece.face (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) ∈ st.pieces

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- The pieces after the move, the first opposite face replaced by the merged face. -/
def bbPieces₁ : List (Piece D) :=
  st.pieces.map (Piece.replaceFace (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))

/-- The old legs of the absorbed face after its fringe interval: its corner of `x` and the run. -/
def bbU₁ : List ℕ := itemLegs (st.seg (st.bbH₂ pl)) ++ st.bbA₂ pl

/-- **The legs inserted into the outer reading** when the first opposite face is outer. -/
def bbBlk₁ : List ℕ :=
  pl.zLx ++ pl.zpx.reverse ++ st.bbU₁ pl ++ intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse

/-- **The outer map after the move**, the block of the absorbed face inserted after `p` legs. -/
def bbOuterMap₁ (p : ℕ) : List ℕ → ℂ :=
  SymPlGH.Decision.Even.PlaneMaps.insertF p (st.bbBlk₁ pl).length st.outerMap
    (absorbMap pl.R₂ pl.zLx.length pl.zpx.length (st.bbU₁ pl).length (intervalLegs (st.bbJ pl)).length)

end OState

section Out₁

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBOut₁ st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include dat in
/-- In the first output of the black-black move, the second white face record is a white face. -/
theorem BBOut₁.memW₂ : (⟨pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], pl.R₂⟩ : WRec D) ∈ st.whites := by
  rw [dat.whites]; exact List.mem_cons_self

include dat in
/-- In the first output of the black-black move, every remaining white face record is a white face. -/
theorem BBOut₁.memRestW {w : WRec D} (hw : w ∈ pl.restW) : w ∈ st.whites := by
  rw [dat.whites]; exact List.mem_cons_of_mem _ hw

include inv dat in
/-- In the first output of the black-black move, the first white face is a white face cycle. -/
theorem BBOut₁.cyc₁ : IsCycleList (facePerm st.S) (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) ∧
    ∀ x ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], st.C.faceColour x = false :=
  inv.records.outerCycle _ (mem_facePieces dat.piece)

include inv dat in
/-- In the first output of the black-black move, the second white face is a white face cycle. -/
theorem BBOut₁.cyc₂ : IsCycleList (facePerm st.S) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) ∧
    ∀ x ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], st.C.faceColour x = false :=
  inv.records.whiteCycle _ (List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩)

include inv dat in
/-- The far end of the second bigon edge lies on no outer face. -/
theorem BBOut₁.re₂_inner : st.bbRe₂ pl ∉ (facePieces st.pieces).flatten :=
  inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩,
    List.mem_append_right _ (List.mem_singleton_self _)⟩)

include inv dat move in
/-- **The darts of the merged face survive.** -/
theorem BBOut₁.surv_merged {x : D} (hx : x ∈ pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) :
    ∃ e, (move.cut st.C).flag e = x := by
  obtain ⟨c₁, w₁⟩ := dat.cyc₁ inv
  obtain ⟨c₂, w₂⟩ := dat.cyc₂ inv
  rcases List.mem_append.mp hx with h | h
  · have hW : x ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_left _ h
    obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (w₁ x hW)
    exact BBCore.surv_of move.bbCut n₁ n₂
      (fun e => (List.nodup_append.mp c₁.nodup).2.2 x h _ (List.mem_singleton_self _) e)
      (fun e => move.2.2 (c₁.sameCycle_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
        (show st.bbRe₂ pl ∈ _ from e ▸ hW)))
  · have hW : x ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := List.mem_append_left _ h
    obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (w₂ x hW)
    exact BBCore.surv_of move.bbCut n₁ n₂
      (fun e => move.2.2 (c₂.sameCycle_of_mem (show st.bbRe₁ pl ∈ _ from e ▸ hW)
        (List.mem_append_right _ (List.mem_singleton_self _))))
      (fun e => (List.nodup_append.mp c₂.nodup).2.2 x h _ (List.mem_singleton_self _) e)

include inv dat move in
/-- The darts of the other inner white faces survive. -/
theorem BBOut₁.surv_restW {w : WRec D} (hw : w ∈ pl.restW) {x : D} (hx : x ∈ w.ds) :
    ∃ e, (move.cut st.C).flag e = x := by
  have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.whiteCycle _ hwds).2 x hx)
  refine BBCore.surv_of move.bbCut n₁ n₂ (fun e => ?_) (fun e => ?_)
  · exact inv.face_parts.2.2.2 x (List.mem_flatten.mpr ⟨_, hwds, hx⟩)
      (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, by rw [e]; simp⟩)
  · have nd := inv.face_parts.1
    rw [dat.whites] at nd
    simp only [List.map_cons, List.flatten_cons] at nd
    exact (List.nodup_append.mp nd).2.2 x (by rw [e]; simp) x
      (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hx⟩) rfl

include inv dat move in
/-- The darts of the other outer faces survive. -/
theorem BBOut₁.surv_piece {L : List D} (hL : L ∈ facePieces st.pieces)
    (hne : L ≠ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) {x : D} (hx : x ∈ L) : ∃ e, (move.cut st.C).flag e = x := by
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.outerCycle _ hL).2 x hx)
  refine BBCore.surv_of move.bbCut n₁ n₂ (fun e => hne ?_) (fun e => dat.re₂_inner inv ?_)
  · exact inv.face_eq (List.mem_append_right _ hL) (List.mem_append_right _ (mem_facePieces dat.piece)) hx
      (by rw [e]; simp)
  · exact List.mem_flatten.mpr ⟨L, hL, e ▸ hx⟩

include inv dat move in
/-- **The inner white faces after the move** at the original addresses: the other inner faces. -/
theorem BBOut₁.frameD_whites {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW ps om)).whites = pl.restW := by
  show ((pl.restW.map fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)).map
    fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id pl.restW]
  refine List.map_congr_left fun w hw => ?_
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw hx]

include inv dat move in
/-- **The outer pieces after the move** at the original addresses: the merged face in place of `W₁`. -/
theorem BBOut₁.frameD_pieces {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om)).pieces =
      st.bbPieces₁ pl := by
  show ((st.bbPieces₁ pl).map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.bbPieces₁ pl)]
  refine List.map_congr_left fun P hP => ?_
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  cases P₀ with
  | face L =>
      simp only [Piece.replaceFace]
      split_ifs with h
      · simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
      · simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP₀) h hx]
  | tree m t => rfl

include inv dat move in
/-- **The readings of the outer face `W₁`, the absorbed face `W₂` and the merged face**, item by item. -/
theorem BBOut₁.readings :
    st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) = (intervalLegs (st.bbI pl)).map Sum.inl ++
      (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
        st.seg pl.e₁) ∧
    st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = (intervalLegs (st.bbJ pl)).map Sum.inl ++
      st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
        (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ∧
    (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
      (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ++
        (st.bbYg pl Kt).items ++
        (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
          st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) :=
  dat.reading_itemsG inv move (dat.cyc₁ inv).1 (dat.cyc₂ inv).1

include inv dat move in
/-- **The outer reading after the move** is the outer reading with the block of the absorbed face inserted after the
legs of the interval `I`. -/
theorem BBOut₁.outer_split (fresh : BBFresh Kt st pl) :
    ∃ A B, st.frame.outerReading = A ++ B ∧ ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om)).outerReading =
        A ++ (st.bbBlk₁ pl).map Sum.inl ++ B := by
  suffices h : ∃ A B, st.frame.outerReading = A ++ B ∧
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) [] (st.bbPieces₁ pl) st.outerMap)).outerReading =
        A ++ (st.bbBlk₁ pl).map Sum.inl ++ B by
    obtain ⟨A, B, h₁, h₂⟩ := h
    exact ⟨A, B, h₁, fun ws om => (Frame.outerReading_congr rfl rfl).trans h₂⟩
  obtain ⟨ra, rb, rc⟩ := dat.readings inv move
  obtain ⟨c₁, w₁⟩ := dat.cyc₁ inv
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  have allW₂ := inv.inner_reading_inl dat.memW₂
  change ∀ x ∈ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]), ∃ n, x = Sum.inl n at allW₂
  rw [rb] at allW₂
  set B₁ := st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++
    (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++ st.seg pl.e₁ with hB₁
  set B₂ := st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++
    st.seg (st.bbE₂ pl) with hB₂
  have hSB : st.seg (st.bbH₂ pl) ++ B₂ = (st.bbU₁ pl).map Sum.inl := by
    have e := eq_map_inl_of_legs (l := st.seg (st.bbH₂ pl) ++ B₂) fun x hx =>
      allW₂ x (by rw [List.append_assoc]; exact List.mem_append_right _ hx)
    rw [e, itemLegs_append]
    rfl
  have once₁ : (itemRights (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]))).Nodup :=
    inv.reading_rights_nodup c₁ w₁
  have rights : itemRights ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) = itemRights B₁ := by
    rw [rc, CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly]
    have hS : itemRights (st.seg (st.bbH₂ pl) ++ B₂) = [] := by rw [hSB, itemRights_map_inl]
    rw [itemRights_append] at hS
    simp only [itemRights_append, itemRights_map_inl, List.append_nil] at hS ⊢
    rw [List.append_eq_nil_iff] at hS
    rw [hS.1, hS.2]
    simp
  refine outerReading_insert (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) []
    (st.bbPieces₁ pl) st.outerMap)) (L := pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (L' := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)
    (fun m => inr_not_mem_map_inl _ m) (dat.frameD_pieces inv move) dat.piece ?_ ?_ ?_ ?_
  · intro Q₁ Q₂ h hQ e
    change st.pieces = [Q₁, Q₂] at h
    subst e
    have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rcases hQ with hQ | hQ <;> subst hQ <;> exact not_nodup_of_pair nfaces
  · intro Q hQ hne
    cases Q with
    | face L =>
        have hL : L ∈ facePieces st.pieces := mem_facePieces hQ
        have hL' : L ≠ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := fun e => hne (by rw [e])
        show (st.bbDeco pl Kt).pieceReading (Piece.replaceFace _ _ (Piece.face L)) = st.deco.reading L
        simp only [Piece.replaceFace, hL', ↓reduceIte]
        exact inv.bbReading_same (List.mem_append_right _ hL)
          (fun h => hL' (inv.face_eq (List.mem_append_right _ hL)
            (List.mem_append_right _ (mem_facePieces dat.piece)) h (by simp)))
          (fun h => dat.re₂_inner inv (List.mem_flatten.mpr ⟨L, hL, h⟩))
    | tree m t => rfl
  · rcases inv.pieces_shape with ⟨P, h, h₁, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
    · exact .inl ⟨P, h, h₁⟩
    · exact .inr ⟨P₁, P₂, h, h₁, h₂⟩
  · intro m hm
    change Sum.inr m ∈ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) at hm
    refine ⟨B₁ ++ (intervalLegs (st.bbI pl)).map Sum.inl, [], ?_, ?_, ?_⟩
    · rw [ra] at hm
      rcases List.mem_append.mp hm with h | h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact List.mem_append_left _ (List.mem_append_left _ h)
    · rw [List.append_nil]
      show afterMark (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])) m = _
      rw [ra]
      rw [ra] at hm once₁
      exact (afterMark_swap hm once₁).symm
    · show afterMark ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) m = _
      have hm' : Sum.inr m ∈ B₁ := by
        rw [ra] at hm
        rcases List.mem_append.mp hm with h | h
        · exact absurd h (inr_not_mem_map_inl _ _)
        · exact h
      have once' : (itemRights ((B₂ ++ (st.bbYg pl Kt).items) ++
          (B₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl)))).Nodup := by
        have e : (B₂ ++ (st.bbYg pl Kt).items) ++ (B₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl)) =
            (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) := by
          rw [rc]; simp only [List.append_assoc]
        rw [e, rights]
        rw [ra, itemRights_append, itemRights_map_inl, List.nil_append] at once₁
        exact once₁
      have e₂ : (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
          (B₂ ++ (st.bbYg pl Kt).items) ++ (B₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl)) := by
        rw [rc]; simp only [List.append_assoc]
      rw [e₂, ← afterMark_swap (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm')))
        once']
      rw [CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly, fresh.xg_legs, fresh.yg_legs inv dat.toBBCore]
      have e₃ : B₁ ++ (intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse)).map Sum.inl ++ st.seg (st.bbH₂ pl) ++
          (B₂ ++ (intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse).map Sum.inl) =
          B₁ ++ (intervalLegs (st.bbI pl)).map Sum.inl ++ (st.bbBlk₁ pl).map Sum.inl ++ [] := by
        rw [List.append_nil]
        have : st.seg (st.bbH₂ pl) ++ (B₂ ++ (intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse).map Sum.inl) =
            (st.bbU₁ pl).map Sum.inl ++ (intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse).map Sum.inl := by
          rw [← List.append_assoc, hSB]
        simp only [OState.bbBlk₁, List.map_append, List.append_assoc] at this ⊢
        rw [this]
      rw [e₃]

include inv dat move in
/-- **The regions after the move with the first opposite face outer** read the old regions and the two cups joining
the new legs: the absorbed face is a block of the outer content (`bb_region_absorb`). -/
theorem BBOut₁.region (fresh : BBFresh Kt st pl) {A B : List Item} (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl)
      (st.bbOuterMap₁ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₁ pl).map Sum.inl ++ B) :
    st.BBRegionCond pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) (st.bbOuterMap₁ pl (itemLegs A).length) := by
  intro κ ℓ ℓ' hℓ
  obtain ⟨-, rb, -⟩ := dat.readings inv move
  have notfresh : ∀ n ∈ st.legs, ℓ' n = ℓ n := fun n hn => hℓ n (fresh.fresh n hn)
  have hi : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])) =
      intervalLegs (st.bbJ pl) ++ st.bbU₁ pl := by
    rw [rb, itemLegs_append, itemLegs_append, itemLegs_map_inl, List.append_assoc]
    rfl
  have hW₂ := inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩))
  change ∀ n ∈ itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])), n ∈ st.legs at hW₂
  rw [hi] at hW₂
  have hrestW : ∀ w ∈ pl.restW, st.bbRe₁ pl ∉ w.ds ∧ st.bbRe₂ pl ∉ w.ds := by
    intro w hw
    have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
    refine ⟨fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩)
      (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, by simp⟩), fun h => ?_⟩
    have nd := inv.face_parts.1
    rw [dat.whites] at nd
    simp only [List.map_cons, List.flatten_cons] at nd
    exact (List.nodup_append.mp nd).2.2 _ (by simp) _
      (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, h⟩) rfl
  refine bb_region_absorb (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW
    (st.bbPieces₁ pl) (st.bbOuterMap₁ pl (itemLegs A).length))) pl.R₂ (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) pl.restW
    A B pl.zLx pl.zpx (st.bbU₁ pl) (intervalLegs (st.bbJ pl)) pl.zpy pl.zLy κ ℓ ℓ' dat.whites
    (dat.frameD_whites inv move) hi ho ho' rfl ?_
    (fun w hw => inv.bbReading_same (List.mem_append_left _ (List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩))
      (hrestW w hw).1 (hrestW w hw).2)
    (fun w hw n hn => notfresh n (inv.reading_legs (List.mem_append_left _
      (List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩)) n hn))
    (fun n hn => notfresh n ?_) (fresh.len_py.trans fresh.len_px.symm)
  · rw [dat.frameD_pieces inv move]
    show ((st.bbPieces₁ pl).map fun Q => pieceVal Kt Q κ ℓ').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod
    unfold OState.bbPieces₁
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun Q hQ => ?_
    cases Q with
    | face L =>
        simp only [Function.comp_apply, Piece.replaceFace]
        split_ifs <;> rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ' = t.val (Kt.strand false) (κ m) κ ℓ
        exact CTree.val_congr_legs t _ κ fun n hn => notfresh n (inv.piece_legs hQ n hn)
  · simp only [List.mem_append] at hn
    rcases hn with (h | h) | h
    · rw [← ho] at h
      exact inv.outer_legs n h
    · exact hW₂ n (List.mem_append_right _ h)
    · exact hW₂ n (List.mem_append_left _ h)

/-! ### The invariant with the first opposite face outer -/

include inv dat move in
/-- **The inner white faces after the move** are those of the cut: `W₂` is absorbed. -/
theorem BBOut₁.whites_eq {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) pl.restW ps om).whites.map (·.ds) =
      (st.whites.map (·.ds)).flatMap (move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
        (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces)) := by
  have a₂ : st.S.right pl.e₁ ∉ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := fun h =>
    move.2.2 ((dat.cyc₂ inv).1.sameCycle_of_mem h (List.mem_append_right _ (List.mem_singleton_self _)))
  have b₂ : st.S.right (facePerm st.S pl.e₁) ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have notOut : st.S.right (facePerm st.S pl.e₁) ∉ (facePieces st.pieces).flatten := dat.re₂_inner inv
  have hrest : ∀ L ∈ pl.restW.map (·.ds), move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
      (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces) L = [pullList (move.cut st.C).flag L] := by
    intro L hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
    rw [move.facesAfter_other st.C (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩)
        (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, List.mem_append_right _ (List.mem_singleton_self _)⟩))
      (fun h => by
        have nd := inv.face_parts.1
        rw [dat.whites] at nd
        simp only [List.map_cons, List.flatten_cons] at nd
        exact (List.nodup_append.mp nd).2.2 _ b₂ _ (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, h⟩)
          rfl)]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.whiteCycle _ hwds).1.ne_nil fun x hx =>
      dat.surv_restW inv move hw hx)]
  rw [dat.whites, List.map_cons, List.flatMap_cons, move.facesAfter_second st.C a₂ b₂, ite_eq_right notOut,
    List.nil_append, List.flatMap_congr hrest]
  simp only [OState.bbDataG, List.map_map]
  induction pl.restW with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The outer faces after the move** are those of the cut: the merged face in place of `W₁`. -/
theorem BBOut₁.outers_eq {ws : List (WRec D)} {om : List ℕ → ℂ} :
    facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).pieces = (facePieces st.pieces).flatMap
      (move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])
        (facePieces st.pieces)) := by
  have a₁ : st.S.right pl.e₁ ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_right _ (List.mem_singleton_self _)
  have notOut : st.S.right (facePerm st.S pl.e₁) ∉ (facePieces st.pieces).flatten := dat.re₂_inner inv
  have merged : move.mergedFace st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) =
      pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) := by
    unfold BigonAt.mergedFace
    rw [show st.S.right pl.e₁ = st.bbRe₁ pl from rfl, show st.S.right (facePerm st.S pl.e₁) = st.bbRe₂ pl from rfl,
      cutAt_last (fun h => (List.nodup_append.mp (dat.cyc₁ inv).1.nodup).2.2 _ h _ (List.mem_singleton_self _) rfl),
      cutAt_last (fun h => (List.nodup_append.mp (dat.cyc₂ inv).1.nodup).2.2 _ h _ (List.mem_singleton_self _) rfl)]
  have each : ∀ L ∈ facePieces st.pieces, move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
      (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces) L =
        [pullList (move.cut st.C).flag (if L = pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] then
          pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂ else L)] := by
    intro L hL
    by_cases hW : L = pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]
    · rw [hW, move.facesAfter_first st.C a₁, ite_eq_right notOut, ite_eq_left rfl, merged]
    · rw [ite_eq_right hW, move.facesAfter_other st.C
        (fun h => hW (inv.face_eq (List.mem_append_right _ hL) (List.mem_append_right _ (mem_facePieces dat.piece))
          h a₁))
        (fun h => notOut (List.mem_flatten.mpr ⟨L, hL, h⟩))]
      unfold nonemptyPull
      rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.outerCycle L hL).1.ne_nil fun x hx =>
        dat.surv_piece inv move hL hW hx)]
  rw [List.flatMap_congr each]
  show facePieces ((st.bbPieces₁ pl).map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_map_pullTo, OState.bbPieces₁, facePieces_replaceFace, List.map_map]
  induction facePieces st.pieces with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The records after the move with the first opposite face outer.** -/
theorem BBOut₁.bb_records {om : List ℕ → ℂ} : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).verts.map fun v => (v.root, v.ds))
    (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).blacks
    ((st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).whites.map (·.ds))
    (facePieces (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).pieces) := by
  rw [dat.bb_verts_eq inv move.bbCut, dat.bb_blacks_eq inv move (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
    (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces), dat.whites_eq inv move, dat.outers_eq inv move]
  exact move.recInv st.C inv.records (List.mem_append_right _ (mem_facePieces dat.piece))
    (List.mem_append_right _ (List.mem_singleton_self _))
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩)))
    (List.mem_append_right _ (List.mem_singleton_self _))

include inv dat move in
/-- **The merged face reads the marks of the outer face `W₁`**: the grafts and the content of `W₂` hold legs only. -/
theorem BBOut₁.rights_eq : itemRights ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
    itemRights (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])) := by
  obtain ⟨ra, rb, rc⟩ := dat.readings inv move
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  have allW₂ := inv.inner_reading_inl dat.memW₂
  change ∀ x ∈ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]), ∃ n, x = Sum.inl n at allW₂
  rw [rb] at allW₂
  have hS : itemRights (st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
      (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl))) = [] := by
    rw [eq_map_inl_of_legs (l := st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
      (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl))) fun x hx =>
        allW₂ x (by rw [List.append_assoc]; exact List.mem_append_right _ hx), itemRights_map_inl]
  simp only [itemRights_append, itemRights_map_inl, List.append_nil, List.append_eq_nil_iff] at hS
  rw [rc, ra, CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly]
  simp only [itemRights_append, itemRights_map_inl, hS, List.append_nil, List.nil_append, List.append_assoc]

include inv dat move in
/-- **The merged face reads the marks of the outer face `W₁`.** -/
theorem BBOut₁.marks_same (m : ℕ) : Sum.inr m ∈ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) ↔
    Sum.inr m ∈ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) := by
  rw [← mem_itemRights, ← mem_itemRights, dat.rights_eq inv move]

include inv dat move in
/-- The reading of an outer piece after the move, at the original addresses. -/
theorem BBOut₁.pieceReading {ws : List (WRec D)} {om : List ℕ → ℂ} {P : Piece D} (hP : P ∈ st.pieces) :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading
      ((P.replaceFace (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).pullTo
        (move.cut st.C).flag) =
      (st.bbDeco pl Kt).pieceReading (P.replaceFace (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
        (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) := by
  rw [OState.bbNextG, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
      simp only [Piece.replaceFace]
      split_ifs with h
      · simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
        rfl
      · simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP) h hx]
        rfl
  | tree m t => rfl

include inv dat move in
/-- **The outer pieces after the move read the two marks as before.** -/
theorem BBOut₁.pieces_shape {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (∃ P, (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading P₂ := by
  have hp : (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).pieces =
      (st.bbPieces₁ pl).map (Piece.pullTo (move.cut st.C).flag) := rfl
  have marks : ∀ P ∈ st.pieces, ∀ m, Sum.inr m ∈ st.deco.pieceReading P →
      Sum.inr m ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).deco.pieceReading
        ((P.replaceFace (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).pullTo
          (move.cut st.C).flag) := by
    intro P hP m hm
    rw [dat.pieceReading inv move hP]
    cases P with
    | face L =>
        simp only [Piece.replaceFace]
        split_ifs with h
        · subst h
          exact (dat.marks_same inv move m).mpr hm
        · show Sum.inr m ∈ (st.bbDeco pl Kt).reading L
          rw [inv.bbReading_same (List.mem_append_right _ (mem_facePieces hP))
            (fun h' => h (inv.face_eq (List.mem_append_right _ (mem_facePieces hP))
              (List.mem_append_right _ (mem_facePieces dat.piece)) h' (by simp)))
            (fun h' => dat.re₂_inner inv (List.mem_flatten.mpr ⟨L, mem_facePieces hP, h'⟩))]
          exact hm
    | tree m' t => exact hm
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    exact .inl ⟨_, by rw [hp, OState.bbPieces₁, h]; rfl, marks P hP _ h₁, marks P hP _ h₂⟩
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact .inr ⟨_, _, by rw [hp, OState.bbPieces₁, h]; rfl, marks P₁ hP₁ _ h₁, marks P₂ hP₂ _ h₂⟩

include inv dat move in
/-- **The outer darts after the move** are those of the cut. -/
theorem BBOut₁.outer_iff {ws : List (WRec D)} {om : List ℕ → ℂ} (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [BigonAt.outerOf_iff st.C move inv.records (List.mem_append_right _ (mem_facePieces dat.piece))
    (List.mem_append_right _ (List.mem_singleton_self _))
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩)))
    (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).pieces) e ↔ _
  rw [dat.outers_eq inv move]

include inv dat move in
/-- **The selector data after the move.** -/
theorem BBOut₁.sel {om : List ℕ → ℂ} :
    OpenSelectorData (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).S
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).C
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).OuterP
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).markedP := by
  have ho : (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).OuterP =
      (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (dat.outer_iff inv move e)
  have hm : (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).markedP =
      (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (dat.bb_marked_iff inv move (List.mem_append_right _ (mem_facePieces dat.piece))
      (List.mem_append_right _ (List.mem_singleton_self _))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₂, rfl⟩)))
      (List.mem_append_right _ (List.mem_singleton_self _)) e)
  rw [ho, hm]
  exact BigonAt.cut_data st.C move inv.sel

include move in
/-- **The outer reading after the move** with the first opposite face outer. -/
theorem BBOut₁.outerReading_next {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om).frame.outerReading =
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₁ pl) om)).outerReading :=
  (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat move in
/-- **The outer region after the move is plane**: the block of the absorbed face is a plane map inserted into the
old outer map. -/
theorem BBOut₁.outer_ok (fresh : BBFresh Kt st pl) {A B : List Item} (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl)
      (st.bbOuterMap₁ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₁ pl).map Sum.inl ++ B) :
    (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) (st.bbOuterMap₁ pl (itemLegs A).length)).OuterPlane
      Kt PM := by
  obtain ⟨-, rb, -⟩ := dat.readings inv move
  have hi : itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])) =
      intervalLegs (st.bbJ pl) ++ st.bbU₁ pl := by
    rw [rb, itemLegs_append, itemLegs_append, itemLegs_map_inl, List.append_assoc]
    rfl
  have hR := inv.region_mem _ dat.memW₂
  change PM.mem (st.legWord (itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])))) pl.R₂ at hR
  rw [hi] at hR
  have hR' : PM.mem ((intervalLegs (st.bbJ pl)).map st.ltr ++ (st.bbU₁ pl).map st.ltr) pl.R₂ := by
    simpa only [OState.legWord, List.map_append] using hR
  have blkMem := absorbMap_mem PM (A₁ := pl.zLx.map st.ltr) (A₂ := pl.zpx.reverse.map st.ltr) hR'
  have d₂ : WordNode.dualWord (pl.zpx.reverse.map st.ltr) = pl.zpy.map st.ltr := by
    rw [List.map_reverse, fresh.letters_px, fresh.letters_py, dualWord_eq_map_flip, List.map_reverse,
      List.reverse_reverse, List.map_map]
    simp [Function.comp_def, flipLetter, SymPlGH.Record.Direct.dualLetter]
  have d₁ : WordNode.dualWord (pl.zLx.map st.ltr) = pl.zLy.reverse.map st.ltr := by
    rw [List.map_reverse, fresh.letters_Lx, fresh.letters_Ly, dualWord_eq_map_flip]
  rw [d₂, d₁] at blkMem
  simp only [List.length_map, List.length_reverse] at blkMem
  refine OState.outerPlane_insert (st := st) (A := A) (B := B) (blk := st.bbBlk₁ pl)
    (by show ((st.bbPieces₁ pl).map (Piece.pullTo (move.cut st.C).flag)).length = _; simp [OState.bbPieces₁]) ho
    ((BBOut₁.outerReading_next move).trans ho') rfl ?_ rfl inv.outer_ok
  simpa only [OState.bbBlk₁, List.map_append, List.length_map, List.append_assoc] using blkMem

include inv dat move in
/-- **The invariant after a black bigon with the first opposite face outer** (Section 14). -/
theorem StateInv.bbOut₁ (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) {A B : List Item}
    (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl)
      (st.bbOuterMap₁ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₁ pl).map Sum.inl ++ B) :
    StateInv Kt letters decs PM
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) (st.bbOuterMap₁ pl (itemLegs A).length)) where
  records := dat.bb_records inv move (om := st.bbOuterMap₁ pl (itemLegs A).length)
  cname_inj := BBCore.bb_cname_inj inv
  cname_mark := BBCore.bb_cname_mark inv
  corners := dat.bb_corners inv move.bbCut
  items := dat.bb_items inv move.bbCut
  seg_items := dat.bb_seg_items inv
  tree_ok := dat.bb_tree_ok inv move.bbCut laws fresh
  leaves_nodup := dat.bb_leaves_nodup inv move.bbCut
  marks_left := dat.bb_marks_left inv move.bbCut
  fringe_ok := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf
  piece_ok := fun m t ht => inv.piece_ok m t (mem_tree_of_replaceFace (mem_pullTo_tree (move.cut st.C).flag ht))
  legs_nodup := fresh.legs_nodup inv
  legs_obj := dat.bb_legs_obj inv move.bbCut fresh (treePieces_replaceFace _ _ _)
  region_mem := by
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [OState.bbNext_reading]
    change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading
      ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)))) w₀.R
    have hwds : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w₀, dat.memRestW hw₀, rfl⟩
    rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw₀ hx,
      inv.bbReading_same (List.mem_append_left _ hwds)
        (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩)
          (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, List.mem_append_right _ (List.mem_singleton_self _)⟩))
        (fun h => by
          have nd := inv.face_parts.1
          rw [dat.whites] at nd
          simp only [List.map_cons, List.flatten_cons] at nd
          exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) _
            (List.mem_flatten.mpr ⟨w₀.ds, List.mem_map.mpr ⟨w₀, hw₀, rfl⟩, h⟩) rfl)]
    exact inv.region_mem _ (dat.memRestW hw₀)
  inner_marks := by
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [OState.bbNext_reading]
    change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading
        ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag) ∧
      Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)
    have hwds : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w₀, dat.memRestW hw₀, rfl⟩
    rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw₀ hx,
      inv.bbReading_same (List.mem_append_left _ hwds)
        (fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩)
          (List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, List.mem_append_right _ (List.mem_singleton_self _)⟩))
        (fun h => by
          have nd := inv.face_parts.1
          rw [dat.whites] at nd
          simp only [List.map_cons, List.flatten_cons] at nd
          exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) _
            (List.mem_flatten.mpr ⟨w₀.ds, List.mem_map.mpr ⟨w₀, hw₀, rfl⟩, h⟩) rfl)]
    exact inv.inner_marks _ (dat.memRestW hw₀)
  pieces_shape := dat.pieces_shape inv move
  outer_ok := dat.outer_ok inv move fresh ho ho'
  sel := dat.sel inv move

include move in
/-- **The marks are read once after the move** with the first opposite face outer: legs only are inserted. -/
theorem OState.MarksOnce.bbOut₁ (h : st.MarksOnce) {A B : List Item} {om : List ℕ → ℂ}
    (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om)).outerReading =
      A ++ (st.bbBlk₁ pl).map Sum.inl ++ B) :
    (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₁ pl) om).MarksOnce :=
  h.of_legs (x := []) (by rw [ho]; simp) ((BBOut₁.outerReading_next move).trans ho')

end Out₁


/-! ### The second opposite face outer -/

/-- **The data of a black bigon whose second opposite face is outer**: the core data, `W₁` first among the inner
white faces listed to end at `re₁`, and `W₂` an outer face listed to end at `re₂`. -/
structure BBOut₂ (st : OState D) (pl : BBPlan D) : Prop extends BBCore st pl where
  whites : st.whites = ⟨pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], pl.R₁⟩ :: pl.restW
  piece : Piece.face (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) ∈ st.pieces

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- The pieces after the move, the second opposite face replaced by the merged face. -/
def bbPieces₂ : List (Piece D) :=
  st.pieces.map (Piece.replaceFace (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))

/-- **The legs inserted into the outer reading** when the second opposite face is outer. -/
def bbBlk₂ : List ℕ :=
  pl.zpy ++ pl.zLy.reverse ++ st.bbA₁ pl ++ intervalLegs (st.bbI pl) ++ pl.zLx ++ pl.zpx.reverse

/-- **The outer map after the move**, the block of the absorbed face inserted after `p` legs. -/
def bbOuterMap₂ (p : ℕ) : List ℕ → ℂ :=
  SymPlGH.Decision.Even.PlaneMaps.insertF p (st.bbBlk₂ pl).length st.outerMap
    (absorbMap pl.R₁ pl.zpy.length pl.zLy.length (st.bbA₁ pl).length (intervalLegs (st.bbI pl)).length)

end OState

section Out₂

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBOut₂ st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include dat in
/-- In the second output of the black-black move, the first white face record is a white face. -/
theorem BBOut₂.memW₁ : (⟨pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], pl.R₁⟩ : WRec D) ∈ st.whites := by
  rw [dat.whites]; exact List.mem_cons_self

include dat in
/-- In the second output of the black-black move, every remaining white face record is a white
    face. -/
theorem BBOut₂.memRestW {w : WRec D} (hw : w ∈ pl.restW) : w ∈ st.whites := by
  rw [dat.whites]; exact List.mem_cons_of_mem _ hw

include inv dat in
/-- In the second output of the black-black move, the first white face is a white face cycle. -/
theorem BBOut₂.cyc₁ : IsCycleList (facePerm st.S) (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) ∧
    ∀ x ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], st.C.faceColour x = false :=
  inv.records.whiteCycle _ (List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩)

include inv dat in
/-- In the second output of the black-black move, the second white face is a white face cycle. -/
theorem BBOut₂.cyc₂ : IsCycleList (facePerm st.S) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) ∧
    ∀ x ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], st.C.faceColour x = false :=
  inv.records.outerCycle _ (mem_facePieces dat.piece)

include inv dat in
/-- The far end of the first bigon edge lies on no outer face. -/
theorem BBOut₂.re₁_inner : st.bbRe₁ pl ∉ (facePieces st.pieces).flatten :=
  inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩,
    List.mem_append_right _ (List.mem_singleton_self _)⟩)

include dat in
/-- The far end of the second bigon edge lies on an outer face. -/
theorem BBOut₂.re₂_outer : st.bbRe₂ pl ∈ (facePieces st.pieces).flatten :=
  List.mem_flatten.mpr ⟨_, mem_facePieces dat.piece, List.mem_append_right _ (List.mem_singleton_self _)⟩

include inv dat move in
/-- **The darts of the merged face survive.** -/
theorem BBOut₂.surv_merged {x : D} (hx : x ∈ pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) :
    ∃ e, (move.cut st.C).flag e = x := by
  obtain ⟨c₁, w₁⟩ := dat.cyc₁ inv
  obtain ⟨c₂, w₂⟩ := dat.cyc₂ inv
  rcases List.mem_append.mp hx with h | h
  · have hW : x ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_left _ h
    obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (w₁ x hW)
    exact BBCore.surv_of move.bbCut n₁ n₂
      (fun e => (List.nodup_append.mp c₁.nodup).2.2 x h _ (List.mem_singleton_self _) e)
      (fun e => move.2.2 (c₁.sameCycle_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
        (show st.bbRe₂ pl ∈ _ from e ▸ hW)))
  · have hW : x ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := List.mem_append_left _ h
    obtain ⟨n₁, n₂⟩ := dat.not_bigon inv (w₂ x hW)
    exact BBCore.surv_of move.bbCut n₁ n₂
      (fun e => move.2.2 (c₂.sameCycle_of_mem (show st.bbRe₁ pl ∈ _ from e ▸ hW)
        (List.mem_append_right _ (List.mem_singleton_self _))))
      (fun e => (List.nodup_append.mp c₂.nodup).2.2 x h _ (List.mem_singleton_self _) e)

include inv dat move in
/-- The darts of the other inner white faces survive. -/
theorem BBOut₂.surv_restW {w : WRec D} (hw : w ∈ pl.restW) {x : D} (hx : x ∈ w.ds) :
    ∃ e, (move.cut st.C).flag e = x := by
  have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.whiteCycle _ hwds).2 x hx)
  refine BBCore.surv_of move.bbCut n₁ n₂ (fun e => ?_) (fun e => ?_)
  · have nd := inv.face_parts.1
    rw [dat.whites] at nd
    simp only [List.map_cons, List.flatten_cons] at nd
    exact (List.nodup_append.mp nd).2.2 x (by rw [e]; simp) x
      (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hx⟩) rfl
  · exact inv.face_parts.2.2.2 x (List.mem_flatten.mpr ⟨_, hwds, hx⟩) (e ▸ dat.re₂_outer)

include inv dat move in
/-- The darts of the other outer faces survive. -/
theorem BBOut₂.surv_piece {L : List D} (hL : L ∈ facePieces st.pieces)
    (hne : L ≠ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) {x : D} (hx : x ∈ L) : ∃ e, (move.cut st.C).flag e = x := by
  obtain ⟨n₁, n₂⟩ := dat.not_bigon inv ((inv.records.outerCycle _ hL).2 x hx)
  refine BBCore.surv_of move.bbCut n₁ n₂ (fun e => dat.re₁_inner inv ?_) (fun e => hne ?_)
  · exact List.mem_flatten.mpr ⟨L, hL, e ▸ hx⟩
  · exact inv.face_eq (List.mem_append_right _ hL) (List.mem_append_right _ (mem_facePieces dat.piece)) hx
      (by rw [e]; simp)

include inv dat move in
/-- The white faces of the framed state of the second output are the remaining white faces. -/
theorem BBOut₂.frameD_whites {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW ps om)).whites = pl.restW := by
  show ((pl.restW.map fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _)).map
    fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id pl.restW]
  refine List.map_congr_left fun w hw => ?_
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw hx]

include inv dat move in
/-- The pieces of the framed state of the second output are the second output pieces. -/
theorem BBOut₂.frameD_pieces {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om)).pieces =
      st.bbPieces₂ pl := by
  show ((st.bbPieces₂ pl).map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.bbPieces₂ pl)]
  refine List.map_congr_left fun P hP => ?_
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  cases P₀ with
  | face L =>
      simp only [Piece.replaceFace]
      split_ifs with h
      · simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
      · simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP₀) h hx]
  | tree m t => rfl


include inv dat move in
/-- **The readings of the absorbed face `W₁`, the outer face `W₂` and the merged face**, item by item. -/
theorem BBOut₂.readings :
    st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) = (intervalLegs (st.bbI pl)).map Sum.inl ++
      (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
        st.seg pl.e₁) ∧
    st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = (intervalLegs (st.bbJ pl)).map Sum.inl ++
      st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
        (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ∧
    (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
      (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ++
        (st.bbYg pl Kt).items ++
        (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
          st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) :=
  dat.reading_itemsG inv move (dat.cyc₁ inv).1 (dat.cyc₂ inv).1

include inv dat move in
/-- **The outer reading after the move** is the outer reading with the block of the absorbed face inserted after the
legs of the interval `J`. -/
theorem BBOut₂.outer_split (fresh : BBFresh Kt st pl) :
    ∃ A B, st.frame.outerReading = A ++ B ∧ ∀ (ws : List (WRec D)) (om : List ℕ → ℂ),
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om)).outerReading =
        A ++ (st.bbBlk₂ pl).map Sum.inl ++ B := by
  suffices h : ∃ A B, st.frame.outerReading = A ++ B ∧
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) [] (st.bbPieces₂ pl) st.outerMap)).outerReading =
        A ++ (st.bbBlk₂ pl).map Sum.inl ++ B by
    obtain ⟨A, B, h₁, h₂⟩ := h
    exact ⟨A, B, h₁, fun ws om => (Frame.outerReading_congr rfl rfl).trans h₂⟩
  obtain ⟨ra, rb, rc⟩ := dat.readings inv move
  obtain ⟨c₂, w₂⟩ := dat.cyc₂ inv
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  have allW₁ := inv.inner_reading_inl dat.memW₁
  change ∀ x ∈ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]), ∃ n, x = Sum.inl n at allW₁
  rw [ra] at allW₁
  set B₁ := st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++
    (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++ st.seg pl.e₁ with hB₁
  set B₂ := st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++
    st.seg (st.bbE₂ pl) with hB₂
  have hB₁m : B₁ = (st.bbA₁ pl).map Sum.inl :=
    eq_map_inl_of_legs fun x hx => allW₁ x (List.mem_append_right _ hx)
  have once₂ : (itemRights (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]))).Nodup :=
    inv.reading_rights_nodup c₂ w₂
  have rightsPerm : (itemRights ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))).Perm
      (itemRights (st.seg (st.bbH₂ pl) ++ B₂)) := by
    rw [rc, CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly, hB₁m]
    simp only [itemRights_append, itemRights_map_inl, List.append_nil]
    exact List.perm_append_comm
  refine outerReading_insert (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) []
    (st.bbPieces₂ pl) st.outerMap)) (L := pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (L' := pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)
    (fun m => inr_not_mem_map_inl _ m) (dat.frameD_pieces inv move) dat.piece ?_ ?_ ?_ ?_
  · intro Q₁ Q₂ h hQ e
    change st.pieces = [Q₁, Q₂] at h
    subst e
    have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rcases hQ with hQ | hQ <;> subst hQ <;> exact not_nodup_of_pair nfaces
  · intro Q hQ hne
    cases Q with
    | face L =>
        have hL : L ∈ facePieces st.pieces := mem_facePieces hQ
        have hL' : L ≠ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := fun e => hne (by rw [e])
        show (st.bbDeco pl Kt).pieceReading (Piece.replaceFace _ _ (Piece.face L)) = st.deco.reading L
        simp only [Piece.replaceFace, hL', ↓reduceIte]
        exact inv.bbReading_same (List.mem_append_right _ hL)
          (fun h => dat.re₁_inner inv (List.mem_flatten.mpr ⟨L, hL, h⟩))
          (fun h => hL' (inv.face_eq (List.mem_append_right _ hL)
            (List.mem_append_right _ (mem_facePieces dat.piece)) h (by simp)))
    | tree m t => rfl
  · rcases inv.pieces_shape with ⟨P, h, h₁, -⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
    · exact .inl ⟨P, h, h₁⟩
    · exact .inr ⟨P₁, P₂, h, h₁, h₂⟩
  · intro m hm
    change Sum.inr m ∈ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) at hm
    have hm' : Sum.inr m ∈ st.seg (st.bbH₂ pl) ++ B₂ := by
      rw [rb] at hm
      rcases List.mem_append.mp (show Sum.inr m ∈ (intervalLegs (st.bbJ pl)).map Sum.inl ++
          (st.seg (st.bbH₂ pl) ++ B₂) by simpa only [List.append_assoc] using hm) with h | h
      · exact absurd h (inr_not_mem_map_inl _ _)
      · exact h
    refine ⟨st.seg (st.bbH₂ pl) ++ B₂ ++ (intervalLegs (st.bbJ pl)).map Sum.inl, [], ?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ hm')
    · rw [List.append_nil]
      show afterMark (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])) m = _
      have e : st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) =
          (intervalLegs (st.bbJ pl)).map Sum.inl ++ (st.seg (st.bbH₂ pl) ++ B₂) := by
        rw [rb]; simp only [List.append_assoc]
      rw [e]
      rw [e] at once₂
      exact (afterMark_swap (List.mem_append_right _ hm') once₂).symm
    · show afterMark ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) m = _
      have e₂ : (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
          (B₂ ++ (st.bbYg pl Kt).items ++ B₁ ++ (st.bbXg pl Kt).items) ++ st.seg (st.bbH₂ pl) := by
        rw [rc]
      have once' : (itemRights ((B₂ ++ (st.bbYg pl Kt).items ++ B₁ ++ (st.bbXg pl Kt).items) ++
          st.seg (st.bbH₂ pl))).Nodup := by
        rw [← e₂]
        have e₀ : st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) =
            (intervalLegs (st.bbJ pl)).map Sum.inl ++ (st.seg (st.bbH₂ pl) ++ B₂) := by
          rw [rb]; simp only [List.append_assoc]
        rw [e₀, itemRights_append, itemRights_map_inl, List.nil_append] at once₂
        exact rightsPerm.nodup_iff.mpr once₂
      have hmR : Sum.inr m ∈ (B₂ ++ (st.bbYg pl Kt).items ++ B₁ ++ (st.bbXg pl Kt).items) ++
          st.seg (st.bbH₂ pl) := by
        rcases List.mem_append.mp hm' with h | h
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      rw [e₂, ← afterMark_swap hmR once', CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly, fresh.xg_legs,
        fresh.yg_legs inv dat.toBBCore, hB₁m]
      simp only [OState.bbBlk₂, List.map_append, List.append_assoc, List.append_nil]

include inv dat in
/-- The far ends of the bigon edges lie on no other inner white face. -/
theorem BBOut₂.restW_apart {w : WRec D} (hw : w ∈ pl.restW) : st.bbRe₁ pl ∉ w.ds ∧ st.bbRe₂ pl ∉ w.ds := by
  have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
  refine ⟨fun h => ?_, fun h => inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, hwds, h⟩) (dat.re₂_outer)⟩
  have nd := inv.face_parts.1
  rw [dat.whites] at nd
  simp only [List.map_cons, List.flatten_cons] at nd
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) _
    (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, h⟩) rfl

include inv dat move in
/-- **The regions after the move with the second opposite face outer** read the old regions and the two cups joining
the new legs: the absorbed face `W₁` is a block of the outer content (`bb_region_absorb` with the cup legs `zpy`,
`zLy`, `zLx`, `zpx`). -/
theorem BBOut₂.region (fresh : BBFresh Kt st pl) {A B : List Item} (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl)
      (st.bbOuterMap₂ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₂ pl).map Sum.inl ++ B) :
    st.BBRegionCond pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) (st.bbOuterMap₂ pl (itemLegs A).length) := by
  intro κ ℓ ℓ' hℓ
  obtain ⟨ra, -, -⟩ := dat.readings inv move
  have notfresh : ∀ n ∈ st.legs, ℓ' n = ℓ n := fun n hn => hℓ n (fresh.fresh n hn)
  have hi : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])) =
      intervalLegs (st.bbI pl) ++ st.bbA₁ pl := by
    rw [ra, itemLegs_append, itemLegs_map_inl]
    rfl
  have hW₁ := inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩))
  change ∀ n ∈ itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])), n ∈ st.legs at hW₁
  rw [hi] at hW₁
  refine (bb_region_absorb (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW
    (st.bbPieces₂ pl) (st.bbOuterMap₂ pl (itemLegs A).length))) pl.R₁ (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) pl.restW
    A B pl.zpy pl.zLy (st.bbA₁ pl) (intervalLegs (st.bbI pl)) pl.zLx pl.zpx κ ℓ ℓ' dat.whites
    (dat.frameD_whites inv move) hi ho ho' rfl ?_
    (fun w hw => inv.bbReading_same (List.mem_append_left _ (List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩))
      (dat.restW_apart inv hw).1 (dat.restW_apart inv hw).2)
    (fun w hw n hn => notfresh n (inv.reading_legs (List.mem_append_left _
      (List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩)) n hn))
    (fun n hn => notfresh n ?_) (fresh.len_Lx.trans fresh.len_Ly.symm)).trans ?_
  · rw [dat.frameD_pieces inv move]
    show ((st.bbPieces₂ pl).map fun Q => pieceVal Kt Q κ ℓ').prod = (st.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod
    unfold OState.bbPieces₂
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun Q hQ => ?_
    cases Q with
    | face L =>
        simp only [Function.comp_apply, Piece.replaceFace]
        split_ifs <;> rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ' = t.val (Kt.strand false) (κ m) κ ℓ
        exact CTree.val_congr_legs t _ κ fun n hn => notfresh n (inv.piece_legs hQ n hn)
  · simp only [List.mem_append] at hn
    rcases hn with (h | h) | h
    · rw [← ho] at h
      exact inv.outer_legs n h
    · exact hW₁ n (List.mem_append_right _ h)
    · exact hW₁ n (List.mem_append_left _ h)
  · rw [joinVal_comm pl.zLy, joinVal_comm pl.zpy, mul_comm (joinVal pl.zLx pl.zLy ℓ')]

/-! ### The invariant with the second opposite face outer -/

include inv dat move in
/-- **The inner white faces after the move** are those of the cut: `W₁` is absorbed. -/
theorem BBOut₂.whites_eq {ps : List (Piece D)} {om : List ℕ → ℂ} :
    (st.bbDataG pl Kt (move.cut st.C) pl.restW ps om).whites.map (·.ds) =
      (st.whites.map (·.ds)).flatMap (move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
        (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces)) := by
  have a₁ : st.S.right pl.e₁ ∈ pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl] := List.mem_append_right _ (List.mem_singleton_self _)
  have isOut : st.S.right (facePerm st.S pl.e₁) ∈ (facePieces st.pieces).flatten := dat.re₂_outer
  have hrest : ∀ L ∈ pl.restW.map (·.ds), move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
      (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces) L = [pullList (move.cut st.C).flag L] := by
    intro L hL
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    have hwds : w.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w, dat.memRestW hw, rfl⟩
    rw [move.facesAfter_other st.C (dat.restW_apart inv hw).1 (dat.restW_apart inv hw).2]
    unfold nonemptyPull
    rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.whiteCycle _ hwds).1.ne_nil fun x hx =>
      dat.surv_restW inv move hw hx)]
  rw [dat.whites, List.map_cons, List.flatMap_cons, move.facesAfter_first st.C a₁, ite_eq_left isOut,
    List.nil_append, List.flatMap_congr hrest]
  simp only [OState.bbDataG, List.map_map]
  induction pl.restW with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The outer faces after the move** are those of the cut: the merged face in place of `W₂`. -/
theorem BBOut₂.outers_eq {ws : List (WRec D)} {om : List ℕ → ℂ} :
    facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).pieces = (facePieces st.pieces).flatMap
      (move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])
        (facePieces st.pieces)) := by
  have a₂ : st.S.right pl.e₁ ∉ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] := fun h =>
    move.2.2 ((dat.cyc₂ inv).1.sameCycle_of_mem h (List.mem_append_right _ (List.mem_singleton_self _)))
  have b₂ : st.S.right (facePerm st.S pl.e₁) ∈ pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have isOut : st.S.right (facePerm st.S pl.e₁) ∈ (facePieces st.pieces).flatten := dat.re₂_outer
  have merged : move.mergedFace st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) =
      pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) := by
    unfold BigonAt.mergedFace
    rw [show st.S.right pl.e₁ = st.bbRe₁ pl from rfl, show st.S.right (facePerm st.S pl.e₁) = st.bbRe₂ pl from rfl,
      cutAt_last (fun h => (List.nodup_append.mp (dat.cyc₁ inv).1.nodup).2.2 _ h _ (List.mem_singleton_self _) rfl),
      cutAt_last (fun h => (List.nodup_append.mp (dat.cyc₂ inv).1.nodup).2.2 _ h _ (List.mem_singleton_self _) rfl)]
  have each : ∀ L ∈ facePieces st.pieces, move.facesAfter st.C (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
      (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces) L =
        [pullList (move.cut st.C).flag (if L = pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl] then
          pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂ else L)] := by
    intro L hL
    have na : st.S.right pl.e₁ ∉ L := fun h => dat.re₁_inner inv (List.mem_flatten.mpr ⟨L, hL, h⟩)
    by_cases hW : L = pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]
    · rw [hW, move.facesAfter_second st.C a₂ b₂, ite_eq_left isOut, ite_eq_left rfl, merged]
    · rw [ite_eq_right hW, move.facesAfter_other st.C na
        (fun h => hW (inv.face_eq (List.mem_append_right _ hL) (List.mem_append_right _ (mem_facePieces dat.piece))
          h b₂))]
      unfold nonemptyPull
      rw [ite_eq_right (pullList_ne_nil_of_all _ (inv.records.outerCycle L hL).1.ne_nil fun x hx =>
        dat.surv_piece inv move hL hW hx)]
  rw [List.flatMap_congr each]
  show facePieces ((st.bbPieces₂ pl).map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_map_pullTo, OState.bbPieces₂, facePieces_replaceFace, List.map_map]
  induction facePieces st.pieces with
  | nil => rfl
  | cons L Ls ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih, Function.comp_apply]

include inv dat move in
/-- **The records after the move with the second opposite face outer.** -/
theorem BBOut₂.bb_records {om : List ℕ → ℂ} : RecInv (move.cut st.C).map (move.cut st.C).colouring
    ((st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).verts.map fun v => (v.root, v.ds))
    (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).blacks
    ((st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).whites.map (·.ds))
    (facePieces (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).pieces) := by
  rw [dat.bb_verts_eq inv move.bbCut, dat.bb_blacks_eq inv move (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])
    (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (facePieces st.pieces), dat.whites_eq inv move, dat.outers_eq inv move]
  exact move.recInv st.C inv.records
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩)))
    (List.mem_append_right _ (List.mem_singleton_self _))
    (List.mem_append_right _ (mem_facePieces dat.piece))
    (List.mem_append_right _ (List.mem_singleton_self _))

include inv dat move in
/-- **The merged face reads the marks of the outer face `W₂`**, in another order: the grafts and the content of `W₁`
hold legs only. -/
theorem BBOut₂.rights_perm : (itemRights ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))).Perm
    (itemRights (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]))) := by
  obtain ⟨ra, rb, rc⟩ := dat.readings inv move
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  have allW₁ := inv.inner_reading_inl dat.memW₁
  change ∀ x ∈ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]), ∃ n, x = Sum.inl n at allW₁
  rw [ra] at allW₁
  have hB₁ := eq_map_inl_of_legs (l := st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++
    (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++ st.seg pl.e₁) fun x hx =>
      allW₁ x (List.mem_append_right _ hx)
  rw [rc, rb, CTree.items_eq_of_leaves lx, CTree.items_eq_of_leaves ly, hB₁]
  simp only [itemRights_append, itemRights_map_inl, List.append_nil, List.nil_append]
  exact List.perm_append_comm

include inv dat move in
/-- **The merged face reads the marks of the outer face `W₂`.** -/
theorem BBOut₂.marks_same (m : ℕ) : Sum.inr m ∈ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) ↔
    Sum.inr m ∈ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) := by
  rw [← mem_itemRights, ← mem_itemRights]
  exact (dat.rights_perm inv move).mem_iff

include inv dat move in
/-- The reading of an outer piece after the move, at the original addresses. -/
theorem BBOut₂.pieceReading {ws : List (WRec D)} {om : List ℕ → ℂ} {P : Piece D} (hP : P ∈ st.pieces) :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading
      ((P.replaceFace (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).pullTo
        (move.cut st.C).flag) =
      (st.bbDeco pl Kt).pieceReading (P.replaceFace (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])
        (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) := by
  rw [OState.bbNextG, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
      simp only [Piece.replaceFace]
      split_ifs with h
      · simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
        rfl
      · simp only [Piece.pullTo, Piece.map]
        rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP) h hx]
        rfl
  | tree m t => rfl

include inv dat move in
/-- **The outer pieces after the move read the two marks as before.** -/
theorem BBOut₂.pieces_shape {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (∃ P, (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).pieces = [P] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading P₂ := by
  have hp : (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).pieces =
      (st.bbPieces₂ pl).map (Piece.pullTo (move.cut st.C).flag) := rfl
  have marks : ∀ P ∈ st.pieces, ∀ m, Sum.inr m ∈ st.deco.pieceReading P →
      Sum.inr m ∈ (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).deco.pieceReading
        ((P.replaceFace (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).pullTo
          (move.cut st.C).flag) := by
    intro P hP m hm
    rw [dat.pieceReading inv move hP]
    cases P with
    | face L =>
        simp only [Piece.replaceFace]
        split_ifs with h
        · subst h
          exact (dat.marks_same inv move m).mpr hm
        · show Sum.inr m ∈ (st.bbDeco pl Kt).reading L
          rw [inv.bbReading_same (List.mem_append_right _ (mem_facePieces hP))
            (fun h' => dat.re₁_inner inv (List.mem_flatten.mpr ⟨L, mem_facePieces hP, h'⟩))
            (fun h' => h (inv.face_eq (List.mem_append_right _ (mem_facePieces hP))
              (List.mem_append_right _ (mem_facePieces dat.piece)) h' (by simp)))]
          exact hm
    | tree m' t => exact hm
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    exact .inl ⟨_, by rw [hp, OState.bbPieces₂, h]; rfl, marks P hP _ h₁, marks P hP _ h₂⟩
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact .inr ⟨_, _, by rw [hp, OState.bbPieces₂, h]; rfl, marks P₁ hP₁ _ h₁, marks P₂ hP₂ _ h₂⟩

include inv dat move in
/-- **The outer darts after the move** are those of the cut. -/
theorem BBOut₂.outer_iff {ws : List (WRec D)} {om : List ℕ → ℂ} (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [BigonAt.outerOf_iff st.C move inv.records
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩)))
    (List.mem_append_right _ (List.mem_singleton_self _))
    (List.mem_append_right _ (mem_facePieces dat.piece))
    (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).pieces) e ↔ _
  rw [dat.outers_eq inv move]

include inv dat move in
/-- **The selector data after the move.** -/
theorem BBOut₂.sel {om : List ℕ → ℂ} :
    OpenSelectorData (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).S
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).C
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).OuterP
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).markedP := by
  have ho : (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).OuterP =
      (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (dat.outer_iff inv move e)
  have hm : (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).markedP =
      (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (dat.bb_marked_iff inv move
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, dat.memW₁, rfl⟩)))
      (List.mem_append_right _ (List.mem_singleton_self _))
      (List.mem_append_right _ (mem_facePieces dat.piece))
      (List.mem_append_right _ (List.mem_singleton_self _)) e)
  rw [ho, hm]
  exact BigonAt.cut_data st.C move inv.sel

include move in
/-- **The outer reading after the move** with the second opposite face outer. -/
theorem BBOut₂.outerReading_next {ws : List (WRec D)} {om : List ℕ → ℂ} :
    (st.bbNextG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om).frame.outerReading =
      (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) ws (st.bbPieces₂ pl) om)).outerReading :=
  (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat move in
/-- **The outer region after the move is plane**: the block of the absorbed face is a plane map inserted into the
old outer map. -/
theorem BBOut₂.outer_ok (fresh : BBFresh Kt st pl) {A B : List Item} (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl)
      (st.bbOuterMap₂ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₂ pl).map Sum.inl ++ B) :
    (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) (st.bbOuterMap₂ pl (itemLegs A).length)).OuterPlane
      Kt PM := by
  obtain ⟨ra, -, -⟩ := dat.readings inv move
  have hi : itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])) =
      intervalLegs (st.bbI pl) ++ st.bbA₁ pl := by
    rw [ra, itemLegs_append, itemLegs_map_inl]
    rfl
  have hR := inv.region_mem _ dat.memW₁
  change PM.mem (st.legWord (itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])))) pl.R₁ at hR
  rw [hi] at hR
  have hR' : PM.mem ((intervalLegs (st.bbI pl)).map st.ltr ++ (st.bbA₁ pl).map st.ltr) pl.R₁ := by
    simpa only [OState.legWord, List.map_append] using hR
  have blkMem := absorbMap_mem PM (A₁ := pl.zpy.map st.ltr) (A₂ := pl.zLy.reverse.map st.ltr) hR'
  have d₂ : WordNode.dualWord (pl.zLy.reverse.map st.ltr) = pl.zLx.map st.ltr := by
    rw [List.map_reverse, fresh.letters_Ly, fresh.letters_Lx, dualWord_eq_map_flip, List.map_reverse,
      List.reverse_reverse, List.map_map]
    simp [Function.comp_def, flipLetter, SymPlGH.Record.Direct.dualLetter]
  have d₁ : WordNode.dualWord (pl.zpy.map st.ltr) = pl.zpx.reverse.map st.ltr := by
    rw [fresh.letters_py, List.map_reverse, fresh.letters_px, dualWord_eq_map_flip]
  rw [d₂, d₁] at blkMem
  simp only [List.length_map, List.length_reverse] at blkMem
  refine OState.outerPlane_insert (st := st) (A := A) (B := B) (blk := st.bbBlk₂ pl)
    (by show ((st.bbPieces₂ pl).map (Piece.pullTo (move.cut st.C).flag)).length = _; simp [OState.bbPieces₂]) ho
    ((BBOut₂.outerReading_next move).trans ho') rfl ?_ rfl inv.outer_ok
  simpa only [OState.bbBlk₂, List.map_append, List.length_map, List.append_assoc] using blkMem

include inv dat move in
/-- **The invariant after a black bigon with the second opposite face outer** (Section 14). -/
theorem StateInv.bbOut₂ (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) {A B : List Item}
    (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl)
      (st.bbOuterMap₂ pl (itemLegs A).length))).outerReading = A ++ (st.bbBlk₂ pl).map Sum.inl ++ B) :
    StateInv Kt letters decs PM
      (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) (st.bbOuterMap₂ pl (itemLegs A).length)) where
  records := dat.bb_records inv move (om := st.bbOuterMap₂ pl (itemLegs A).length)
  cname_inj := BBCore.bb_cname_inj inv
  cname_mark := BBCore.bb_cname_mark inv
  corners := dat.bb_corners inv move.bbCut
  items := dat.bb_items inv move.bbCut
  seg_items := dat.bb_seg_items inv
  tree_ok := dat.bb_tree_ok inv move.bbCut laws fresh
  leaves_nodup := dat.bb_leaves_nodup inv move.bbCut
  marks_left := dat.bb_marks_left inv move.bbCut
  fringe_ok := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf
  piece_ok := fun m t ht => inv.piece_ok m t (mem_tree_of_replaceFace (mem_pullTo_tree (move.cut st.C).flag ht))
  legs_nodup := fresh.legs_nodup inv
  legs_obj := dat.bb_legs_obj inv move.bbCut fresh (treePieces_replaceFace _ _ _)
  region_mem := by
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [OState.bbNext_reading]
    change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading
      ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)))) w₀.R
    have hwds : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w₀, dat.memRestW hw₀, rfl⟩
    rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw₀ hx,
      inv.bbReading_same (List.mem_append_left _ hwds) (dat.restW_apart inv hw₀).1 (dat.restW_apart inv hw₀).2]
    exact inv.region_mem _ (dat.memRestW hw₀)
  inner_marks := by
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [OState.bbNext_reading]
    change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading
        ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag) ∧
      Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)
    have hwds : w₀.ds ∈ st.whites.map (·.ds) := List.mem_map.mpr ⟨w₀, dat.memRestW hw₀, rfl⟩
    rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move hw₀ hx,
      inv.bbReading_same (List.mem_append_left _ hwds) (dat.restW_apart inv hw₀).1 (dat.restW_apart inv hw₀).2]
    exact inv.inner_marks _ (dat.memRestW hw₀)
  pieces_shape := dat.pieces_shape inv move
  outer_ok := dat.outer_ok inv move fresh ho ho'
  sel := dat.sel inv move

include move in
/-- **The marks are read once after the move** with the second opposite face outer: legs only are inserted. -/
theorem OState.MarksOnce.bbOut₂ (h : st.MarksOnce) {A B : List Item} {om : List ℕ → ℂ}
    (ho : st.frame.outerReading = A ++ B)
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om)).outerReading =
      A ++ (st.bbBlk₂ pl).map Sum.inl ++ B) :
    (st.bbNextG pl Kt (move.cut st.C) pl.restW (st.bbPieces₂ pl) om).MarksOnce :=
  h.of_legs (x := []) (by rw [ho]; simp) ((BBOut₂.outerReading_next move).trans ho')

end Out₂

end SymPlGH.Decision.Even.Open
