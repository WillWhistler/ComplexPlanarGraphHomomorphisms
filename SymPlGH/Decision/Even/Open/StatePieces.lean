module

public import SymPlGH.Decision.Even.Open.StateReroot

/-!
# The marks in the readings of the white faces, and outer pieces listed from another dart

Section 14 (a mark stays a leg of the root COPY of its vertex) and Theorem 42.1: the
leaves of the root trees are distinct, and every white corner read by a white face is a corner of one root tree, so a
white face reads every leaf name at most once (`StateInv.reading_rights_nodup`). The outer region is read from its
marks (`afterMark`); a reading cut into two blocks and read in the other order is read from a mark it holds once in the
same way (`afterMark_swap`). Hence an outer face piece may be listed from any dart without changing the outer reading
(`OState.value_rotatePiece`, `StateInv.rotatePiece`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

/-- The names of the leaves read in a contour. -/
def itemRights (l : List Item) : List ℕ := l.filterMap Sum.getRight?

/-- The leaves of a concatenation of items are the concatenation of the leaves. -/
theorem itemRights_append (A B : List Item) : itemRights (A ++ B) = itemRights A ++ itemRights B := by
  simp [itemRights, List.filterMap_append]

/-- A list of leg items has no leaves. -/
theorem itemRights_map_inl (a : List ℕ) : itemRights (a.map Sum.inl) = [] := filterMap_getRight_map_inl a

/-- `m` is a leaf of an item list exactly when the leaf item `m` lies in it. -/
theorem mem_itemRights {l : List Item} {m : ℕ} : m ∈ itemRights l ↔ Sum.inr m ∈ l := by
  simp only [itemRights, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl n => simp at h
    | inr n =>
      simp only [Sum.getRight?_inr, Option.some.injEq] at h
      rw [← h]
      exact hx
  · intro h
    exact ⟨_, h, rfl⟩

/-! ### Reading from a mark -/

/-- Reading from the mark `m` in `A ++ m :: B`, with `m ∉ A`, gives `B ++ A ++ [m]`. -/
theorem afterMark_split {A B : List Item} {m : ℕ} (hA : Sum.inr m ∉ A) :
    afterMark (A ++ Sum.inr m :: B) m = B ++ A ++ [Sum.inr m] := by
  have hidx : (A ++ Sum.inr m :: B).idxOf (Sum.inr m) = A.length := by
    rw [List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
  unfold afterMark
  rw [hidx, List.rotate_eq_drop_append_take (by simp)]
  simp only [List.drop_append, List.take_append, List.append_assoc]
  rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]
  simp

/-- **Two blocks read in the other order are read alike from a mark they hold once.** -/
theorem afterMark_swap {H T : List Item} {m : ℕ} (hm : Sum.inr m ∈ H ++ T) (once : (itemRights (H ++ T)).Nodup) :
    afterMark (T ++ H) m = afterMark (H ++ T) m := by
  have notTwice : ∀ {A B : List Item}, H ++ T = A ++ Sum.inr m :: B → Sum.inr m ∉ A ∧ Sum.inr m ∉ B := by
    intro A B e
    rw [e, itemRights_append] at once
    simp only [itemRights, List.filterMap_cons, Sum.getRight?_inr] at once
    obtain ⟨-, -, apart⟩ := List.nodup_append.mp once
    have nd₂ := (List.nodup_append.mp once).2.1
    refine ⟨fun h => apart m (mem_itemRights.mpr h) m List.mem_cons_self rfl, fun h => ?_⟩
    exact (List.nodup_cons.mp nd₂).1 (mem_itemRights.mpr h)
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have split : (A ++ Sum.inr m :: B) ++ T = A ++ Sum.inr m :: (B ++ T) := by simp
    obtain ⟨nA, nB⟩ := notTwice split
    have nT : Sum.inr m ∉ T := fun hT => nB (List.mem_append_right _ hT)
    have split' : T ++ (A ++ Sum.inr m :: B) = (T ++ A) ++ Sum.inr m :: B := by simp
    rw [split', split, afterMark_split (fun h => (List.mem_append.mp h).elim nT nA), afterMark_split nA]
    simp
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have split : H ++ (A ++ Sum.inr m :: B) = (H ++ A) ++ Sum.inr m :: B := by simp
    obtain ⟨nA, nB⟩ := notTwice split
    have nH : Sum.inr m ∉ H := fun hH => nA (List.mem_append_left _ hH)
    have nA' : Sum.inr m ∉ A := fun hA => nA (List.mem_append_right _ hA)
    have split' : (A ++ Sum.inr m :: B) ++ H = A ++ Sum.inr m :: (B ++ H) := by simp
    rw [split', split, afterMark_split nA', afterMark_split nA]
    simp

/-! ### The leaves read by a white face -/

namespace Deco

variable {D : Type} (dc : Deco D)

/-- The leaf names in the white corner read after the dart `w'`. -/
def segRights (w' : D) : List ℕ := itemRights (dc.seg (dc.right w'))

/-- The leaf names read by a run are those of the white corners read after the darts before each of its darts. -/
theorem chain_rights : ∀ (p : D) (L : List D),
    (itemRights (dc.chain p L)).Perm (((p :: L).dropLast.map dc.segRights).flatten)
  | p, [] => by simp [chain_nil, itemRights]
  | p, w :: ws => by
      rw [chain_cons, itemRights_append]
      have hent : itemRights (dc.entry w p) = dc.segRights p := by
        simp only [entry, segRights, itemRights_append, itemRights_map_inl, List.nil_append]
      rw [hent, List.dropLast_cons_cons, List.map_cons, List.flatten_cons]
      exact ((chain_rights w ws).append (List.Perm.refl _)).trans List.perm_append_comm

/-- **The leaf names read by a white face** are those of the white corners read after its darts. -/
theorem reading_rights {L : List D} (ne : L ≠ []) :
    (itemRights (dc.reading L)).Perm ((L.map dc.segRights).flatten) := by
  have e : dc.reading L = dc.chain (L.getLast ne) L := by
    simp only [reading, List.getLast?_eq_some_getLast ne]
  rw [e]
  have rot : ((L.getLast ne) :: L).dropLast.Perm L := by
    rw [List.dropLast_cons_of_ne_nil ne]
    conv_rhs => rw [← List.dropLast_concat_getLast ne]
    exact (List.perm_append_singleton _ _).symm
  exact (dc.chain_rights _ L).trans (List.Perm.flatten (rot.map _))

end Deco

variable {D : Type} [Fintype D] [DecidableEq D]

section Marks

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- The other darts of all records have no repetition. -/
theorem StateInv.ds_nodup : (st.verts.flatMap fun v => v.ds).Nodup := by
  have all := inv.records.vertNodup
  rw [List.flatMap_map] at all
  obtain ⟨each, pw⟩ := List.nodup_flatMap.mp all
  refine List.nodup_flatMap.mpr ⟨fun v hv => (List.nodup_cons.mp (each v hv)).2, ?_⟩
  exact pw.imp fun dis x h₁ h₂ => dis (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)

include inv in
/-- **The leaves of all root trees are the leaf names of the corners of all other darts.** -/
theorem StateInv.leaves_eq : (st.verts.flatMap fun v => v.tree.leaves) =
    ((st.verts.flatMap fun v => v.ds).map fun e => itemRights (st.cornerItems e)).flatten := by
  have pointwise : ∀ v ∈ st.verts,
      v.tree.leaves = (v.ds.map fun e => itemRights (st.cornerItems e)).flatten := by
    intro v hv
    rw [CTree.leaves_eq_items, inv.items v hv]
    change itemRights ((v.ds.map st.cornerItems).flatten) = _
    induction v.ds with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons, List.flatten_cons, itemRights_append, ih]
  have general : ∀ l : List (VRec D),
      (∀ v ∈ l, v.tree.leaves = (v.ds.map fun e => itemRights (st.cornerItems e)).flatten) →
      (l.flatMap fun v => v.tree.leaves) =
        ((l.flatMap fun v => v.ds).map fun e => itemRights (st.cornerItems e)).flatten := by
    intro l hl
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.flatten_append, hl v List.mem_cons_self,
        ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
  exact general st.verts pointwise

include inv in
/-- A dart after which a white face turns is a non-root dart with a white corner. -/
theorem StateInv.right_white {L : List D} (hL : IsCycleList (facePerm st.S) L)
    (white : ∀ x ∈ L, st.C.faceColour x = false) {w : D} (hw : w ∈ L) :
    st.black (st.S.right w) = false ∧ ∃ v ∈ st.verts, st.S.right w ∈ v.ds := by
  have black : st.black (st.S.right w) = false := by
    change st.C.faceColour (st.S.left (st.S.right w)) = false
    exact white _ (hL.apply_mem hw)
  refine ⟨black, ?_⟩
  obtain ⟨x, hx, hin⟩ := List.mem_flatMap.mp (inv.records.vertCover (st.S.right w))
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp hin with h | h
  · have h' : st.S.right w = v.root := h
    have := inv.root_black hv
    rw [← h', black] at this
    exact absurd this (by decide)
  · exact ⟨v, hv, h⟩

include inv in
/-- **A white face reads every leaf name at most once.** -/
theorem StateInv.reading_rights_nodup {L : List D} (hL : IsCycleList (facePerm st.S) L)
    (white : ∀ x ∈ L, st.C.faceColour x = false) : (itemRights (st.deco.reading L)).Nodup := by
  refine ((st.deco.reading_rights hL.ne_nil).nodup_iff).mpr ?_
  set Ds := st.verts.flatMap fun v => v.ds
  set R := L.map st.S.right
  have hR : R.Nodup := hL.nodup.map st.S.right.injective
  have sub : ∀ e ∈ R, e ∈ Ds := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, hv, hin⟩ := (inv.right_white hL white hw).2
    exact List.mem_flatMap.mpr ⟨v, hv, hin⟩
  have segEq : (L.map st.deco.segRights).flatten = (R.map fun e => itemRights (st.cornerItems e)).flatten := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    simp only [Function.comp_apply, Deco.segRights, OState.cornerItems]
    rw [ite_eq_right (by rw [(inv.right_white hL white hw).1]; decide)]
    rfl
  rw [segEq]
  have split : Ds.Perm (Ds.filter (· ∈ R) ++ Ds.filter (fun e => ¬ e ∈ R)) := by
    have := List.filter_append_perm (fun e => decide (e ∈ R)) Ds
    simpa using this.symm
  have filterR : (Ds.filter (· ∈ R)).Perm R := by
    refine (List.perm_ext_iff_of_nodup ((inv.ds_nodup).filter _) hR).mpr fun e => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub e h, h⟩⟩
  have whole := inv.leaves_nodup
  rw [inv.leaves_eq] at whole
  have := ((split.map _).flatten.nodup_iff).mp whole
  rw [List.map_append, List.flatten_append] at this
  exact ((filterR.map _).flatten.nodup_iff).mp (List.nodup_append.mp this).1

end Marks

/-! ### Outer face pieces listed from another dart -/

/-- **A face piece listed from another dart**: the face `L` as `L.drop (k L) ++ L.take (k L)`; a tree piece is kept. -/
def Piece.rotateBy {E : Type} (k : List E → ℕ) : Piece E → Piece E
  | .face ds => .face (ds.drop (k ds) ++ ds.take (k ds))
  | .tree m t => .tree m t

/-- The face pieces of rotated pieces are the rotated face pieces. -/
theorem facePieces_rotateBy {E : Type} (k : List E → ℕ) : ∀ ps : List (Piece E),
    facePieces (ps.map (Piece.rotateBy k)) = (facePieces ps).map fun L => L.drop (k L) ++ L.take (k L)
  | [] => rfl
  | .face ds :: ps => by
      simp only [List.map_cons, Piece.rotateBy, facePieces, facePieces_rotateBy k ps]
  | .tree m t :: ps => by
      simp only [List.map_cons, Piece.rotateBy, facePieces, facePieces_rotateBy k ps]

/-- Rotating pieces keeps the tree pieces. -/
theorem treePieces_rotateBy {E : Type} (k : List E → ℕ) : ∀ ps : List (Piece E),
    treePieces (ps.map (Piece.rotateBy k)) = treePieces ps
  | [] => rfl
  | .face ds :: ps => by simp only [List.map_cons, Piece.rotateBy, treePieces, treePieces_rotateBy k ps]
  | .tree m t :: ps => by simp only [List.map_cons, Piece.rotateBy, treePieces, treePieces_rotateBy k ps]

/-- The list of every face piece is a face piece list. -/
theorem mem_facePieces {E : Type} {L : List E} : ∀ {ps : List (Piece E)}, Piece.face L ∈ ps → L ∈ facePieces ps
  | [], h => absurd h List.not_mem_nil
  | .face ds :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_facePieces h)
  | .tree m t :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h
      · show L ∈ facePieces ps
        exact mem_facePieces h

/-- Moving the first `j` entries to the end is a rotation. -/
theorem rotate_drop_take {E : Type} (L : List E) (j : ℕ) : ∃ i, L.drop j ++ L.take j = L.rotate i := by
  by_cases hj : j ≤ L.length
  · exact ⟨j, (List.rotate_eq_drop_append_take hj).symm⟩
  · refine ⟨0, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega), List.nil_append, List.rotate_zero]

namespace OState

/-- The state with other outer pieces. -/
def withPieces (st : OState D) (pieces : List (Piece D)) : OState D := { st with pieces := pieces }

end OState

section Rotate

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) (k : List D → ℕ)

include inv in
/-- A face piece listed from another dart reads its marks in the same way. -/
theorem StateInv.afterMark_rotateBy {P : Piece D} (hP : P ∈ st.pieces) {m : ℕ}
    (hm : Sum.inr m ∈ st.deco.pieceReading P) :
    afterMark (st.deco.pieceReading (P.rotateBy k)) m = afterMark (st.deco.pieceReading P) m := by
  cases P with
  | tree m' t => rfl
  | face L =>
    have hL : L ∈ facePieces st.pieces := mem_facePieces hP
    obtain ⟨cyc, white⟩ := inv.records.outerCycle L hL
    obtain ⟨e₁, e₂⟩ := (WRec.reading_rotate st.deco ⟨L, fun _ => 0⟩ (k L))
    change afterMark (st.deco.reading (L.drop (k L) ++ L.take (k L))) m = afterMark (st.deco.reading L) m
    have hm' : Sum.inr m ∈ st.deco.reading L := hm
    change st.deco.reading L = _ at e₁
    change st.deco.reading (L.drop (k L) ++ L.take (k L)) = _ at e₂
    rw [e₂, e₁]
    rw [e₁] at hm'
    have nd := inv.reading_rights_nodup cyc white
    rw [e₁] at nd
    exact afterMark_swap hm' nd

omit [Fintype D] [DecidableEq D] in
/-- Rotating a piece keeps the items of its reading. -/
theorem pieceReading_rotateBy_mem (dc : Deco D) (P : Piece D) (x : Item) :
    x ∈ dc.pieceReading (P.rotateBy k) ↔ x ∈ dc.pieceReading P := by
  cases P with
  | tree m t => rfl
  | face L =>
    obtain ⟨e₁, e₂⟩ := WRec.reading_rotate dc ⟨L, fun _ => 0⟩ (k L)
    change x ∈ dc.reading (L.drop (k L) ++ L.take (k L)) ↔ x ∈ dc.reading L
    change dc.reading L = _ at e₁
    change dc.reading (L.drop (k L) ++ L.take (k L)) = _ at e₂
    rw [e₁, e₂, List.mem_append, List.mem_append, or_comm]

include inv in
/-- **Listing the outer face pieces from other darts keeps the outer reading.** -/
theorem StateInv.outerReading_rotateBy :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerReading = st.frame.outerReading := by
  have frameEq : (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame =
      ⟨st.deco, st.verts, st.blacks, st.whites, st.pieces.map (Piece.rotateBy k), st.outerMap, st.ltr, st.legs,
        st.corners⟩ := rfl
  have frameEq' : st.frame = ⟨st.deco, st.verts, st.blacks, st.whites, st.pieces, st.outerMap, st.ltr, st.legs,
      st.corners⟩ := rfl
  rw [frameEq, frameEq']
  rcases inv.pieces_shape with ⟨P, hP, h₁, -⟩ | ⟨P₁, P₂, hP, h₁, h₂⟩
  · simp only [Frame.outerReading, hP, List.map_cons, List.map_nil]
    exact inv.afterMark_rotateBy k (by rw [hP]; exact List.mem_cons_self) h₁
  · simp only [Frame.outerReading, hP, List.map_cons, List.map_nil]
    rw [inv.afterMark_rotateBy k (by rw [hP]; exact List.mem_cons_self) h₁,
      inv.afterMark_rotateBy k (by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self) h₂]

include inv in
/-- **Listing the outer face pieces from other darts keeps the value.** -/
theorem OState.value_rotatePieces (m₁ m₂ : ℕ) :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have reading := inv.outerReading_rotateBy k
  have outer : ∀ κ ℓ, (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerVal Kt κ ℓ =
      st.frame.outerVal Kt κ ℓ := by
    intro κ ℓ
    simp only [Frame.outerVal]
    rw [reading]
    congr 1
    change ((st.pieces.map (Piece.rotateBy k)).map fun P => pieceVal Kt P κ ℓ).prod = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun P _ => ?_
    cases P <;> rfl
  simp only [OState.value, Frame.value]
  refine sumVars_congr _ _ _ _ _ fun κ => sumVars_congr _ _ _ _ _ fun ℓ => ?_
  simp only [Frame.integrand]
  rw [outer κ ℓ]
  rfl

include inv in
/-- **Listing the outer face pieces from other darts keeps the invariant.** -/
theorem StateInv.rotatePieces : StateInv Kt letters decs PM (st.withPieces (st.pieces.map (Piece.rotateBy k))) := by
  have reading := inv.outerReading_rotateBy k
  have outerSame : (st.withPieces (st.pieces.map (Piece.rotateBy k))).OuterP = st.OuterP := by
    funext d
    apply propext
    simp only [OState.OuterP, OState.withPieces, facePieces_rotateBy, OuterListed, List.mem_map]
    constructor
    · rintro ⟨_, ⟨L, hL, rfl⟩, hd⟩
      obtain ⟨i, e⟩ := rotate_drop_take L (k L)
      rw [e] at hd
      exact ⟨L, hL, List.mem_rotate.mp hd⟩
    · rintro ⟨L, hL, hd⟩
      obtain ⟨i, e⟩ := rotate_drop_take L (k L)
      exact ⟨_, ⟨L, hL, rfl⟩, by rw [e]; exact List.mem_rotate.mpr hd⟩
  refine ⟨?_, inv.cname_inj, inv.cname_mark, inv.corners, inv.items, inv.seg_items, inv.tree_ok, inv.leaves_nodup,
    inv.marks_left, inv.fringe_ok, ?_, inv.legs_nodup, ?_, inv.region_mem, inv.inner_marks, ?_, ?_, ?_⟩
  · refine RecInv.of_rotations inv.records (fun v' h => ⟨v', h, 0, (List.rotate_zero _).symm⟩)
      inv.records.rootBlack (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩)
      (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩) (fun L' h => ?_) (List.Perm.refl _) ?_
    · change L' ∈ facePieces (st.pieces.map (Piece.rotateBy k)) at h
      rw [facePieces_rotateBy] at h
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, e⟩ := rotate_drop_take L (k L)
      exact ⟨L, hL, i, e⟩
    · change (st.blacks ++ st.whites.map (·.ds) ++ facePieces (st.pieces.map (Piece.rotateBy k))).flatten.Perm _
      rw [facePieces_rotateBy]
      simp only [List.flatten_append]
      refine (List.Perm.refl _).append ?_
      have each := flatten_map_perm_of_forall (l := facePieces st.pieces)
        (f := fun L => L.drop (k L) ++ L.take (k L)) (g := id) fun L _ => by
          obtain ⟨i, e⟩ := rotate_drop_take L (k L)
          rw [e]
          exact List.rotate_perm _ _
      simpa using each
  · intro m t h
    change Piece.tree m t ∈ st.pieces.map (Piece.rotateBy k) at h
    obtain ⟨P, hP, e⟩ := List.mem_map.mp h
    cases P with
    | face L => cases e
    | tree m' t' =>
      cases e
      exact inv.piece_ok m t hP
  · change (st.verts.flatMap (fun v => v.tree.legs) ++ st.blacks.flatten.flatMap (fun e => st.deco.fringeLegs e) ++
        (treePieces (st.pieces.map (Piece.rotateBy k))).flatMap CTree.legs).Perm st.legs
    rw [treePieces_rotateBy]
    exact inv.legs_obj
  · rcases inv.pieces_shape with ⟨P, hP, h₁, h₂⟩ | ⟨P₁, P₂, hP, h₁, h₂⟩
    · refine Or.inl ⟨P.rotateBy k, by simp [OState.withPieces, hP], ?_, ?_⟩
      · exact (pieceReading_rotateBy_mem k st.deco P _).mpr h₁
      · exact (pieceReading_rotateBy_mem k st.deco P _).mpr h₂
    · refine Or.inr ⟨P₁.rotateBy k, P₂.rotateBy k, by simp [OState.withPieces, hP], ?_, ?_⟩
      · exact (pieceReading_rotateBy_mem k st.deco P₁ _).mpr h₁
      · exact (pieceReading_rotateBy_mem k st.deco P₂ _).mpr h₂
  · have outer := inv.outer_ok
    unfold OState.OuterPlane at outer ⊢
    change (match st.pieces.map (Piece.rotateBy k) with
      | [_] => ∃ (k' : ℕ) (g₁ g₂ : List ℕ → ℂ),
          k' = (itemLegs ((st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerReading.takeWhile
            fun x => decide (x ≠ Sum.inr markTwo))).length ∧
          PM.mem (st.legWord ((itemLegs (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerReading).take
            k')) g₁ ∧
          PM.mem (st.legWord ((itemLegs (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerReading).drop
            k')) g₂ ∧ ∀ l, st.outerMap l = g₁ (l.take k') * g₂ (l.drop k')
      | [_, _] => PM.mem (st.legWord (itemLegs (st.withPieces (st.pieces.map (Piece.rotateBy k))).frame.outerReading))
          st.outerMap
      | _ => False)
    rw [reading]
    rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
    · rw [hP] at outer ⊢
      exact outer
    · rw [hP] at outer ⊢
      exact outer
  · rw [outerSame]
    exact inv.sel

end Rotate

end SymPlGH.Decision.Even.Open
