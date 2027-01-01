module

public import SymPlGH.Decision.Even.Open.StateBBAbsNorm
public import SymPlGH.Decision.Even.Open.RecInvOuter
public import SymPlGH.Decision.Even.Open.BORegion

/-!
# The state after an outer black bigon whose ends keep edges

Lemmas 14.5 and 14.9 (the separating bigon: the old exterior contraction is kept across the two new pieces,
even if one side is now an isolated marked tree. It need not factor), and the same calculation applies if the
exterior connects two boundary points to each other, on the open state. The bigon `[e₁, e₂]` (`x` on the shore `L`
holding `e₁`, `y` holding `e₂`) has the outer face `O` on both sides, listed `re₁ :: A ++ re₂ :: B` with the run
`A = w₁ :: L₁` on the side of `x` and the run `B = w₂ :: L₂` on the side of `y`. The move of the black bigon on the cut
of `OuterBigonAt` (`BBStep`) leaves the faces `A` and `B` as the outer faces of the two sides.

* `Deco.seg_sub_reading`, `OState.mark_read`: a mark of a tree is read by an outer face, across one of the white corners
  of its vertex.
* `OuterBigonAt.bbCut`: the cut of BO deletes the two edges of the bigon; `BOFace`: the black faces of the bigon and
  the outer face `O`, with a run on the side of `x` that may be empty; `BOData`: the core data of the bigon and `O`;
  `OState.boPieces`: `O` replaced by its two sides, the side reading `markOne` first.
* `bo_split`: the readings of `O` and of its two sides from the marks, in the form of `bb_region_outer`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Corners read by faces -/

section Corners

variable {E : Type}

/-- The white corners across the dart before a run and across the darts of the run but its last are read by the
chain of the run. -/
theorem Deco.seg_sub_chain {dc : Deco E} : ∀ {p : E} {L : List E}, L ≠ [] → ∀ x ∈ p :: L.dropLast,
    ∀ i ∈ dc.seg (dc.right x), i ∈ dc.chain p L
  | _, [], h, _, _, _, _ => absurd rfl h
  | p, [w], _, x, hx, i, hi => by
      rw [List.dropLast_singleton, List.mem_singleton] at hx
      subst hx
      rw [Deco.chain_cons, Deco.entry]
      exact List.mem_append_right _ (List.mem_append_right _ hi)
  | p, w :: w' :: ws, _, x, hx, i, hi => by
      rw [Deco.chain_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [Deco.entry]
        exact List.mem_append_right _ (List.mem_append_right _ hi)
      · rw [List.dropLast_cons_cons] at hx
        exact List.mem_append_left _ (Deco.seg_sub_chain (List.cons_ne_nil w' ws) x hx i hi)

/-- **The white corner across a dart of a face list is read by the face.** -/
theorem Deco.seg_sub_reading {dc : Deco E} {L : List E} {x : E} (hx : x ∈ L) :
    ∀ i ∈ dc.seg (dc.right x), i ∈ dc.reading L := by
  intro i hi
  have ne : L ≠ [] := List.ne_nil_of_mem hx
  unfold Deco.reading
  rw [List.getLast?_eq_some_getLast ne]
  refine Deco.seg_sub_chain ne x ?_ i hi
  rw [← List.dropLast_append_getLast ne] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_cons_of_mem _ h
  · rw [List.mem_singleton.mp h]
    exact List.mem_cons_self

end Corners

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### A mark is read by an outer face -/

/-- **A mark of a tree is read by an outer face**: it lies in a white corner of its vertex (black corners carry their
names, never marks), and the face across that corner is white, so it is an outer face (inner white faces read no mark),
and it reads the corner. -/
theorem OState.mark_read (st : OState D)
    (records : RecInv st.S st.C (st.verts.map fun v => (v.root, v.ds)) st.blacks (st.whites.map (·.ds))
      (facePieces st.pieces))
    (items : ∀ v ∈ st.verts, v.tree.items = (v.ds.map st.cornerItems).flatten)
    (cname_mark : ∀ e, st.black e = true → st.cname e ≠ markOne ∧ st.cname e ≠ markTwo)
    (inner_marks : ∀ w ∈ st.whites,
      Sum.inr markOne ∉ st.deco.reading w.ds ∧ Sum.inr markTwo ∉ st.deco.reading w.ds)
    {v : VRec D} (hv : v ∈ st.verts) {m : ℕ} (hm : m = markOne ∨ m = markTwo) (hvm : Sum.inr m ∈ v.tree.items) :
    ∃ z ∈ v.ds, ∃ L ∈ facePieces st.pieces, st.S.right z ∈ L ∧ Sum.inr m ∈ st.deco.reading L := by
  rw [items v hv] at hvm
  obtain ⟨c, hc, hmc⟩ := List.mem_flatten.mp hvm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
  unfold OState.cornerItems at hmc
  split_ifs at hmc with hb
  · have e : m = st.cname z := Sum.inr.inj (List.mem_singleton.mp hmc)
    rcases hm with rfl | rfl
    · exact absurd e.symm (cname_mark z hb).1
    · exact absurd e.symm (cname_mark z hb).2
  · have white : st.C.faceColour (st.S.right z) = false := by
      have hb' : st.C.faceColour (st.S.left z) = false := by simpa [OState.black] using hb
      rw [st.C.colour_at_next_vertex] at hb'
      rw [st.C.colourAcrossEdge, hb']
    have read : ∀ L : List D, st.S.right z ∈ L → Sum.inr m ∈ st.deco.reading L := fun L hL => by
      have := Deco.seg_sub_reading (dc := st.deco) hL (Sum.inr m)
      have back : st.deco.seg (st.deco.right (st.S.right z)) = st.seg z := by
        show st.seg (st.S.right (st.S.right z)) = st.seg z
        rw [st.C.pairInvolutive]
      rw [back] at this
      exact this hmc
    have cover := records.face_cover (st.S.right z)
    rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
    rcases cover with (h | h) | h
    · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
      have := (records.blackCycle L hL).2 _ hzL
      rw [white] at this
      exact absurd this (by decide)
    · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
      rcases hm with rfl | rfl
      · exact absurd (read _ hzL) (inner_marks w hw).1
      · exact absurd (read _ hzL) (inner_marks w hw).2
    · obtain ⟨L, hL, hzL⟩ := List.mem_flatten.mp h
      exact ⟨z, hz, L, hL, hzL, read L hzL⟩

/-! ### The cut of BO -/

/-- **The cut of BO deletes the two edges of the bigon.** -/
theorem OuterBigonAt.bbCut {st : OState D} {pl : BBPlan D}
    (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁) : st.BBCut pl (move.cut st.C) := fun z =>
  (move.cut_flag_iff st.C z).trans ⟨fun ⟨a, b, c, d⟩ => ⟨b, d, a, c⟩, fun ⟨b, d, a, c⟩ => ⟨a, b, c, d⟩⟩

omit [Fintype D] in
/-- The two darts of an outer black bigon listed from its other dart. -/
theorem OuterBigonAt.next {S : PermutationSystem D} {C : S.CheckerboardColouring} {outer marked : D → Prop} {d : D}
    (move : OuterBigonAt S C outer marked d) : OuterBigonAt S C outer marked (facePerm S d) := by
  obtain ⟨hc, hb, o₁, o₂, ⟨m, hm, sm⟩, ⟨m', hm', sm'⟩⟩ := move
  refine ⟨hc.next, by rw [C.colourAtFace]; exact hb, o₂, by rw [hc.second_to_first]; exact o₁, ⟨m', hm', sm'⟩,
    ⟨m, hm, ?_⟩⟩
  rw [hc.second_to_first]
  exact sm

/-! ### The data of BO -/

/-- **The face piece `old` replaced by the pieces `new`**, every other piece kept. -/
def Piece.splitFace {E : Type} [DecidableEq E] (old : List E) (new : List (Piece E)) : Piece E → List (Piece E)
  | .face L => if L = old then new else [.face L]
  | .tree m t => [.tree m t]

/-- **The outer face of an outer black bigon** in a state: the black faces of the bigon and the outer face holding
both far ends, listed from `re₁`: the run `A` on the side of `x` (empty when `x` has degree two), `re₂`, the run
`w₂ :: L₂` on the side of `y`. -/
structure BOFace (st : OState D) (pl : BBPlan D) (A : List D) : Prop extends BBBase st pl where
  piece : Piece.face (st.bbRe₁ pl :: A ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂) ∈ st.pieces

/-- **The data of an outer black bigon**: the core data of the bigon and the outer face `O` holding both far ends,
listed from `re₁`: the run `w₁ :: L₁` (the side of `x`), `re₂`, the run `w₂ :: L₂` (the side of `y`). -/
structure BOData (st : OState D) (pl : BBPlan D) : Prop extends BBCore st pl where
  piece : Piece.face (st.bbRe₁ pl :: pl.w₁ :: pl.L₁ ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂) ∈ st.pieces

/-- The data of an outer black bigon have its outer face, with the run `w₁ :: L₁` on the side of `x`. -/
theorem BOData.toFace {st : OState D} {pl : BBPlan D} (dat : BOData st pl) : BOFace st pl (pl.w₁ :: pl.L₁) :=
  ⟨dat.toBBCore.toBase, dat.piece⟩

namespace OState

variable (st : OState D) (pl : BBPlan D) (Kt : OpenKit)

/-- The outer face of the bigon with the run `A` on the side of `x`. -/
def boOuter (A : List D) : List D := st.bbRe₁ pl :: A ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂

/-- The outer face of the bigon. -/
def boO : List D := st.bbRe₁ pl :: pl.w₁ :: pl.L₁ ++ st.bbRe₂ pl :: pl.w₂ :: pl.L₂

/-- **Which side reads `markOne`**: the side of `x` when its face after the move does. -/
def boFirst : Bool := decide (Sum.inr markOne ∈ (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁))

/-- The two sides of the outer face after BO, the side reading `markOne` first. -/
def boSides : List (Piece D) :=
  if st.boFirst pl Kt then [Piece.face (pl.w₁ :: pl.L₁), Piece.face (pl.w₂ :: pl.L₂)]
  else [Piece.face (pl.w₂ :: pl.L₂), Piece.face (pl.w₁ :: pl.L₁)]

/-- **The outer pieces after BO**: the outer face replaced by its two sides. -/
def boPieces : List (Piece D) := st.pieces.flatMap (Piece.splitFace (st.boO pl) (st.boSides pl Kt))

end OState

/-! ### The readings from the marks -/

/-- **The readings at BO from the marks** (lists of items): the outer face reads `Yc ++ (J ++ sh₂) ++ Xc ++ (I ++ sh₁)`
(the part `sh₂ ++ Xc` on the side of the mark `m₁`, the part `sh₁ ++ Yc` on the side of `m₂`, the fringe legs `I`, `J`
of the bigon edges between them), and its two sides read `Xc ++ (I ++ c) ++ sh₂` and `Yc ++ (J ++ d) ++ sh₁`. Read
from the marks, the old reading is `U₂ V₁ m₂ V₂ U₁ m₁` and the new ones are `U₂ c U₁ m₁` and `V₂ d V₁ m₂`. -/
theorem bo_split {Xc Yc sh₁ sh₂ : List Item} {zI zJ c d : List ℕ} {m₁ m₂ : ℕ}
    (h₁ : Sum.inr m₁ ∈ sh₂ ++ Xc) (h₂ : Sum.inr m₂ ∈ sh₁ ++ Yc)
    (once : (itemRights (Yc ++ (zJ.map Sum.inl ++ sh₂) ++ Xc ++ (zI.map Sum.inl ++ sh₁))).Nodup) :
    ∃ U₁ U₂ V₁ V₂ : List Item,
      afterMark (Yc ++ (zJ.map Sum.inl ++ sh₂) ++ Xc ++ (zI.map Sum.inl ++ sh₁)) m₁ =
        U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁] ∧
      afterMark (Xc ++ (zI ++ c).map Sum.inl ++ sh₂) m₁ = U₂ ++ c.map Sum.inl ++ U₁ ++ [Sum.inr m₁] ∧
      afterMark (Yc ++ (zJ ++ d).map Sum.inl ++ sh₁) m₂ = V₂ ++ d.map Sum.inl ++ V₁ ++ [Sum.inr m₂] := by
  -- the rights read once
  have rights : (itemRights (sh₂ ++ Xc) ++ itemRights (sh₁ ++ Yc)).Perm
      (itemRights (Yc ++ (zJ.map Sum.inl ++ sh₂) ++ Xc ++ (zI.map Sum.inl ++ sh₁))) := by
    simp only [itemRights_append, itemRights_map_inl, List.nil_append]
    have p₁ : (itemRights sh₂ ++ itemRights Xc ++ (itemRights sh₁ ++ itemRights Yc)).Perm
        (itemRights Yc ++ (itemRights sh₂ ++ itemRights Xc ++ itemRights sh₁)) := by
      rw [show itemRights sh₂ ++ itemRights Xc ++ (itemRights sh₁ ++ itemRights Yc) =
        (itemRights sh₂ ++ itemRights Xc ++ itemRights sh₁) ++ itemRights Yc by simp only [List.append_assoc]]
      exact List.perm_append_comm
    refine p₁.trans (List.Perm.of_eq ?_)
    simp only [List.append_assoc]
  have nd := rights.nodup_iff.mpr once
  rw [List.nodup_append] at nd
  obtain ⟨ndX, ndY, -⟩ := nd
  -- split at the marks
  have split : ∀ {W : List Item} {m : ℕ}, Sum.inr m ∈ W → (itemRights W).Nodup →
      ∃ P Q, W = P ++ Sum.inr m :: Q ∧ Sum.inr m ∉ P ∧ Sum.inr m ∉ Q := by
    intro W m hm ndW
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hm
    rw [itemRights_append] at ndW
    simp only [itemRights, List.filterMap_cons, Sum.getRight?_inr] at ndW
    obtain ⟨-, ndQ, apart⟩ := List.nodup_append.mp ndW
    refine ⟨P, Q, rfl, fun h => ?_, fun h => ?_⟩
    · exact apart m (mem_itemRights.mpr h) m List.mem_cons_self rfl
    · exact (List.nodup_cons.mp ndQ).1 (mem_itemRights.mpr h)
  obtain ⟨P, Q, hX, nP, -⟩ := split h₁ ndX
  obtain ⟨R, T, hY, nR, -⟩ := split h₂ ndY
  refine ⟨P, Q ++ zI.map Sum.inl, R, T ++ zJ.map Sum.inl, ?_, ?_, ?_⟩
  · have e : Yc ++ (zJ.map Sum.inl ++ sh₂) ++ Xc ++ (zI.map Sum.inl ++ sh₁) =
        (Yc ++ zJ.map Sum.inl) ++ ((sh₂ ++ Xc) ++ zI.map Sum.inl ++ sh₁) := by
      simp only [List.append_assoc]
    have mem : Sum.inr m₁ ∈ (Yc ++ zJ.map Sum.inl) ++ ((sh₂ ++ Xc) ++ zI.map Sum.inl ++ sh₁) :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h₁))
    rw [e, ← afterMark_swap mem (by rw [← e]; exact once), hX]
    rw [show P ++ Sum.inr m₁ :: Q ++ zI.map Sum.inl ++ sh₁ ++ (Yc ++ zJ.map Sum.inl) =
      P ++ Sum.inr m₁ :: (Q ++ zI.map Sum.inl ++ (sh₁ ++ Yc) ++ zJ.map Sum.inl) by simp only [List.append_assoc,
        List.cons_append], afterMark_split nP, hY]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · have once' : (itemRights (sh₂ ++ (Xc ++ (zI ++ c).map Sum.inl))).Nodup := by
      simp only [itemRights_append, itemRights_map_inl, List.append_nil]
      simpa only [itemRights_append] using ndX
    have mem : Sum.inr m₁ ∈ sh₂ ++ (Xc ++ (zI ++ c).map Sum.inl) := by
      rcases List.mem_append.mp h₁ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_left _ h)
    rw [afterMark_swap mem once',
      show sh₂ ++ (Xc ++ (zI ++ c).map Sum.inl) = (sh₂ ++ Xc) ++ (zI ++ c).map Sum.inl by
        simp only [List.append_assoc], hX,
      show P ++ Sum.inr m₁ :: Q ++ (zI ++ c).map Sum.inl = P ++ Sum.inr m₁ :: (Q ++ (zI ++ c).map Sum.inl) by
        simp only [List.append_assoc, List.cons_append], afterMark_split nP]
    simp only [List.map_append, List.append_assoc]
  · have once' : (itemRights (sh₁ ++ (Yc ++ (zJ ++ d).map Sum.inl))).Nodup := by
      simp only [itemRights_append, itemRights_map_inl, List.append_nil]
      simpa only [itemRights_append] using ndY
    have mem : Sum.inr m₂ ∈ sh₁ ++ (Yc ++ (zJ ++ d).map Sum.inl) := by
      rcases List.mem_append.mp h₂ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_left _ h)
    rw [afterMark_swap mem once',
      show sh₁ ++ (Yc ++ (zJ ++ d).map Sum.inl) = (sh₁ ++ Yc) ++ (zJ ++ d).map Sum.inl by
        simp only [List.append_assoc], hY,
      show R ++ Sum.inr m₂ :: T ++ (zJ ++ d).map Sum.inl = R ++ Sum.inr m₂ :: (T ++ (zJ ++ d).map Sum.inl) by
        simp only [List.append_assoc, List.cons_append], afterMark_split nR]
    simp only [List.map_append, List.append_assoc]

end SymPlGH.Decision.Even.Open
