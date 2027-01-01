module

public import SymPlGH.Decision.Even.Open.StateBORegion

/-!
# An outer black bigon whose ends keep edges as a transition

Lemmas 14.5 and 14.9 (the separating bigon), on the open state. An outer black bigon is listed from
its dart `e` on the shore `L`; the vertex `y` of `φ e` has a third dart (`StateInv.bo_degY`: else its side would be `y`
alone, on the shore `R`, and carry no mark). When the vertex `x` of `e` has a third dart as well, the normal form
(`OState.boNorm`: the records of `x` and `y` first, the bigon first among the black faces, the outer faces listed from
`right e`) is in the form of `BOData` (`StateInv.bo_data`), and the state after the move has the invariant
(`StateInv.boNext`) and `q⁻¹` times the value (`bo_transition_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The state after BO and its invariant -/

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BOData st pl)
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP pl.e₁)

/-- The two sides hold no tree. -/
theorem OState.boSides_trees (st : OState D) (pl : BBPlan D) (Kt : OpenKit) :
    ∀ m t, Piece.tree m t ∉ st.boSides pl Kt := by
  intro m t h
  unfold OState.boSides at h
  split_ifs at h <;> simp at h

include inv dat move in
/-- **The invariant after BO** with the ends keeping edges (Lemmas 14.5 and 14.9). -/
theorem StateInv.boNext (laws : KitLaws Kt letters decs) (hmo : st.MarksOnce) (fresh : BBFresh Kt st pl)
    {U₁ U₂ V₁ V₂ : List Item}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length))).outerReading =
        (U₂ ++ (st.boC₁ pl Kt ++ (st.boC₂ pl Kt).reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
          (V₂ ++ (st.boD₁ pl Kt ++ (st.boD₂ pl Kt).reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo])) :
    StateInv Kt letters decs PM (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      (st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)) where
  records := dat.bo_records inv move (om := st.boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length
    (itemLegs V₂).length)
  cname_inj := BBCore.bb_cname_inj inv
  cname_mark := BBCore.bb_cname_mark inv
  corners := dat.bb_corners inv move.bbCut
  items := dat.bb_items inv move.bbCut
  seg_items := dat.bb_seg_items inv
  tree_ok := dat.bb_tree_ok inv move.bbCut laws fresh
  leaves_nodup := dat.bb_leaves_nodup inv move.bbCut
  marks_left := dat.bb_marks_left inv move.bbCut
  fringe_ok := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf
  piece_ok := fun m t ht => inv.piece_ok m t
    (mem_tree_of_splitFace (st.boSides_trees pl Kt) (mem_pullTo_tree (move.cut st.C).flag ht))
  legs_nodup := fresh.legs_nodup inv
  legs_obj := dat.bb_legs_obj inv move.bbCut fresh (treePieces_flatMap_splitFace _ (by
    unfold OState.boSides
    split_ifs <;> rfl) _)
  region_mem := dat.bo_region_mem inv move
  inner_marks := dat.bo_inner_marks inv move
  pieces_shape := dat.bo_pieces_shape inv move hmo
  outer_ok := dat.outer_ok inv move hmo fresh ho ho'
  sel := dat.bo_sel inv move

include move in
/-- **The marks are read once after BO**: the outer reading keeps its two marks. -/
theorem OState.MarksOnce.boNext (h : st.MarksOnce) {U₁ U₂ V₁ V₂ : List Item} {om : List ℕ → ℂ}
    (ho : st.frame.outerReading = U₂ ++ V₁ ++ [Sum.inr markTwo] ++ V₂ ++ U₁ ++ [Sum.inr markOne])
    (ho' : (st.frameD (move.cut st.C) (st.bbDataG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt)
      om)).outerReading =
        (U₂ ++ (st.boC₁ pl Kt ++ (st.boC₂ pl Kt).reverse).map Sum.inl ++ U₁ ++ [Sum.inr markOne]) ++
          (V₂ ++ (st.boD₁ pl Kt ++ (st.boD₂ pl Kt).reverse).map Sum.inl ++ V₁ ++ [Sum.inr markTwo])) :
    (st.bbNextG pl Kt (move.cut st.C) st.whites (st.boPieces pl Kt) om).MarksOnce := by
  unfold OState.MarksOnce at h ⊢
  rw [BOData.outerReading_next move, ho']
  rw [ho] at h
  exact (itemRights_bo_split _ _ _ _ _ _ _ _ _ _).trans h

end Next

/-! ### The vertex of the second dart -/

section Degree

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The vertex of `φ e` has a third dart** at an outer black bigon listed from its dart `e` on the shore `L`: else
the side of `e` would be that vertex alone, on the shore `R`, carrying no mark. -/
theorem StateInv.bo_degY {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D}
    (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hs : st.C.shore e = false) :
    st.S.left (facePerm st.S e) ≠ st.S.right e := by
  intro two
  obtain ⟨m, hm, side⟩ := move.2.2.2.2.1
  have ne₁ : st.S.right e ≠ e := fun h => st.C.mate_at_differentVertex e (by rw [h])
  have ne₂ : st.S.right e ≠ facePerm st.S e := fun h => by
    have fix : st.S.left (st.S.right e) = st.S.right e := h.symm
    have c := st.C.colour_at_next_vertex (st.S.right e)
    rw [fix] at c
    cases hc : st.C.faceColour (st.S.right e) <;> rw [hc] at c <;> exact absurd c (by decide)
  have atY : m = st.S.right e ∨ m = facePerm st.S e := by
    rcases move.side_small_first st.C two side with h | h
    · left
      rw [← Equiv.swap_apply_self e (facePerm st.S e) m, h, Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]
    · right
      rw [← Equiv.swap_apply_self e (facePerm st.S e) m, h, Equiv.swap_apply_left]
  have shoreR : st.C.shore m = true := by
    rcases atY with rfl | rfl
    · rw [st.C.shoreAcrossEdge, hs]
      rfl
    · show st.C.shore (st.S.left (st.S.right e)) = true
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hs]
      rfl
  obtain ⟨v, hv, hmv, hmark⟩ := hm
  have same : st.C.shore m = st.C.shore v.root := by
    rcases hmv with h | h
    · rw [h]
    · exact inv.shore_of_mem hv h
  have left := inv.marks_left v hv hmark
  rw [← same, shoreR] at left
  exact absurd left (by decide)

end Degree

/-! ### The normal form -/

/-- The amount by which an outer face list is rotated to start at `right e`. -/
def boTurn (S : PermutationSystem D) (e : D) (L : List D) : ℕ := if S.right e ∈ L then L.idxOf (S.right e) else 0

namespace OState

variable (st : OState D) (e : D)

/-- The records of the normal form for an outer black bigon at `e`. -/
def boMid : OState D :=
  (st.bbRerooted e).withRecords (st.bbVX e :: st.bbVY e :: st.bbVRest₂ e) (st.bbBlacksN e) (st.bbWs e)

/-- **The normal form of a state for an outer black bigon at `e`**: the records of `bbNorm`, the outer faces listed
from `right e`. -/
def boNorm : OState D := (st.boMid e).withPieces ((st.boMid e).pieces.map (Piece.rotateBy (boTurn st.S e)))

end OState

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D}
  (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)

include inv hb in
/-- The state invariant holds at the intermediate state of the black-outer move. -/
theorem StateInv.boMid : StateInv Kt letters decs PM (st.boMid e) :=
  (inv.bbRerooted hb).withRecords (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
    (fun w => bbTurn st.S e w.ds) (List.Perm.refl _)

include inv hb in
/-- **The normal form for BO keeps the invariant.** -/
theorem StateInv.boNorm : StateInv Kt letters decs PM (st.boNorm e) :=
  (inv.boMid hb).rotatePieces (boTurn st.S e)

include inv hb in
/-- **The normal form for BO keeps the value.** -/
theorem OState.value_boNorm (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.boNorm e).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.boNorm
  rw [OState.value_rotatePieces (inv.boMid hb), OState.boMid, OState.bbWs,
    OState.value_withRecords _ Kt (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
      (fun w => bbTurn st.S e w.ds) (List.Perm.refl _),
    OState.value_bbRerooted inv hb laws]

include inv hb in
/-- The normal form for BO keeps each mark read once. -/
theorem OState.MarksOnce.boNorm (h : st.MarksOnce) : (st.boNorm e).MarksOnce :=
  ((h.reroot _).withRecords _ _ _).rotatePieces (inv.boMid hb) _

/-- The normal form for BO keeps the tree pieces. -/
theorem OState.RootsFirst.boNorm (h : st.RootsFirst) : (st.boNorm e).RootsFirst :=
  ((h.reroot _).withRecords _ _ _).rotatePieces _

/-- The normal form for BO keeps the outer darts. -/
theorem OState.outerP_boNorm : (st.boNorm e).OuterP = st.OuterP :=
  OState.outerP_rotatePieces (st.boMid e) (boTurn st.S e)

include inv hb in
/-- The normal form for BO keeps the number of black faces. -/
theorem StateInv.boNorm_blacks_length : (st.boNorm e).blacks.length = st.blacks.length := by
  show (st.bbBlacksN e).length = _
  rw [(inv.bb_blacksPerm hb).length_eq, List.length_map]
  rfl

include inv hb in
/-- **The marked darts of the normal form for BO** are those of the state: re-rooting keeps the darts and the marks of
every record, and the records are only reordered. -/
theorem OState.markedP_boNorm : (st.boNorm e).markedP = st.markedP := by
  have hr := inv.bb_roots_ok hb (e := e)
  have darts : ∀ v ∈ st.verts, ∀ x, (x = (v.reroot st.cname (bbRoots st.S e v)).root ∨
      x ∈ (v.reroot st.cname (bbRoots st.S e v)).ds) ↔ (x = v.root ∨ x ∈ v.ds) := by
    intro v _ x
    obtain ⟨j, h⟩ := v.reroot_list st.cname (bbRoots st.S e v)
    have := congrArg (x ∈ ·) h
    simp only [List.mem_cons, List.mem_rotate] at this
    exact Iff.of_eq this
  have marks : ∀ v ∈ st.verts, ∀ m, (m = markOne ∨ m = markTwo) →
      (Sum.inr m ∈ (v.reroot st.cname (bbRoots st.S e v)).tree.items ↔ Sum.inr m ∈ v.tree.items) := by
    intro v hv m hm
    by_cases hmem : bbRoots st.S e v ∈ v.ds
    · refine (inv.reroot_record hv hmem (hr v hv hmem)).2.2.2 m ?_ ?_
      · rcases hm with rfl | rfl
        · exact fun h => (inv.cname_mark _ (hr v hv hmem)).1 h.symm
        · exact fun h => (inv.cname_mark _ (hr v hv hmem)).2 h.symm
      · rcases hm with rfl | rfl
        · exact fun h => (inv.cname_mark _ (inv.root_black hv)).1 h.symm
        · exact fun h => (inv.cname_mark _ (inv.root_black hv)).2 h.symm
    · rw [v.reroot_of_not_mem st.cname _ hmem]
  have hv := inv.bb_vertsPerm hb (e := e)
  funext x
  apply propext
  constructor
  · rintro ⟨w, hw, hx, hm⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp (hv.mem_iff.mp hw)
    exact ⟨v, hv', (darts v hv' x).mp hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mp)
      ((marks v hv' _ (Or.inr rfl)).mp)⟩
  · rintro ⟨v, hv', hx, hm⟩
    refine ⟨v.reroot st.cname (bbRoots st.S e v), hv.mem_iff.mpr (List.mem_map.mpr ⟨v, hv', rfl⟩),
      (darts v hv' x).mpr hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mpr) ((marks v hv' _ (Or.inr rfl)).mpr)⟩

include inv move hb in
/-- **The normal form is in the form of `BOData`** for the dart `e` of the bigon on the shore `L`, when the vertex of
`e` has a third dart. -/
theorem StateInv.bo_data (hs : st.C.shore e = false) (deg_x : st.S.left e ≠ st.S.right (facePerm st.S e)) :
    ∃ pl : BBPlan D, pl.e₁ = e ∧ BOData (st.boNorm e) pl := by
  obtain ⟨dsX, hX⟩ := inv.bb_recX hb move.1 deg_x
  obtain ⟨dsY, hY⟩ := inv.bb_recY hb (inv.bo_degY move hs)
  -- the outer face listed from `right e`
  obtain ⟨L₀, hL₀, hx₀⟩ := move.2.2.1
  have cyc₀ := (inv.records.outerCycle L₀ hL₀).1
  have hk : boTurn st.S e L₀ = L₀.idxOf (st.S.right e) := by unfold boTurn; rw [ite_eq_left hx₀]
  have rot : L₀.drop (boTurn st.S e L₀) ++ L₀.take (boTurn st.S e L₀) = st.S.right e :: cutAt (st.S.right e) L₀ := by
    rw [hk, ← List.rotate_eq_drop_append_take (List.idxOf_lt_length_of_mem hx₀).le, rotate_idxOf_eq hx₀]
  have mem₂ : st.S.right (facePerm st.S e) ∈ cutAt (st.S.right e) L₀ :=
    move.second_mem_cutAt st.C cyc₀ hx₀ (move.parallel st.C inv.sel)
  have split := OuterBigonAt.cutAt_eq_sides mem₂
  have cycStart := cyc₀.cutAt_start hx₀
  rw [split] at cycStart
  obtain ⟨w₁, L₁, hA⟩ : ∃ w₁ L₁, OuterBigonAt.sideFirst st.S e L₀ = w₁ :: L₁ := by
    cases h : OuterBigonAt.sideFirst st.S e L₀ with
    | nil =>
        exfalso
        rw [h, List.nil_append] at cycStart
        have step := (show IsCycleList (facePerm st.S) ([] ++ st.S.right e :: st.S.right (facePerm st.S e) ::
          OuterBigonAt.sideSecond st.S e L₀) from cycStart).step_of_append
        apply deg_x
        rw [← step]
        show st.S.left e = st.S.left (st.S.right (st.S.right e))
        rw [st.C.pairInvolutive]
    | cons w₁ L₁ => exact ⟨w₁, L₁, rfl⟩
  obtain ⟨w₂, L₂, hB⟩ : ∃ w₂ L₂, OuterBigonAt.sideSecond st.S e L₀ = w₂ :: L₂ := by
    cases h : OuterBigonAt.sideSecond st.S e L₀ with
    | nil =>
        exfalso
        rw [h] at cycStart
        have last := cycStart.apply_getLast
        have hl : (st.S.right e :: (OuterBigonAt.sideFirst st.S e L₀ ++ [st.S.right (facePerm st.S e)])).getLast
            (List.cons_ne_nil _ _) = st.S.right (facePerm st.S e) := by simp
        rw [hl] at last
        apply inv.bo_degY move hs
        rw [← last]
        show st.S.left (facePerm st.S e) = st.S.left (st.S.right (st.S.right (facePerm st.S e)))
        rw [st.C.pairInvolutive]
    | cons w₂ L₂ => exact ⟨w₂, L₂, rfl⟩
  have hP : Piece.face (st.S.right e :: w₁ :: L₁ ++ st.S.right (facePerm st.S e) :: w₂ :: L₂) ∈
      (st.boNorm e).pieces := by
    show _ ∈ (st.boMid e).pieces.map (Piece.rotateBy (boTurn st.S e))
    refine List.mem_map.mpr ⟨Piece.face L₀, face_mem_of_mem_facePieces hL₀, ?_⟩
    show Piece.face (L₀.drop (boTurn st.S e L₀) ++ L₀.take (boTurn st.S e L₀)) = _
    rw [rot, split, hA, hB]
    rfl
  refine ⟨⟨e, dsX, dsY, (st.bbVX e).tree, (st.bbVY e).tree, st.bbVRest₂ e,
    (st.bbRerooted e).blacks.filter fun L => !listHas e L, w₁, L₁, w₂, L₂, fun _ => 0, fun _ => 0,
    [], [], [], [], []⟩, rfl, ⟨⟨?_, ?_, hs⟩, hP⟩⟩
  · exact congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl)
  · exact congrArg₂ List.cons (inv.bb_face hb move.1) rfl

end Norm

/-! ### The transition -/

section Move

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **An outer black bigon whose ends keep edges as a transition** (Lemma 14.9), at its dart on the
shore `L`: the outer face falls into its two sides, on four darts fewer, with one black face fewer and `q⁻¹` times the
value. -/
theorem bo_transition_keep (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : OuterBigonAt st.S st.C st.OuterP st.markedP e) (hb : st.C.faceColour e = true)
    (hs : st.C.shore e = false) (deg_x : st.S.left e ≠ st.S.right (facePerm st.S e)) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.boNorm hb
  have marks₁ := OState.MarksOnce.boNorm hst.inv hb hst.marks
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bo_data move hb hs deg_x
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BOData (st.boNorm e) pl ∧
      BBFresh Kt (st.boNorm e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.piece⟩, fresh⟩
  have move₁ : OuterBigonAt (st.boNorm e).S (st.boNorm e).C (st.boNorm e).OuterP (st.boNorm e).markedP pl.e₁ := by
    rw [OState.outerP_boNorm, OState.markedP_boNorm hst.inv hb, hple]
    exact move
  obtain ⟨U₁, U₂, V₁, V₂, ho, ho'⟩ := dat.outer_split inv₁ move₁ marks₁ fresh
  refine ⟨(move₁.cut (st.boNorm e).C).Dart, inferInstance, inferInstance,
    [(st.boNorm e).bbNextG pl Kt (move₁.cut (st.boNorm e).C) (st.boNorm e).whites ((st.boNorm e).boPieces pl Kt)
      ((st.boNorm e).boMap pl Kt (itemLegs U₂).length (itemLegs U₁).length (itemLegs V₂).length)], 1, ?_,
    fun s hs' => ?_, fun s hs' => ?_, fun m₁ m₂ => ?_⟩
  · have := (move₁.cut (st.boNorm e).C).card
    omega
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact ⟨inv₁.boNext dat move₁ laws marks₁ fresh ho (ho' _ _),
      OState.MarksOnce.boNext move₁ marks₁ ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.boNorm hst.roots) fun _ ht =>
        mem_tree_of_splitFace ((st.boNorm e).boSides_trees pl Kt) ht,
      hst.supply⟩
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [dat.bb_blacks_length, hst.inv.boNorm_blacks_length hb]
  · rw [pow_one, List.map_singleton, List.sum_singleton, ← OState.value_boNorm hst.inv hb laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ marks₁ fresh ho (ho' _ _))]

end Move

end SymPlGH.Decision.Even.Open
