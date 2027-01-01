module

public import SymPlGH.Decision.Even.Open.StateBBAbs

/-!
# A black bigon with one opposite face outer as a transition, and black bigons as transitions

Lemma 14.9 (the shaded bigon), on the open state: a state with a black
bigon at `e` (on the shore `L`) whose first opposite face, the face of `right e`, is outer is brought into the form of
`BBOut₁` by the normal form of `bbNorm` with only the face of `right (φ e)` first among the inner white faces, and the
outer faces listed to end at `right e` (`OState.bbNormO₁`); with the second opposite face outer, into the form of
`BBOut₂` (`OState.bbNormO₂`). The normal forms keep the value, the invariant, the marks, the tree pieces and the outer
darts. With the transitions of both positions and of both faces inner, every black bigon is a transition
(`bb_moveTransitions`): its two opposite faces are not both outer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (e : D)

/-- The records of the normal form with the first opposite face outer. -/
def bbMidO₁ : OState D :=
  (st.bbRerooted e).withRecords (st.bbVX e :: st.bbVY e :: st.bbVRest₂ e) (st.bbBlacksN e)
    (st.bbW₂ e :: st.bbWRest₂ e)

/-- **The normal form of a state for a black bigon at `e` whose first opposite face is outer.** -/
def bbNormO₁ : OState D := (st.bbMidO₁ e).withPieces ((st.bbMidO₁ e).pieces.map (Piece.rotateBy (bbTurn st.S e)))

/-- The records of the normal form with the second opposite face outer. -/
def bbMidO₂ : OState D :=
  (st.bbRerooted e).withRecords (st.bbVX e :: st.bbVY e :: st.bbVRest₂ e) (st.bbBlacksN e)
    (st.bbW₁ e :: st.bbWRest₁ e)

/-- **The normal form of a state for a black bigon at `e` whose second opposite face is outer.** -/
def bbNormO₂ : OState D := (st.bbMidO₂ e).withPieces ((st.bbMidO₂ e).pieces.map (Piece.rotateBy (bbTurn st.S e)))

end OState

/-- Rotating the outer face lists keeps the outer darts. -/
theorem OState.outerP_rotatePieces (st : OState D) (k : List D → ℕ) :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).OuterP = st.OuterP := by
  funext x
  apply propext
  show OuterListed (facePieces (st.pieces.map (Piece.rotateBy k))) x ↔ OuterListed (facePieces st.pieces) x
  rw [facePieces_rotateBy]
  constructor
  · rintro ⟨L', hL', hx⟩
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    obtain ⟨i, hi⟩ := rotate_drop_take L (k L)
    exact ⟨L, hL, List.mem_rotate.mp (hi ▸ hx)⟩
  · rintro ⟨L, hL, hx⟩
    obtain ⟨i, hi⟩ := rotate_drop_take L (k L)
    exact ⟨_, List.mem_map.mpr ⟨L, hL, rfl⟩, by rw [hi]; exact List.mem_rotate.mpr hx⟩

omit [Fintype D] in
/-- **A face list rotated to end at one of its darts** that the face walk moves. -/
theorem IsCycleList.exists_rotate_end {p : Equiv.Perm D} {L : List D} (cyc : IsCycleList p L) {x : D} (hx : x ∈ L)
    (hmove : p x ≠ x) : ∃ w L', L.drop (L.idxOf x + 1) ++ L.take (L.idxOf x + 1) = w :: L' ++ [x] := by
  have lt : L.idxOf x + 1 ≤ L.length := List.idxOf_lt_length_of_mem hx
  have ne : cutAt x L ≠ [] := List.ne_nil_of_mem (mem_cutAt (cyc.apply_mem hx) hmove hx)
  obtain ⟨w, L', hwL⟩ := List.exists_cons_of_ne_nil ne
  exact ⟨w, L', by rw [← List.rotate_eq_drop_append_take lt, rotate_idxOf_succ_eq hx, hwL]⟩

/-- The face walk moves the far end of every edge. -/
theorem OState.facePerm_right_ne (st : OState D) (x : D) : facePerm st.S (st.S.right x) ≠ st.S.right x := fun h =>
  st.C.mate_at_differentVertex x ⟨1, by
    rw [zpow_one]
    have h' : st.S.left (st.S.right (st.S.right x)) = st.S.right x := h
    rw [st.C.pairInvolutive] at h'
    exact h'⟩

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D} (move : BigonAt st.S st.OuterP e)
  (hb : st.C.faceColour e = true) (hout₁ : st.OuterP (st.S.right e))
  (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e)))

include inv hout₁ in
/-- No inner white face holds `right e`. -/
theorem StateInv.bb_none₁ : ∀ w ∈ st.whites, st.S.right e ∉ w.ds := fun w hw h => by
  obtain ⟨L, hL, hx⟩ := hout₁
  exact inv.face_parts.2.2.2 _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, h⟩)
    (List.mem_flatten.mpr ⟨L, hL, hx⟩)

include inv hout₁ in
/-- With the first opposite face outer the rotated inner white faces are all kept by the first filter. -/
theorem StateInv.bbWRest₁_eq : st.bbWRest₁ e = st.bbWs e := by
  unfold OState.bbWRest₁
  refine List.filter_eq_self.mpr fun w hw => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := OState.mem_bbWs hw
  have h : listHas (st.S.right e) (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds = false :=
    decide_eq_false fun h => inv.bb_none₁ hout₁ w₀ hw₀ ((WRec.rotate_ds_perm _ w₀ _).mem_iff.mp h)
  rw [h]
  rfl

include inv hb hout₁ hout₂ in
/-- The face `W₂` among the rotated inner white faces. -/
theorem StateInv.bb_wpick₂ :
    (st.bbWRest₁ e).filter (fun w => listHas (st.S.right (facePerm st.S e)) w.ds) = [st.bbW₂ e] := by
  obtain ⟨-, c₂⟩ := bb_mates_white hb
  have ndW := inv.bbWs_nodup (e := e)
  obtain ⟨w₂, hw₂, hx₂⟩ := inv.bb_white_face c₂ hout₂
  have mem₂ : w₂.rotate st.deco (bbTurn st.S e w₂.ds) ∈ st.bbWRest₁ e := by
    rw [inv.bbWRest₁_eq hout₁]
    exact List.mem_map.mpr ⟨w₂, hw₂, rfl⟩
  have has : listHas (st.S.right (facePerm st.S e)) (w₂.rotate st.deco (bbTurn st.S e w₂.ds)).ds = true :=
    decide_eq_true ((WRec.rotate_ds_perm _ w₂ _).mem_iff.mpr hx₂)
  exact (pick_spec OState.bbWDflt (ndW.filter _) ⟨_, mem₂, has⟩
    fun v hv w hw => inv.bbWs_unique v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1).1

include inv hb hout₁ hout₂ in
/-- The inner white faces of the normal form are the rotated inner white faces, reordered. -/
theorem StateInv.bb_whitesPermO₁ : (st.bbW₂ e :: st.bbWRest₂ e).Perm ((st.bbRerooted e).whites.map
    fun w => w.rotate (st.bbRerooted e).deco (bbTurn st.S e w.ds)) :=
  (perm_of_filter_eq (inv.bb_wpick₂ hb hout₁ hout₂)).symm.trans (List.Perm.of_eq (inv.bbWRest₁_eq hout₁))

include inv hb hout₁ hout₂ in
/-- The records of the normal form keep the invariant. -/
theorem StateInv.bbMidO₁ : StateInv Kt letters decs PM (st.bbMidO₁ e) :=
  (inv.bbRerooted hb).withRecords (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
    (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPermO₁ hb hout₁ hout₂)

include inv hb hout₁ hout₂ in
/-- **The normal form keeps the invariant.** -/
theorem StateInv.bbNormO₁ : StateInv Kt letters decs PM (st.bbNormO₁ e) :=
  (inv.bbMidO₁ hb hout₁ hout₂).rotatePieces (bbTurn st.S e)

include inv hb hout₁ hout₂ in
/-- **The normal form keeps the value.** -/
theorem OState.value_bbNormO₁ (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.bbNormO₁ e).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.bbNormO₁
  rw [OState.value_rotatePieces (inv.bbMidO₁ hb hout₁ hout₂), OState.bbMidO₁,
    OState.value_withRecords _ Kt (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
      (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPermO₁ hb hout₁ hout₂),
    OState.value_bbRerooted inv hb laws]

include inv hb hout₁ hout₂ in
/-- The normal form keeps each mark read once. -/
theorem OState.MarksOnce.bbNormO₁ (h : st.MarksOnce) : (st.bbNormO₁ e).MarksOnce :=
  ((h.reroot _).withRecords _ _ _).rotatePieces (inv.bbMidO₁ hb hout₁ hout₂) _

/-- The normal form keeps the tree pieces. -/
theorem OState.RootsFirst.bbNormO₁ (h : st.RootsFirst) : (st.bbNormO₁ e).RootsFirst :=
  ((h.reroot _).withRecords _ _ _).rotatePieces _

/-- The normal form keeps the outer darts. -/
theorem OState.outerP_bbNormO₁ : (st.bbNormO₁ e).OuterP = st.OuterP :=
  OState.outerP_rotatePieces (st.bbMidO₁ e) (bbTurn st.S e)

include inv hb in
/-- The normal form keeps the number of black faces. -/
theorem StateInv.bbNormO₁_blacks_length : (st.bbNormO₁ e).blacks.length = st.blacks.length := by
  show (st.bbBlacksN e).length = _
  rw [(inv.bb_blacksPerm hb).length_eq, List.length_map]
  rfl

include inv move hb hout₁ hout₂ in
/-- **The normal form is in the form of `BBOut₁`** for the dart `e` of the bigon on the shore `L`. -/
theorem StateInv.bb_dataO₁ (hs : st.C.shore e = false) :
    ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₁ (st.bbNormO₁ e) pl := by
  obtain ⟨dsX, hX⟩ := inv.bb_recX hb move.1 move.deg_x
  obtain ⟨dsY, hY⟩ := inv.bb_recY hb move.deg_y
  -- the face `W₂`
  have m₂ : st.bbW₂ e ∈ (st.bbWRest₁ e).filter (fun w => listHas (st.S.right (facePerm st.S e)) w.ds) := by
    rw [inv.bb_wpick₂ hb hout₁ hout₂]; exact List.mem_cons_self
  obtain ⟨mR, has₂⟩ := List.mem_filter.mp m₂
  rw [inv.bbWRest₁_eq hout₁] at mR
  obtain ⟨w₀, hw₀, e₂⟩ := OState.mem_bbWs mR
  rw [e₂] at has₂
  have mem₂ : st.S.right (facePerm st.S e) ∈ w₀.ds :=
    (WRec.rotate_ds_perm _ w₀ _).mem_iff.mp (of_decide_eq_true has₂)
  have nmem : st.S.right e ∉ w₀.ds := inv.bb_none₁ hout₁ w₀ hw₀
  have hk₂ : bbTurn st.S e w₀.ds = w₀.ds.idxOf (st.S.right (facePerm st.S e)) + 1 := by
    unfold bbTurn; rw [ite_eq_right nmem, ite_eq_left mem₂]
  obtain ⟨w₂, L₂, h₂⟩ := (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1.exists_rotate_end mem₂
    (st.facePerm_right_ne (facePerm st.S e))
  have hW₂ : st.bbW₂ e = ⟨w₂ :: L₂ ++ [st.S.right (facePerm st.S e)], (st.bbW₂ e).R⟩ := by
    rw [e₂]
    show (⟨w₀.ds.drop (bbTurn st.S e w₀.ds) ++ w₀.ds.take (bbTurn st.S e w₀.ds), _⟩ : WRec D) = _
    rw [hk₂, h₂]
    rfl
  -- the outer face `W₁`
  obtain ⟨L₀, hL₀, hx₀⟩ := hout₁
  have cyc₀ := (inv.records.outerCycle L₀ hL₀).1
  obtain ⟨w₁, L₁, h₁⟩ := cyc₀.exists_rotate_end hx₀ (st.facePerm_right_ne e)
  have hk₁ : bbTurn st.S e L₀ = L₀.idxOf (st.S.right e) + 1 := by unfold bbTurn; rw [ite_eq_left hx₀]
  have hP : Piece.face (w₁ :: L₁ ++ [st.S.right e]) ∈ (st.bbNormO₁ e).pieces := by
    show _ ∈ (st.bbMidO₁ e).pieces.map (Piece.rotateBy (bbTurn st.S e))
    refine List.mem_map.mpr ⟨Piece.face L₀, face_mem_of_mem_facePieces hL₀, ?_⟩
    show Piece.face (L₀.drop (bbTurn st.S e L₀) ++ L₀.take (bbTurn st.S e L₀)) = _
    rw [hk₁, h₁]
  refine ⟨⟨e, dsX, dsY, (st.bbVX e).tree, (st.bbVY e).tree, st.bbVRest₂ e,
    (st.bbRerooted e).blacks.filter fun L => !listHas e L, w₁, L₁, w₂, L₂, fun _ => 0, (st.bbW₂ e).R,
    st.bbWRest₂ e, [], [], [], []⟩, rfl, ⟨?_, ?_, hs⟩, ?_, hP⟩
  · exact congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl)
  · exact congrArg₂ List.cons (inv.bb_face hb move.1) rfl
  · exact congrArg₂ List.cons hW₂ rfl

end Norm

section Norm₂

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D} (move : BigonAt st.S st.OuterP e)
  (hb : st.C.faceColour e = true) (hout₁ : ¬ st.OuterP (st.S.right e))
  (hout₂ : st.OuterP (st.S.right (facePerm st.S e)))

include inv hb hout₁ in
/-- The face `W₁` among the rotated inner white faces. -/
theorem StateInv.bb_wpick₁ : (st.bbWs e).filter (fun w => listHas (st.S.right e) w.ds) = [st.bbW₁ e] := by
  obtain ⟨c₁, -⟩ := bb_mates_white hb
  have ndW := inv.bbWs_nodup (e := e)
  have rot : ∀ w₀ ∈ st.whites, w₀.rotate st.deco (bbTurn st.S e w₀.ds) ∈ st.bbWs e := fun w₀ hw₀ =>
    List.mem_map.mpr ⟨w₀, hw₀, rfl⟩
  obtain ⟨w₁, hw₁, hx₁⟩ := inv.bb_white_face c₁ hout₁
  have has : listHas (st.S.right e) (w₁.rotate st.deco (bbTurn st.S e w₁.ds)).ds = true :=
    decide_eq_true ((WRec.rotate_ds_perm _ w₁ _).mem_iff.mpr hx₁)
  exact (pick_spec OState.bbWDflt ndW ⟨_, rot w₁ hw₁, has⟩ fun v hv w hw => inv.bbWs_unique v hv w hw).1

include inv hb hout₁ in
/-- The inner white faces of the normal form with the second opposite face outer are the rotated inner white faces,
reordered. -/
theorem StateInv.bb_whitesPermO₂ : (st.bbW₁ e :: st.bbWRest₁ e).Perm ((st.bbRerooted e).whites.map
    fun w => w.rotate (st.bbRerooted e).deco (bbTurn st.S e w.ds)) :=
  (perm_of_filter_eq (inv.bb_wpick₁ hb hout₁)).symm

include inv hb hout₁ in
/-- The records of the normal form keep the invariant. -/
theorem StateInv.bbMidO₂ : StateInv Kt letters decs PM (st.bbMidO₂ e) :=
  (inv.bbRerooted hb).withRecords (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
    (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPermO₂ hb hout₁)

include inv hb hout₁ in
/-- **The normal form with the second opposite face outer keeps the invariant.** -/
theorem StateInv.bbNormO₂ : StateInv Kt letters decs PM (st.bbNormO₂ e) :=
  (inv.bbMidO₂ hb hout₁).rotatePieces (bbTurn st.S e)

include inv hb hout₁ in
/-- **The normal form with the second opposite face outer keeps the value.** -/
theorem OState.value_bbNormO₂ (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.bbNormO₂ e).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.bbNormO₂
  rw [OState.value_rotatePieces (inv.bbMidO₂ hb hout₁), OState.bbMidO₂,
    OState.value_withRecords _ Kt (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
      (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPermO₂ hb hout₁),
    OState.value_bbRerooted inv hb laws]

include inv hb hout₁ in
/-- The normal form with the second opposite face outer keeps each mark read once. -/
theorem OState.MarksOnce.bbNormO₂ (h : st.MarksOnce) : (st.bbNormO₂ e).MarksOnce :=
  ((h.reroot _).withRecords _ _ _).rotatePieces (inv.bbMidO₂ hb hout₁) _

/-- The normal form with the second opposite face outer keeps the tree pieces. -/
theorem OState.RootsFirst.bbNormO₂ (h : st.RootsFirst) : (st.bbNormO₂ e).RootsFirst :=
  ((h.reroot _).withRecords _ _ _).rotatePieces _

/-- The normal form with the second opposite face outer keeps the outer darts. -/
theorem OState.outerP_bbNormO₂ : (st.bbNormO₂ e).OuterP = st.OuterP :=
  OState.outerP_rotatePieces (st.bbMidO₂ e) (bbTurn st.S e)

include inv hb in
/-- The normal form with the second opposite face outer keeps the number of black faces. -/
theorem StateInv.bbNormO₂_blacks_length : (st.bbNormO₂ e).blacks.length = st.blacks.length := by
  show (st.bbBlacksN e).length = _
  rw [(inv.bb_blacksPerm hb).length_eq, List.length_map]
  rfl

include inv move hb hout₁ hout₂ in
/-- **The normal form is in the form of `BBOut₂`** for the dart `e` of the bigon on the shore `L`. -/
theorem StateInv.bb_dataO₂ (hs : st.C.shore e = false) :
    ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₂ (st.bbNormO₂ e) pl := by
  obtain ⟨dsX, hX⟩ := inv.bb_recX hb move.1 move.deg_x
  obtain ⟨dsY, hY⟩ := inv.bb_recY hb move.deg_y
  -- the face `W₁`
  have m₁ : st.bbW₁ e ∈ (st.bbWs e).filter (fun w => listHas (st.S.right e) w.ds) := by
    rw [inv.bb_wpick₁ hb hout₁]; exact List.mem_cons_self
  obtain ⟨mW, has₁⟩ := List.mem_filter.mp m₁
  obtain ⟨w₀, hw₀, e₁⟩ := OState.mem_bbWs mW
  rw [e₁] at has₁
  have mem₁ : st.S.right e ∈ w₀.ds := (WRec.rotate_ds_perm _ w₀ _).mem_iff.mp (of_decide_eq_true has₁)
  have hk₁ : bbTurn st.S e w₀.ds = w₀.ds.idxOf (st.S.right e) + 1 := by unfold bbTurn; rw [ite_eq_left mem₁]
  obtain ⟨w₁, L₁, h₁⟩ := (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1.exists_rotate_end mem₁
    (st.facePerm_right_ne e)
  have hW₁ : st.bbW₁ e = ⟨w₁ :: L₁ ++ [st.S.right e], (st.bbW₁ e).R⟩ := by
    rw [e₁]
    show (⟨w₀.ds.drop (bbTurn st.S e w₀.ds) ++ w₀.ds.take (bbTurn st.S e w₀.ds), _⟩ : WRec D) = _
    rw [hk₁, h₁]
    rfl
  -- the outer face `W₂`
  obtain ⟨L₀, hL₀, hx₀⟩ := hout₂
  have nx₀ : st.S.right e ∉ L₀ := fun h => inv.face_parts.2.2.2 _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨w₀, hw₀, rfl⟩, mem₁⟩) (List.mem_flatten.mpr ⟨L₀, hL₀, h⟩)
  obtain ⟨w₂, L₂, h₂⟩ := (inv.records.outerCycle L₀ hL₀).1.exists_rotate_end hx₀
    (st.facePerm_right_ne (facePerm st.S e))
  have hk₂ : bbTurn st.S e L₀ = L₀.idxOf (st.S.right (facePerm st.S e)) + 1 := by
    unfold bbTurn; rw [ite_eq_right nx₀, ite_eq_left hx₀]
  have hP : Piece.face (w₂ :: L₂ ++ [st.S.right (facePerm st.S e)]) ∈ (st.bbNormO₂ e).pieces := by
    show _ ∈ (st.bbMidO₂ e).pieces.map (Piece.rotateBy (bbTurn st.S e))
    refine List.mem_map.mpr ⟨Piece.face L₀, face_mem_of_mem_facePieces hL₀, ?_⟩
    show Piece.face (L₀.drop (bbTurn st.S e L₀) ++ L₀.take (bbTurn st.S e L₀)) = _
    rw [hk₂, h₂]
  refine ⟨⟨e, dsX, dsY, (st.bbVX e).tree, (st.bbVY e).tree, st.bbVRest₂ e,
    (st.bbRerooted e).blacks.filter fun L => !listHas e L, w₁, L₁, w₂, L₂, (st.bbW₁ e).R, fun _ => 0,
    st.bbWRest₁ e, [], [], [], []⟩, rfl, ⟨?_, ?_, hs⟩, ?_, hP⟩
  · exact congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl)
  · exact congrArg₂ List.cons (inv.bb_face hb move.1) rfl
  · exact congrArg₂ List.cons hW₁ rfl

end Norm₂

/-! ### The transition -/

section Move

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **A black bigon whose first opposite face is outer as a transition** (for Theorem 42.1), at its dart on the
shore `L`: the inner face is absorbed into the outer content, on four darts fewer, with one black face fewer and
`q⁻¹` times the value. -/
theorem bb_transition_out₁ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.bbNormO₁ hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₁ move hb hout₁ hout₂ hs
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₁ (st.bbNormO₁ e) pl ∧
      BBFresh Kt (st.bbNormO₁ e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩, fresh⟩
  have move₁ : BigonAt (st.bbNormO₁ e).S (st.bbNormO₁ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₁, hple]
    exact move
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  refine ⟨(move₁.cut (st.bbNormO₁ e).C).Dart, inferInstance, inferInstance,
    [(st.bbNormO₁ e).bbNextG pl Kt (move₁.cut (st.bbNormO₁ e).C) pl.restW ((st.bbNormO₁ e).bbPieces₁ pl)
      ((st.bbNormO₁ e).bbOuterMap₁ pl (itemLegs A).length)], 1, ?_, fun s hs' => ?_, fun s hs' => ?_,
    fun m₁ m₂ => ?_⟩
  · have := (move₁.cut (st.bbNormO₁ e).C).card
    omega
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact ⟨inv₁.bbOut₁ dat move₁ laws fresh ho (ho' _ _),
      OState.MarksOnce.bbOut₁ move₁ (OState.MarksOnce.bbNormO₁ hst.inv hb hout₁ hout₂ hst.marks) ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₁ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [dat.bb_blacks_length, hst.inv.bbNormO₁_blacks_length hb]
  · rw [pow_one, List.map_singleton, List.sum_singleton, ← OState.value_bbNormO₁ hst.inv hb hout₁ hout₂ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]

/-- **A black bigon whose second opposite face is outer as a transition** (for Theorem 42.1), at its dart on the
shore `L`: the inner face is absorbed into the outer content, on four darts fewer, with one black face fewer and
`q⁻¹` times the value. -/
theorem bb_transition_out₂ (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.bbNormO₂ hb hout₁
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_dataO₂ move hb hout₁ hout₂ hs
  obtain ⟨pl, hple, dat, fresh⟩ : ∃ pl : BBPlan D, pl.e₁ = e ∧ BBOut₂ (st.bbNormO₂ e) pl ∧
      BBFresh Kt (st.bbNormO₂ e) pl := by
    obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv₁ dat₀.toBBCore hst.supply
    exact ⟨{ pl₀ with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, hpl₀,
      ⟨⟨dat₀.verts, dat₀.blacks, dat₀.shoreX⟩, dat₀.whites, dat₀.piece⟩, fresh⟩
  have move₁ : BigonAt (st.bbNormO₂ e).S (st.bbNormO₂ e).OuterP pl.e₁ := by
    rw [OState.outerP_bbNormO₂, hple]
    exact move
  obtain ⟨A, B, ho, ho'⟩ := dat.outer_split inv₁ move₁ fresh
  refine ⟨(move₁.cut (st.bbNormO₂ e).C).Dart, inferInstance, inferInstance,
    [(st.bbNormO₂ e).bbNextG pl Kt (move₁.cut (st.bbNormO₂ e).C) pl.restW ((st.bbNormO₂ e).bbPieces₂ pl)
      ((st.bbNormO₂ e).bbOuterMap₂ pl (itemLegs A).length)], 1, ?_, fun s hs' => ?_, fun s hs' => ?_,
    fun m₁ m₂ => ?_⟩
  · have := (move₁.cut (st.bbNormO₂ e).C).card
    omega
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact ⟨inv₁.bbOut₂ dat move₁ laws fresh ho (ho' _ _),
      OState.MarksOnce.bbOut₂ move₁ (OState.MarksOnce.bbNormO₂ hst.inv hb hout₁ hst.marks) ho (ho' _ _),
      OState.RootsFirst.bbNextG (OState.RootsFirst.bbNormO₂ hst.roots) fun _ ht => mem_tree_of_replaceFace ht,
      hst.supply⟩
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [dat.bb_blacks_length, hst.inv.bbNormO₂_blacks_length hb]
  · rw [pow_one, List.map_singleton, List.sum_singleton, ← OState.value_bbNormO₂ hst.inv hb hout₁ laws,
      dat.toBBCore.value_bbNextG inv₁ move₁.bbCut laws fresh (dat.region inv₁ move₁ fresh ho (ho' _ _))]

/-- **Black bigons as transitions** (for Theorem 42.1): a black bigon is listed from its dart on the shore `L`, and
its two opposite faces are both inner, or one of them is outer. -/
theorem bb_moveTransitions (laws : KitLaws Kt letters decs) :
    MoveTransitions Kt (OpenInv Kt letters decs PM)
      fun st d => BigonAt st.S st.OuterP d ∧ st.C.faceColour d = true := by
  rintro D _ _ st hst d ⟨move, hb⟩
  obtain ⟨e, move', hb', hs⟩ : ∃ e, BigonAt st.S st.OuterP e ∧ st.C.faceColour e = true ∧
      st.C.shore e = false := by
    cases hsd : st.C.shore d
    · exact ⟨d, move, hb, hsd⟩
    · refine ⟨facePerm st.S d, move.next hst.inv.sel.outerFace, by rw [st.C.colourAtFace]; exact hb, ?_⟩
      show st.C.shore (st.S.left (st.S.right d)) = false
      rw [st.C.shoreAtVertex, st.C.shoreAcrossEdge, hsd, Bool.not_true]
  by_cases h₁ : st.OuterP (st.S.right e) <;> by_cases h₂ : st.OuterP (st.S.right (facePerm st.S e))
  · exact (hst.inv.bb_not_both_outer move' h₁ h₂).elim
  · exact bb_transition_out₁ laws hst move' hb' hs h₁ h₂
  · exact bb_transition_out₂ laws hst move' hb' hs h₁ h₂
  · exact bb_transition_inner laws hst move' hb' hs h₁ h₂

end Move

end SymPlGH.Decision.Even.Open
