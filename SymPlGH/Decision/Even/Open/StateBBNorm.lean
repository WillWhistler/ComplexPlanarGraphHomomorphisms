module

public import SymPlGH.Decision.Even.Open.StateBBNext
public import SymPlGH.Decision.Even.Open.StateM2Normal
public import SymPlGH.Decision.Even.Open.StateMoveMarks

/-!
# The normal form for a black bigon

Lemma 14.9 (the shaded bigon), on the open state: a state with a black
bigon at `e` (`BigonAt` with a black face, `e` on the shore `L`) is brought into the form of `BBData` by re-rooting
the
two vertices of the bigon at the black corners after their white corners (`bbRoots`), listing the two records first,
the bigon first among the black faces from `e`, and the two opposite faces first among the inner white faces, each
listed to end at the far end of its bigon edge (`OState.bbNorm`). The normal form keeps the value, the invariant, the
marks and the tree pieces (`OState.value_bbNorm`, `StateInv.bbNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Cycle lists ending in given darts -/

/-- **The dart before a dart of a cycle list**: in `r :: L ++ y :: M`, a dart `x ≠ r` moved to `y` ends `L`. -/
theorem IsCycleList.pred_last {α : Type} {p : Equiv.Perm α} {r y : α} {L M : List α}
    (h : IsCycleList p (r :: L ++ y :: M)) {x : α} (hx : p x = y) (hxr : x ≠ r) : ∃ L', L = L' ++ [x] := by
  have ne : (r :: L) ≠ [] := List.cons_ne_nil _ _
  have e : r :: L ++ y :: M = (r :: L).dropLast ++ (r :: L).getLast ne :: y :: M := by
    conv_lhs => rw [← List.dropLast_append_getLast ne]
    simp
  rw [e] at h
  have hg : (r :: L).getLast ne = x := p.injective (h.step_of_append.trans hx.symm)
  cases L with
  | nil =>
      simp only [List.getLast_singleton] at hg
      exact absurd hg.symm hxr
  | cons z L =>
      refine ⟨(z :: L).dropLast, ?_⟩
      rw [List.getLast_cons (List.cons_ne_nil z L)] at hg
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil z L), hg]

/-- **A cycle list from `r` ends with `a, b, c`** when `p` moves `a` to `b`, `b` to `c` and `c` back to `r`. -/
theorem IsCycleList.tail3 {α : Type} {p : Equiv.Perm α} {r a b c : α} {l : List α} (h : IsCycleList p (r :: l))
    (hab : p a = b) (hbc : p b = c) (hcr : p c = r) (har : a ≠ r) (hbr : b ≠ r) (hcr' : c ≠ r) :
    ∃ l', l = l' ++ [a, b, c] := by
  obtain ⟨l₁, rfl⟩ : ∃ l₁, l = l₁ ++ [c] := by
    have hg : (r :: l).getLast (List.cons_ne_nil r l) = c := p.injective (h.apply_getLast.trans hcr.symm)
    cases l with
    | nil =>
        simp only [List.getLast_singleton] at hg
        exact absurd hg.symm hcr'
    | cons z l =>
        refine ⟨(z :: l).dropLast, ?_⟩
        rw [List.getLast_cons (List.cons_ne_nil z l)] at hg
        conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil z l), hg]
  obtain ⟨l₂, rfl⟩ := IsCycleList.pred_last (L := l₁) (M := []) (by simpa using h) hbc hbr
  obtain ⟨l₃, rfl⟩ := IsCycleList.pred_last (L := l₂) (M := [c]) (by simpa using h) hab har
  exact ⟨l₃, by simp⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The normal form -/

/-- **The roots chosen for a black bigon at `e`**: the vertex of `e` at `left⁻¹ h₂`, the vertex of `φ e` at
`left⁻¹ h₁`, every other vertex at its root. -/
def bbRoots (S : PermutationSystem D) (e : D) (v : VRec D) : D :=
  if e ∈ v.root :: v.ds then S.left⁻¹ (S.left⁻¹ (S.right (facePerm S e)))
  else if facePerm S e ∈ v.root :: v.ds then S.left⁻¹ (S.left⁻¹ (S.right e)) else v.root

/-- The amount by which a white face list is rotated to end at `right e` or at `right (φ e)`. -/
def bbTurn (S : PermutationSystem D) (e : D) (L : List D) : ℕ :=
  if S.right e ∈ L then L.idxOf (S.right e) + 1
  else if S.right (facePerm S e) ∈ L then L.idxOf (S.right (facePerm S e)) + 1 else 0

/-- The amount by which a black face list is rotated to start at `e`. -/
def bbBlackTurn (e : D) (L : List D) : ℕ := if listHas e L = true then L.idxOf e else 0

namespace OState

variable (st : OState D) (e : D)

/-- The state with its records re-rooted for a black bigon at `e`. -/
def bbRerooted : OState D := st.reroot (bbRoots st.S e)

/-- A record used when no record holds a dart. -/
def bbVDflt : VRec D := ⟨e, [], .leaf 0⟩

/-- The record of `x`, the vertex of `e`. -/
def bbVX : VRec D := pick (st.bbRerooted e).verts (recordHas e) (bbVDflt e)

/-- The records other than `x`. -/
def bbVRest₁ : List (VRec D) := (st.bbRerooted e).verts.filter fun v => !recordHas e v

/-- The record of `y`, the vertex of `φ e`. -/
def bbVY : VRec D := pick (st.bbVRest₁ e) (recordHas (facePerm st.S e)) (bbVDflt e)

/-- The records other than `x` and `y`. -/
def bbVRest₂ : List (VRec D) := (st.bbVRest₁ e).filter fun v => !recordHas (facePerm st.S e) v

/-- The bigon among the black faces. -/
def bbBface : List D := pick (st.bbRerooted e).blacks (listHas e) []

/-- The black faces, the bigon first and listed from `e`. -/
def bbBlacksN : List (List D) :=
  (st.bbBface e).rotate ((st.bbBface e).idxOf e) :: (st.bbRerooted e).blacks.filter fun L => !listHas e L

/-- The inner white faces, each face holding `right e` or `right (φ e)` listed to end there. -/
def bbWs : List (WRec D) :=
  (st.bbRerooted e).whites.map fun w => w.rotate (st.bbRerooted e).deco (bbTurn st.S e w.ds)

/-- A face record used when no face holds a dart. -/
def bbWDflt : WRec D := ⟨[], fun _ => 0⟩

/-- The face `W₁` of `right e`. -/
def bbW₁ : WRec D := pick (st.bbWs e) (fun w => listHas (st.S.right e) w.ds) bbWDflt

/-- The inner white faces other than `W₁`. -/
def bbWRest₁ : List (WRec D) := (st.bbWs e).filter fun w => !listHas (st.S.right e) w.ds

/-- The face `W₂` of `right (φ e)`. -/
def bbW₂ : WRec D := pick (st.bbWRest₁ e) (fun w => listHas (st.S.right (facePerm st.S e)) w.ds) bbWDflt

/-- The inner white faces other than `W₁` and `W₂`. -/
def bbWRest₂ : List (WRec D) := (st.bbWRest₁ e).filter fun w => !listHas (st.S.right (facePerm st.S e)) w.ds

/-- **The normal form of a state for a black bigon at `e`.** -/
def bbNorm : OState D :=
  (st.bbRerooted e).withRecords (st.bbVX e :: st.bbVY e :: st.bbVRest₂ e) (st.bbBlacksN e)
    (st.bbW₁ e :: st.bbW₂ e :: st.bbWRest₂ e)

end OState

/-! ### Colours around a black bigon -/

/-- Along the inverse rotation the corners alternate in colour. -/
theorem OState.black_left (st : OState D) (x : D) : st.black (st.S.left x) = !st.black x := by
  unfold OState.black
  exact st.C.colour_at_next_vertex (st.S.left x)

/-- The corner two steps before a dart along the rotation has the colour of the face of that dart. -/
theorem OState.black_inv_inv (st : OState D) (x : D) : st.black (st.S.left⁻¹ (st.S.left⁻¹ x)) = !st.C.faceColour x := by
  have h := st.C.colour_at_next_vertex (st.S.left⁻¹ x)
  rw [show st.S.left (st.S.left⁻¹ x) = x by simp] at h
  unfold OState.black
  rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ x)) = st.S.left⁻¹ x by simp, h, Bool.not_not]

section Colours

variable {st : OState D} {e : D} (hb : st.C.faceColour e = true)

include hb in
/-- The roots chosen for a black bigon are black corners. -/
theorem bb_roots_black : st.black (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e)))) = true ∧
    st.black (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e))) = true := by
  rw [OState.black_inv_inv, OState.black_inv_inv, st.C.colourAcrossEdge, st.C.colourAcrossEdge,
    st.C.colourAtFace, hb]
  exact ⟨rfl, rfl⟩

end Colours

/-- **The vertex of `e` has a third dart** at a black bigon whose opposite faces differ: else the face of `right e`
would continue to `right (φ e)`. -/
theorem BigonAt.deg_x {st : OState D} {e : D} (move : BigonAt st.S st.OuterP e) :
    st.S.left e ≠ st.S.right (facePerm st.S e) := fun h =>
  move.2.2 ⟨1, by
    rw [zpow_one]
    show st.S.left (st.S.right (st.S.right e)) = _
    rw [st.C.pairInvolutive, h]⟩

/-- **The vertex of `φ e` has a third dart** at a black bigon whose opposite faces differ. -/
theorem BigonAt.deg_y {st : OState D} {e : D} (move : BigonAt st.S st.OuterP e) :
    st.S.left (facePerm st.S e) ≠ st.S.right e := fun h =>
  move.2.2 (Equiv.Perm.SameCycle.symm ⟨1, by
    rw [zpow_one]
    show st.S.left (st.S.right (st.S.right (facePerm st.S e))) = _
    rw [st.C.pairInvolutive, h]⟩)

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D} (move : BigonAt st.S st.OuterP e)
  (hb : st.C.faceColour e = true)

include inv hb in
/-- The chosen roots are black corners. -/
theorem StateInv.bb_roots_ok : ∀ v ∈ st.verts, bbRoots st.S e v ∈ v.ds → st.black (bbRoots st.S e v) = true := by
  intro v hv _
  unfold bbRoots
  split_ifs
  · exact (bb_roots_black hb).1
  · exact (bb_roots_black hb).2
  · exact inv.root_black hv

include inv hb in
/-- The state re-rooted for a black bigon keeps the invariant. -/
theorem StateInv.bbRerooted : StateInv Kt letters decs PM (st.bbRerooted e) := inv.reroot (inv.bb_roots_ok hb)

include inv hb in
/-- The state re-rooted for a black bigon keeps the value. -/
theorem OState.value_bbRerooted (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.bbRerooted e).value Kt m₁ m₂ = st.value Kt m₁ m₂ :=
  OState.value_reroot inv (inv.bb_roots_ok hb) laws m₁ m₂

/-- The two darts of the bigon lie at distinct vertices. -/
theorem bb_apart (st : OState D) (e : D) : ¬ st.S.left.SameCycle e (facePerm st.S e) := fun h =>
  st.C.mate_at_differentVertex e (h.trans ⟨-1, by simp [facePerm]⟩)

include inv hb in
/-- **The two records of the bigon** in the re-rooted state: each is the only record holding its dart. -/
theorem StateInv.bb_vpicks :
    (st.bbRerooted e).verts.filter (recordHas e) = [st.bbVX e] ∧
    (st.bbVRest₁ e).filter (recordHas (facePerm st.S e)) = [st.bbVY e] := by
  have inv₁ := inv.bbRerooted hb
  have nd := inv₁.verts_nodup
  have sub₁ : ∀ v ∈ st.bbVRest₁ e, v ∈ (st.bbRerooted e).verts := fun v hv => (List.mem_filter.mp hv).1
  refine ⟨(pick_spec (OState.bbVDflt e) nd (inv₁.record_exists _) fun v hv w hw => inv₁.record_unique v hv w hw).1,
    ?_⟩
  obtain ⟨v, hv, hve⟩ := inv₁.record_exists (facePerm st.S e)
  have hv₁ : v ∈ st.bbVRest₁ e := List.mem_filter.mpr ⟨hv, by
    cases h : recordHas e v
    · rfl
    · exact absurd (inv₁.record_sameCycle hv h hve) (bb_apart st e)⟩
  exact (pick_spec (OState.bbVDflt e) (nd.filter _) ⟨v, hv₁, hve⟩
    fun v hv w hw => inv₁.record_unique v (sub₁ v hv) w (sub₁ w hw)).1

include inv hb in
/-- The records of the normal form are a permutation of the re-rooted records. -/
theorem StateInv.bb_vertsPerm : (st.bbVX e :: st.bbVY e :: st.bbVRest₂ e).Perm (st.bbRerooted e).verts := by
  obtain ⟨h₁, h₂⟩ := inv.bb_vpicks hb
  exact ((perm_of_filter_eq h₁).trans ((perm_of_filter_eq h₂).cons _)).symm

include inv hb in
/-- The black faces of the normal form are the re-rooted ones, reordered, the bigon rotated. -/
theorem StateInv.bb_blacksPerm :
    (st.bbBlacksN e).Perm ((st.bbRerooted e).blacks.map fun L => L.rotate (bbBlackTurn e L)) := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨nd, uniq⟩ := inv₁.blacks_unique
  obtain ⟨L, hL, heL⟩ := inv₁.mem_blacks_of_colour hb
  obtain ⟨hF, -, hFb⟩ := pick_spec (p := listHas e) ([] : List D) nd ⟨L, hL, by simpa [listHas] using heL⟩
    fun v hv w hw hx hy => uniq v hv w hw (by simpa [listHas] using hx) (by simpa [listHas] using hy)
  have eq : st.bbBlacksN e = (st.bbBface e :: (st.bbRerooted e).blacks.filter fun L => !listHas e L).map
      fun L => L.rotate (bbBlackTurn e L) := by
    unfold OState.bbBlacksN
    rw [List.map_cons]
    congr 1
    · have hFb' : listHas e (st.bbBface e) = true := hFb
      simp only [bbBlackTurn]
      rw [ite_eq_left hFb']
    · symm
      refine (List.map_congr_left fun L hL => ?_).trans (List.map_id _)
      have hno : listHas e L = false := by simpa using (List.mem_filter.mp hL).2
      simp only [bbBlackTurn, hno, id]
      exact List.rotate_zero L
  rw [eq]
  exact ((perm_of_filter_eq hF).map _).symm

include inv in
/-- A white dart off the outer faces lies on an inner white face. -/
theorem StateInv.bb_white_face {x : D} (hx : st.C.faceColour x = false) (hout : ¬ st.OuterP x) :
    ∃ w ∈ st.whites, x ∈ w.ds := by
  have cover := inv.records.face_cover x
  rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    have := (inv.records.blackCycle L hL).2 _ hxL
    rw [hx] at this
    exact absurd this (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    exact ⟨w, hw, hxL⟩
  · exact absurd (List.mem_flatten.mp h) hout
include inv in
/-- A dart lies on one inner white face only. -/
theorem StateInv.white_unique {x : D} : ∀ w ∈ st.whites, ∀ w' ∈ st.whites, x ∈ w.ds → x ∈ w'.ds → w = w' := by
  intro w hw w' hw' hx hx'
  have flat : (st.whites.map (·.ds)).flatten.Nodup := inv.face_parts.1
  have same : w.ds = w'.ds := eq_of_mem_of_flatten_nodup flat (List.mem_map.mpr ⟨w, hw, rfl⟩)
    (List.mem_map.mpr ⟨w', hw', rfl⟩) hx hx'
  have lists : (st.whites.map (·.ds)).Nodup := nodup_of_flatten_nodup flat fun L hL => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hL
    exact (inv.records.whiteCycle _ (List.mem_map.mpr ⟨u, hu, rfl⟩)).1.ne_nil
  exact List.inj_on_of_nodup_map lists hw hw' same

/-- A face record of `bbWs` is a rotated inner white face. -/
theorem OState.mem_bbWs {st : OState D} {e : D} {w : WRec D} (hw : w ∈ st.bbWs e) :
    ∃ w₀ ∈ st.whites, w = w₀.rotate st.deco (bbTurn st.S e w₀.ds) := by
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  exact ⟨w₀, hw₀, rfl⟩

variable (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e)))

include inv in
/-- Two records of `bbWs` holding one dart are equal. -/
theorem StateInv.bbWs_unique {x : D} : ∀ w ∈ st.bbWs e, ∀ w' ∈ st.bbWs e, listHas x w.ds = true →
    listHas x w'.ds = true → w = w' := by
  intro w hw w' hw' hx hx'
  obtain ⟨w₀, hw₀, rfl⟩ := OState.mem_bbWs hw
  obtain ⟨w₀', hw₀', rfl⟩ := OState.mem_bbWs hw'
  have h₁ : x ∈ w₀.ds := (WRec.rotate_ds_perm _ w₀ _).mem_iff.mp (by simpa [listHas] using hx)
  have h₂ : x ∈ w₀'.ds := (WRec.rotate_ds_perm _ w₀' _).mem_iff.mp (by simpa [listHas] using hx')
  rw [inv.white_unique w₀ hw₀ w₀' hw₀' h₁ h₂]

include hb in
/-- The two opposite faces are white. -/
theorem bb_mates_white : st.C.faceColour (st.S.right e) = false ∧
    st.C.faceColour (st.S.right (facePerm st.S e)) = false := by
  rw [st.C.colourAcrossEdge, st.C.colourAcrossEdge, st.C.colourAtFace, hb]
  exact ⟨rfl, rfl⟩

include inv in
/-- The rotated inner white faces are distinct. -/
theorem StateInv.bbWs_nodup : (st.bbWs e).Nodup := by
  have flat : (st.whites.map (·.ds)).flatten.Nodup := inv.face_parts.1
  have lists : (st.whites.map (·.ds)).Nodup := nodup_of_flatten_nodup flat fun L hL => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hL
    exact (inv.records.whiteCycle _ (List.mem_map.mpr ⟨u, hu, rfl⟩)).1.ne_nil
  have nd₀ : st.whites.Nodup := List.Nodup.of_map _ lists
  refine List.Nodup.map_on (fun w₀ hw₀ w₀' hw₀' heq => ?_) nd₀
  obtain ⟨x, hx⟩ :=
    List.exists_mem_of_ne_nil _ (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1.ne_nil
  have hx' : x ∈ (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds := (WRec.rotate_ds_perm _ w₀ _).mem_iff.mpr hx
  have heq' : w₀.rotate st.deco (bbTurn st.S e w₀.ds) = w₀'.rotate st.deco (bbTurn st.S e w₀'.ds) := heq
  rw [heq'] at hx'
  exact inv.white_unique w₀ hw₀ w₀' hw₀' hx ((WRec.rotate_ds_perm _ w₀' _).mem_iff.mp hx')

include inv move hb hout₁ hout₂ in
/-- **The two opposite faces** among the rotated inner white faces: each is the only one holding its dart. -/
theorem StateInv.bb_wpicks :
    (st.bbWs e).filter (fun w => listHas (st.S.right e) w.ds) = [st.bbW₁ e] ∧
    (st.bbWRest₁ e).filter (fun w => listHas (st.S.right (facePerm st.S e)) w.ds) = [st.bbW₂ e] := by
  obtain ⟨c₁, c₂⟩ := bb_mates_white hb
  have ndW := inv.bbWs_nodup (e := e)
  have rot : ∀ w₀ ∈ st.whites, w₀.rotate st.deco (bbTurn st.S e w₀.ds) ∈ st.bbWs e := fun w₀ hw₀ =>
    List.mem_map.mpr ⟨w₀, hw₀, rfl⟩
  have hasRot : ∀ (w₀ : WRec D) (x : D), listHas x (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds = listHas x w₀.ds :=
    fun w₀ x => by simp only [listHas, (WRec.rotate_ds_perm _ w₀ _).mem_iff]
  obtain ⟨w₁, hw₁, hx₁⟩ := inv.bb_white_face c₁ hout₁
  obtain ⟨w₂, hw₂, hx₂⟩ := inv.bb_white_face c₂ hout₂
  refine ⟨(pick_spec OState.bbWDflt ndW ⟨_, rot w₁ hw₁, by rw [hasRot]; exact decide_eq_true hx₁⟩
    fun v hv w hw => inv.bbWs_unique v hv w hw).1, ?_⟩
  have not₁ : st.S.right e ∉ w₂.ds := fun h =>
    move.2.2 ((inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₂, hw₂, rfl⟩)).1.sameCycle_of_mem h hx₂)
  have mem₂ : w₂.rotate st.deco (bbTurn st.S e w₂.ds) ∈ st.bbWRest₁ e := List.mem_filter.mpr ⟨rot w₂ hw₂, by
    rw [hasRot, show listHas (st.S.right e) w₂.ds = false from decide_eq_false not₁]
    rfl⟩
  exact (pick_spec OState.bbWDflt (ndW.filter _) ⟨_, mem₂, by rw [hasRot]; exact decide_eq_true hx₂⟩
    fun v hv w hw => inv.bbWs_unique v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1).1

include inv move hb hout₁ hout₂ in
/-- The inner white faces of the normal form are the rotated inner white faces, reordered. -/
theorem StateInv.bb_whitesPerm : (st.bbW₁ e :: st.bbW₂ e :: st.bbWRest₂ e).Perm ((st.bbRerooted e).whites.map
    fun w => w.rotate (st.bbRerooted e).deco (bbTurn st.S e w.ds)) := by
  obtain ⟨h₁, h₂⟩ := inv.bb_wpicks move hb hout₁ hout₂
  exact ((perm_of_filter_eq h₁).trans ((perm_of_filter_eq h₂).cons _)).symm

include inv move hb hout₁ hout₂ in
/-- **The normal form for a black bigon keeps the invariant.** -/
theorem StateInv.bbNorm : StateInv Kt letters decs PM (st.bbNorm e) :=
  (inv.bbRerooted hb).withRecords (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
    (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPerm move hb hout₁ hout₂)

include inv move hb hout₁ hout₂ in
/-- **The normal form for a black bigon keeps the value.** -/
theorem OState.value_bbNorm (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.bbNorm e).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.bbNorm
  rw [OState.value_withRecords _ Kt (inv.bb_vertsPerm hb) (bbBlackTurn e) (inv.bb_blacksPerm hb)
      (fun w => bbTurn st.S e w.ds) (inv.bb_whitesPerm move hb hout₁ hout₂),
    OState.value_bbRerooted inv hb laws]

/-- The normal form keeps each mark read once. -/
theorem OState.MarksOnce.bbNorm (h : st.MarksOnce) : (st.bbNorm e).MarksOnce :=
  (h.reroot _).withRecords _ _ _

/-- The normal form keeps the tree pieces. -/
theorem OState.RootsFirst.bbNorm (h : st.RootsFirst) : (st.bbNorm e).RootsFirst :=
  (h.reroot _).withRecords _ _ _

include inv hb in
/-- The normal form keeps the number of black faces. -/
theorem StateInv.bbNorm_blacks_length : (st.bbNorm e).blacks.length = st.blacks.length := by
  show (st.bbBlacksN e).length = _
  rw [(inv.bb_blacksPerm hb).length_eq, List.length_map]
  rfl

include inv hb in
/-- **The record of `x` in the normal form**: rooted at `left⁻¹ h₂`, listing `e`, `P_x` and `h₂` last, when `x` has a
third dart. -/
theorem StateInv.bb_recX (hB : TwoDartCycle (facePerm st.S) e) (deg_x : st.S.left e ≠ st.S.right (facePerm st.S e)) :
    ∃ dsX, st.bbVX e = ⟨st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e))),
    dsX ++ [e, st.S.right (facePerm st.S e), st.S.left⁻¹ (st.S.right (facePerm st.S e))], (st.bbVX e).tree⟩ := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨hv₁, -⟩ := inv.bb_vpicks hb
  have mem : st.bbVX e ∈ (st.bbRerooted e).verts.filter (recordHas e) := by rw [hv₁]; exact List.mem_cons_self
  obtain ⟨memX, hasX⟩ := List.mem_filter.mp mem
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp memX
  have he : e ∈ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at hasX
    simpa [recordHas] using hasX
  have two : st.S.left (st.S.right (facePerm st.S e)) = e := hB.second_to_first
  have le : st.S.left⁻¹ e = st.S.right (facePerm st.S e) := Equiv.Perm.inv_eq_iff_eq.mpr two.symm
  have cycV := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hrx : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e))) ∈ v.root :: v.ds := by
    have h₁ := cycV.apply_mem he
    rw [le] at h₁
    exact cycV.apply_mem (cycV.apply_mem h₁)
  have hroots : bbRoots st.S e v = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e))) := by
    unfold bbRoots
    rw [ite_eq_left he]
  have hroot : (st.bbVX e).root = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e))) := by
    rw [← hve, hroots]
    exact VRec.reroot_root st.cname hrx
  have cyc := inv₁.records.vertCycle ((st.bbVX e).root, (st.bbVX e).ds) (List.mem_map.mpr ⟨_, memX, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.bbVX e).root :: (st.bbVX e).ds) at cyc
  rw [hroot] at cyc
  -- the colours along the vertex
  have bx := (bb_roots_black hb).1
  have bh : st.black (st.S.left⁻¹ (st.S.right (facePerm st.S e))) = false := by
    have := st.black_left (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e))))
    rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right (facePerm st.S e)))) =
      st.S.left⁻¹ (st.S.right (facePerm st.S e)) by simp, bx] at this
    exact this
  have bre : st.black (st.S.right (facePerm st.S e)) = true := by
    have := st.black_left (st.S.left⁻¹ (st.S.right (facePerm st.S e)))
    rw [show st.S.left (st.S.left⁻¹ (st.S.right (facePerm st.S e))) = st.S.right (facePerm st.S e) by simp,
      bh] at this
    exact this
  have be : st.black e = false := by
    have := st.black_left (st.S.right (facePerm st.S e))
    rw [two, bre] at this
    exact this
  obtain ⟨dsX, hds⟩ := cyc.tail3 le rfl rfl
    (fun h => by rw [h, bx] at be; exact absurd be (by decide))
    (fun h => by
      have h' : st.S.left (st.S.left (st.S.right (facePerm st.S e))) = st.S.right (facePerm st.S e) := by
        conv_lhs => rw [h]
        simp
      rw [two] at h'
      exact deg_x h')
    (fun h => by rw [h, bx] at bh; exact absurd bh (by decide))
  refine ⟨dsX, ?_⟩
  have eta : st.bbVX e = ⟨(st.bbVX e).root, (st.bbVX e).ds, (st.bbVX e).tree⟩ := rfl
  rw [hroot, hds] at eta
  exact eta

include inv hb in
/-- **The record of `y` in the normal form**: rooted at `left⁻¹ h₁`, listing `φ e`, `Q_y` and `h₁` last, when `y` has
a third dart. -/
theorem StateInv.bb_recY (deg_y : st.S.left (facePerm st.S e) ≠ st.S.right e) :
    ∃ dsY, st.bbVY e = ⟨st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e)),
      dsY ++ [facePerm st.S e, st.S.right e, st.S.left⁻¹ (st.S.right e)], (st.bbVY e).tree⟩ := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨-, hv₂⟩ := inv.bb_vpicks hb
  have mem : st.bbVY e ∈ (st.bbVRest₁ e).filter (recordHas (facePerm st.S e)) := by
    rw [hv₂]; exact List.mem_cons_self
  obtain ⟨mem_r, hasY⟩ := List.mem_filter.mp mem
  obtain ⟨memY, notX⟩ := List.mem_filter.mp mem_r
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp memY
  have he : facePerm st.S e ∈ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at hasY
    simpa [recordHas] using hasY
  have hne : e ∉ v.root :: v.ds := by
    rw [← hve, VRec.reroot_has] at notX
    simpa [recordHas] using notX
  have le : st.S.left⁻¹ (facePerm st.S e) = st.S.right e := Equiv.Perm.inv_eq_iff_eq.mpr rfl
  have cycV := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hry : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e)) ∈ v.root :: v.ds := by
    have h₁ := cycV.apply_mem he
    rw [le] at h₁
    exact cycV.apply_mem (cycV.apply_mem h₁)
  have hroots : bbRoots st.S e v = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e)) := by
    unfold bbRoots
    rw [ite_eq_right hne, ite_eq_left he]
  have hroot : (st.bbVY e).root = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e)) := by
    rw [← hve, hroots]
    exact VRec.reroot_root st.cname hry
  have cyc := inv₁.records.vertCycle ((st.bbVY e).root, (st.bbVY e).ds) (List.mem_map.mpr ⟨_, memY, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.bbVY e).root :: (st.bbVY e).ds) at cyc
  rw [hroot] at cyc
  have by' := (bb_roots_black hb).2
  have bh : st.black (st.S.left⁻¹ (st.S.right e)) = false := by
    have := st.black_left (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e)))
    rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right e))) = st.S.left⁻¹ (st.S.right e) by simp, by'] at this
    exact this
  have bre : st.black (st.S.right e) = true := by
    have := st.black_left (st.S.left⁻¹ (st.S.right e))
    rw [show st.S.left (st.S.left⁻¹ (st.S.right e)) = st.S.right e by simp, bh] at this
    exact this
  have be : st.black (facePerm st.S e) = false := by
    have := st.black_left (st.S.right e)
    rw [bre] at this
    exact this
  obtain ⟨dsY, hds⟩ := cyc.tail3 le rfl rfl
    (fun h => by rw [h, by'] at be; exact absurd be (by decide))
    (fun h => by
      have h' : st.S.left (st.S.left (st.S.right e)) = st.S.right e := by
        conv_lhs => rw [h]
        simp
      exact deg_y h')
    (fun h => by rw [h, by'] at bh; exact absurd bh (by decide))
  refine ⟨dsY, ?_⟩
  have eta : st.bbVY e = ⟨(st.bbVY e).root, (st.bbVY e).ds, (st.bbVY e).tree⟩ := rfl
  rw [hroot, hds] at eta
  exact eta

include inv hb in
/-- **The bigon in the normal form** is listed from `e`. -/
theorem StateInv.bb_face (hB : TwoDartCycle (facePerm st.S) e) :
    (st.bbBface e).rotate ((st.bbBface e).idxOf e) = [e, facePerm st.S e] := by
  have inv₁ := inv.bbRerooted hb
  obtain ⟨nd, uniq⟩ := inv₁.blacks_unique
  obtain ⟨L, hL, heL⟩ := inv₁.mem_blacks_of_colour hb
  obtain ⟨-, hF, hFb⟩ := pick_spec (p := listHas e) ([] : List D) nd ⟨L, hL, by simpa [listHas] using heL⟩
    fun v hv w hw hx hy => uniq v hv w hw (by simpa [listHas] using hx) (by simpa [listHas] using hy)
  have he : e ∈ st.bbBface e := by
    have := hFb
    simp only [listHas, decide_eq_true_eq] at this
    exact this
  have cyc := (inv₁.records.blackCycle _ hF).1
  change IsCycleList (facePerm st.S) (st.bbBface e) at cyc
  rw [rotate_idxOf_eq he, (cyc.cutAt_start he).eq_pair hB.second_to_first fun h => hB.distinct h.symm]

include inv move hb hout₁ hout₂ in
/-- **The opposite faces in the normal form** end at the far ends of the bigon edges. -/
theorem StateInv.bb_opp : (∃ w₁ L₁, st.bbW₁ e = ⟨w₁ :: L₁ ++ [st.S.right e], (st.bbW₁ e).R⟩) ∧
    ∃ w₂ L₂, st.bbW₂ e = ⟨w₂ :: L₂ ++ [st.S.right (facePerm st.S e)], (st.bbW₂ e).R⟩ := by
  obtain ⟨hw₁, hw₂⟩ := inv.bb_wpicks move hb hout₁ hout₂
  have cut : ∀ (w₀ : WRec D), w₀ ∈ st.whites → ∀ x ∈ w₀.ds, facePerm st.S x ≠ x →
      bbTurn st.S e w₀.ds = w₀.ds.idxOf x + 1 →
      ∃ w L, (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds = w :: L ++ [x] := by
    intro w₀ hw₀ x hx hmove hk
    have cycW := (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)).1
    have lt : w₀.ds.idxOf x + 1 ≤ w₀.ds.length := List.idxOf_lt_length_of_mem hx
    have hds : (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds = cutAt x w₀.ds ++ [x] := by
      show w₀.ds.drop (bbTurn st.S e w₀.ds) ++ w₀.ds.take (bbTurn st.S e w₀.ds) = _
      rw [hk, ← List.rotate_eq_drop_append_take lt, rotate_idxOf_succ_eq hx]
    have ne : cutAt x w₀.ds ≠ [] := List.ne_nil_of_mem (mem_cutAt (cycW.apply_mem hx) hmove hx)
    obtain ⟨w, L, hwL⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨w, L, by rw [hds, hwL]⟩
  have m₁ : st.bbW₁ e ∈ (st.bbWs e).filter (fun w => listHas (st.S.right e) w.ds) := by
    rw [hw₁]; exact List.mem_cons_self
  have m₂ : st.bbW₂ e ∈ (st.bbWRest₁ e).filter (fun w => listHas (st.S.right (facePerm st.S e)) w.ds) := by
    rw [hw₂]; exact List.mem_cons_self
  obtain ⟨mW₁, has₁⟩ := List.mem_filter.mp m₁
  obtain ⟨mR, has₂⟩ := List.mem_filter.mp m₂
  obtain ⟨mW₂, not₁⟩ := List.mem_filter.mp mR
  obtain ⟨w₀, hw₀, e₁⟩ := OState.mem_bbWs mW₁
  obtain ⟨w₀', hw₀', e₂⟩ := OState.mem_bbWs mW₂
  rw [e₁] at has₁
  rw [e₂] at has₂ not₁
  have mem₁ : st.S.right e ∈ w₀.ds := (WRec.rotate_ds_perm _ w₀ _).mem_iff.mp (of_decide_eq_true has₁)
  have mem₂ : st.S.right (facePerm st.S e) ∈ w₀'.ds :=
    (WRec.rotate_ds_perm _ w₀' _).mem_iff.mp (of_decide_eq_true has₂)
  have nmem : st.S.right e ∉ w₀'.ds := fun h => by
    have : listHas (st.S.right e) (w₀'.rotate st.deco (bbTurn st.S e w₀'.ds)).ds = true :=
      decide_eq_true ((WRec.rotate_ds_perm _ w₀' _).mem_iff.mpr h)
    rw [this] at not₁
    exact absurd not₁ (by decide)
  have move₁ : facePerm st.S (st.S.right e) ≠ st.S.right e := fun h =>
    st.C.mate_at_differentVertex e ⟨1, by
      rw [zpow_one]
      have h' : st.S.left (st.S.right (st.S.right e)) = st.S.right e := h
      rw [st.C.pairInvolutive] at h'
      exact h'⟩
  have move₂ : facePerm st.S (st.S.right (facePerm st.S e)) ≠ st.S.right (facePerm st.S e) := fun h =>
    st.C.mate_at_differentVertex (facePerm st.S e) ⟨1, by
      rw [zpow_one]
      have h' : st.S.left (st.S.right (st.S.right (facePerm st.S e))) = st.S.right (facePerm st.S e) := h
      rw [st.C.pairInvolutive] at h'
      exact h'⟩
  obtain ⟨w₁, L₁, h₁⟩ := cut w₀ hw₀ _ mem₁ move₁ (by unfold bbTurn; rw [ite_eq_left mem₁])
  obtain ⟨w₂, L₂, h₂⟩ := cut w₀' hw₀' _ mem₂ move₂ (by unfold bbTurn; rw [ite_eq_right nmem, ite_eq_left mem₂])
  refine ⟨⟨w₁, L₁, ?_⟩, ⟨w₂, L₂, ?_⟩⟩
  · rw [e₁]
    have eta : w₀.rotate st.deco (bbTurn st.S e w₀.ds) =
        ⟨(w₀.rotate st.deco (bbTurn st.S e w₀.ds)).ds, (w₀.rotate st.deco (bbTurn st.S e w₀.ds)).R⟩ := rfl
    rw [h₁] at eta
    exact eta
  · rw [e₂]
    have eta : w₀'.rotate st.deco (bbTurn st.S e w₀'.ds) =
        ⟨(w₀'.rotate st.deco (bbTurn st.S e w₀'.ds)).ds, (w₀'.rotate st.deco (bbTurn st.S e w₀'.ds)).R⟩ := rfl
    rw [h₂] at eta
    exact eta

include inv move hb hout₁ hout₂ in
/-- **The normal form is in the form of `BBData`** for the dart `e` of the bigon on the shore `L`. -/
theorem StateInv.bb_data (hs : st.C.shore e = false) : ∃ pl : BBPlan D, pl.e₁ = e ∧ BBData (st.bbNorm e) pl := by
  obtain ⟨dsX, hX⟩ := inv.bb_recX hb move.1 move.deg_x
  obtain ⟨dsY, hY⟩ := inv.bb_recY hb move.deg_y
  obtain ⟨⟨w₁, L₁, hW₁⟩, ⟨w₂, L₂, hW₂⟩⟩ := inv.bb_opp move hb hout₁ hout₂
  refine ⟨⟨e, dsX, dsY, (st.bbVX e).tree, (st.bbVY e).tree, st.bbVRest₂ e,
    (st.bbRerooted e).blacks.filter fun L => !listHas e L, w₁, L₁, w₂, L₂, (st.bbW₁ e).R, (st.bbW₂ e).R,
    st.bbWRest₂ e, [], [], [], []⟩, rfl, ⟨?_, ?_, hs⟩, ?_⟩
  · exact congrArg₂ List.cons hX (congrArg₂ List.cons hY rfl)
  · exact congrArg₂ List.cons (inv.bb_face hb move.1) rfl
  · exact congrArg₂ List.cons hW₁ (congrArg₂ List.cons hW₂ rfl)

end Norm

end SymPlGH.Decision.Even.Open
