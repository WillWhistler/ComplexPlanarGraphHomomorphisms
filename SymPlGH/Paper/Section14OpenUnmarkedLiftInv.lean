module

public import SymPlGH.Paper.Section14OpenUnmarkedLift

/-!
# The lift has the marked invariant

At a white corner `c` of the outer face at a vertex of the shore `L` (`LiftSpot`), the lift of a state with the
invariant `UInv` has the invariant of the open induction (`OState.openInv_liftAt`): the vertex of `c` carries both
marks and is the only protected vertex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A place for the marks**: a white corner `c` whose angle lies in the outer face `ds`, at a vertex of the shore
`L`. -/
structure LiftSpot (st : OState D) (ds : List D) (c : D) : Prop where
  white : st.black c = false
  outer : st.S.left c ∈ ds
  shoreL : st.C.shore c = false

/-- Replacing the leaf `k` in a contour without the leaf `k` changes nothing. -/
theorem flatMap_replace_of_not (k : ℕ) (X : List Item) :
    ∀ l : List Item, (∀ i ∈ l, i ≠ Sum.inr k) → (l.flatMap fun i => if i = Sum.inr k then X else [i]) = l
  | [], _ => rfl
  | x :: l, h => by
      rw [List.flatMap_cons, if_neg (h x List.mem_cons_self),
        flatMap_replace_of_not k X l fun i hi => h i (List.mem_cons_of_mem _ hi)]
      rfl

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu in
/-- A dart of a listed white or outer face has a white corner at `right`. -/
theorem uinv_black_right_of_white {w' : D} (hw : st.C.faceColour w' = false) : st.black (st.S.right w') = false := by
  unfold OState.black
  have := st.C.colourAtFace w'
  rw [Equiv.Perm.mul_apply] at this
  rw [this, hw]

include hu in
/-- **Every item of the reading of a white face of the unmarked state is a leg.** -/
theorem uinv_reading_legs {L : List D} (hL : ∀ d ∈ L, st.C.faceColour d = false) {x : Item}
    (hx : x ∈ st.deco.reading L) : ∃ n, x = Sum.inl n := by
  rcases st.deco.mem_reading_seg hx with h | ⟨w', hw', hx'⟩
  · exact h
  · exact hu.seg_legs _ (uinv_black_right_of_white hu (hL w' hw')) x hx'

include hu in
/-- The contour of the corners of a vertex has no mark. -/
theorem uinv_cornerItems_ne_mark {d : D} {x : Item} (hx : x ∈ st.cornerItems d) {k : ℕ}
    (hk : k = markOne ∨ k = markTwo) : x ≠ Sum.inr k := by
  unfold OState.cornerItems at hx
  cases hb : st.black d
  · rw [hb] at hx
    obtain ⟨n, rfl⟩ := hu.seg_legs d hb x (by simpa using hx)
    simp
  · rw [hb] at hx
    have hx' : x = Sum.inr (st.cname d) := by simpa using hx
    rw [hx']
    have := hu.cname_mark d hb
    rcases hk with rfl | rfl
    · simpa using this.1
    · simpa using this.2

include hu in
/-- The leaves of the root trees are no marks. -/
theorem uinv_leaf_ne_mark {v : VRec D} (hv : v ∈ st.verts) {j : ℕ} (hj : j ∈ v.tree.leaves) {k : ℕ}
    (hk : k = markOne ∨ k = markTwo) : j ≠ k := by
  rintro rfl
  rw [CTree.leaves_eq_items, hu.items v hv] at hj
  obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hl
  have := uinv_cornerItems_ne_mark hu hxl hk
  cases x with
  | inl _ => simp at hxj
  | inr i => simp only [Sum.getRight?_inr, Option.some.injEq] at hxj; subst hxj; exact this rfl

include hu in
theorem uinv_items_ne_mark {v : VRec D} (hv : v ∈ st.verts) {k : ℕ} (hk : k = markOne ∨ k = markTwo) :
    Sum.inr k ∉ v.tree.items := fun h => uinv_leaf_ne_mark hu hv (OState.inr_mem_items h) hk rfl

/-- The face list of the only piece. -/
theorem mem_facePieces_of_eq (hp : st.pieces = [.face ds]) : ds ∈ facePieces st.pieces := by
  rw [hp]; exact List.mem_singleton_self ds

include hu hp in
theorem uinv_outer_white {d : D} (hd : d ∈ ds) : st.C.faceColour d = false :=
  (hu.records.outerCycle ds (mem_facePieces_of_eq hp)).2 d hd

include hu hp in
theorem uinv_outer_cycle : IsCycleList (facePerm st.S) ds :=
  (hu.records.outerCycle ds (mem_facePieces_of_eq hp)).1

include hu hp spot in
/-- The previous dart of the corner `c` in the outer face. -/
theorem LiftSpot.right_mem : st.S.right c ∈ ds := by
  have h := (uinv_outer_cycle hu hp).inv_apply_mem spot.outer
  have e : (facePerm st.S)⁻¹ (st.S.left c) = st.S.right c := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    show st.S.left c = st.S.left (st.S.right (st.S.right c))
    rw [st.C.pairInvolutive c]
  rwa [e] at h

include hu hp spot in
/-- **The outer reading reads the contents of `c` once**, between the same two parts before and after the lift. -/
theorem LiftSpot.reading_split : ∃ A B, st.deco.reading ds = A ++ st.seg c ++ B ∧
    (st.liftAt c).deco.reading ds = A ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B := by
  rw [OState.liftAt_deco]
  refine st.deco.reading_withSeg c _ (uinv_outer_cycle hu hp).nodup (spot.right_mem hu hp)
    (st.C.pairInvolutive c) fun w' _ e => ?_
  show w' = st.S.right c
  rw [← e]
  exact (st.C.pairInvolutive w').symm

include hu hp in
theorem uinv_outer_legs {x : Item} (hx : x ∈ st.deco.reading ds) : ∃ n, x = Sum.inl n :=
  uinv_reading_legs hu (fun d hd => uinv_outer_white hu hp hd) hx

include hu hp spot in
/-- An inner white face does not read the corner `c`. -/
theorem LiftSpot.inner_not {w : WRec D} (hw : w ∈ st.whites) : ∀ w' ∈ w.ds, st.deco.right w' ≠ c := by
  intro w' hw' e
  have cyc := (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have h₁ : facePerm st.S w' ∈ w.ds := cyc.apply_mem hw'
  have h₂ : facePerm st.S w' = st.S.left c := by
    show st.S.left (st.S.right w') = _
    rw [show st.S.right w' = c from e]
  rw [h₂] at h₁
  have hn := hu.records.faceNodup
  rw [List.flatten_append, List.flatten_append, List.append_assoc] at hn
  have hn' := (List.nodup_append.mp hn).2.1
  exact (List.nodup_append.mp hn').2.2 _ (List.mem_flatten.mpr ⟨w.ds, List.mem_map_of_mem hw, h₁⟩) _
    (List.mem_flatten.mpr ⟨ds, mem_facePieces_of_eq hp, spot.outer⟩) rfl

include hu hp spot in
theorem LiftSpot.inner_reading {w : WRec D} (hw : w ∈ st.whites) :
    (st.liftAt c).deco.reading w.ds = st.deco.reading w.ds := by
  rw [OState.liftAt_deco]
  exact st.deco.reading_withSeg_of_not c _ (spot.inner_not hu hp hw)

/-! ### The vertex of `c` -/

include hu spot in
/-- **The vertex of `c`**: its record, the only one listing `c`. -/
theorem LiftSpot.vertex : ∃ pre w post, st.verts = pre ++ w :: post ∧ c ∈ w.ds ∧
    ∀ v ∈ pre ++ post, c ∉ v.ds := by
  obtain ⟨pv, hpv, hcv⟩ := List.mem_flatMap.mp (hu.records.vertCover c)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpv
  have hcw : c ∈ w.ds := by
    rcases List.mem_cons.mp hcv with h | h
    · have := hu.records.rootBlack (w.root, w.ds) hpv
      simp only at h this
      rw [← h] at this
      have hwc := spot.white
      unfold OState.black at hwc
      exact absurd (this.symm.trans hwc) (by decide)
    · exact h
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hw
  refine ⟨pre, w, post, hsplit, hcw, fun v hv hcv' => ?_⟩
  have hn := hu.records.vertNodup
  rw [hsplit, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons] at hn
  rcases List.mem_append.mp hv with hv | hv
  · have h₁ := (List.nodup_append.mp hn).2.2
    exact h₁ c (List.mem_flatMap.mpr ⟨(v.root, v.ds), List.mem_map_of_mem hv, List.mem_cons_of_mem _ hcv'⟩) c
      (List.mem_append_left _ (List.mem_cons_of_mem _ hcw)) rfl
  · have h₂ := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2
    exact h₂ c (List.mem_cons_of_mem _ hcw) c
      (List.mem_flatMap.mpr ⟨(v.root, v.ds), List.mem_map_of_mem hv, List.mem_cons_of_mem _ hcv'⟩) rfl

theorem liftAt_verts_eq {pre post : List (VRec D)} {w : VRec D} (hv : st.verts = pre ++ w :: post) (hcw : c ∈ w.ds)
    (hother : ∀ v ∈ pre ++ post, c ∉ v.ds) :
    (st.liftAt c).verts = pre ++ ⟨w.root, w.ds, st.liftTree w c⟩ :: post := by
  show (st.verts.map fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) = _
  rw [hv, List.map_append, List.map_cons, if_pos hcw]
  congr 1
  · exact (List.map_congr_left fun v h => if_neg (hother v (List.mem_append_left _ h))).trans (List.map_id' _)
  · congr 1
    exact (List.map_congr_left fun v h => if_neg (hother v (List.mem_append_right _ h))).trans (List.map_id' _)

include hu in
theorem uinv_vert_cycle {w : VRec D} (hw : w ∈ st.verts) : IsCycleList st.S.left⁻¹ (w.root :: w.ds) :=
  hu.records.vertCycle (w.root, w.ds) (List.mem_map_of_mem hw)

/-- Two consecutive entries of a cycle list follow each other under the permutation. -/
theorem cycle_step {α : Type} {p : Equiv.Perm α} {A B : List α} {x y : α}
    (h : IsCycleList p (A ++ x :: y :: B)) : p x = y := by
  have hi : A.length < (A ++ x :: y :: B).length := by simp
  have e := h.2.2 A.length hi
  have hx : (A ++ x :: y :: B)[A.length] = x := by simp
  have hy : (A.length + 1) % (A ++ x :: y :: B).length = A.length + 1 := Nat.mod_eq_of_lt (by simp)
  simp only [hx, hy] at e
  rw [e]
  simp [List.getElem_append_right]

/-- **The darts of a vertex around `c`**: `c` follows the root, or the dart `left c` before it. -/
theorem vert_around {w : VRec D} (cyc : IsCycleList st.S.left⁻¹ (w.root :: w.ds)) (hcw : c ∈ w.ds) :
    (st.S.left c = w.root ∧ ∃ B, w.ds = c :: B) ∨
      (st.S.left c ≠ w.root ∧ ∃ A B, w.ds = A ++ st.S.left c :: c :: B) := by
  obtain ⟨A', B', hds⟩ := List.append_of_mem hcw
  rcases List.eq_nil_or_concat A' with rfl | ⟨A, x, rfl⟩
  · left
    have hds' : w.ds = c :: B' := by simpa using hds
    have cyc' : IsCycleList st.S.left⁻¹ ([] ++ w.root :: c :: B') := by
      rw [List.nil_append, ← hds']; exact cyc
    have h := cycle_step cyc'
    refine ⟨?_, B', hds'⟩
    rw [← h]
    exact st.S.left.apply_symm_apply w.root
  · right
    have hds' : w.ds = A ++ x :: c :: B' := by simp [hds]
    have cyc' : IsCycleList st.S.left⁻¹ ((w.root :: A) ++ x :: c :: B') := by
      rw [List.cons_append, ← hds']; exact cyc
    have h := cycle_step cyc'
    have hx : st.S.left c = x := by rw [← h]; exact st.S.left.apply_symm_apply x
    refine ⟨?_, A, B', by rw [hds', hx]⟩
    rw [hx]
    intro e
    have hnd := cyc.nodup
    rw [hds', List.nodup_cons] at hnd
    exact hnd.1 (by rw [← e]; simp)

end Facts

end SymPlGH.Decision.Even.Open
