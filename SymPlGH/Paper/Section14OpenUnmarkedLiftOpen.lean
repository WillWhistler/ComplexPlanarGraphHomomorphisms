module

public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv

/-!
# The lift has the invariant of the open induction

At a place for the marks (`LiftSpot`), the lift of an unmarked state with one outer face has the invariant of the
open induction (`OState.openInv_liftAt`).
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

section Lift

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

theorem liftAt_black (d : D) : (st.liftAt c).black d = st.black d := rfl

theorem liftAt_cornerItems_ne {d : D} (hd : d ≠ c) : (st.liftAt c).cornerItems d = st.cornerItems d := by
  unfold OState.cornerItems
  rw [liftAt_black]
  show (if st.black d = true then [Sum.inr (st.cname d)] else st.liftSeg c d) = _
  unfold OState.liftSeg
  rw [Function.update_of_ne hd]

include spot in
theorem liftAt_cornerItems_c :
    (st.liftAt c).cornerItems c = Sum.inr markOne :: Sum.inr markTwo :: st.seg c := by
  unfold OState.cornerItems
  rw [liftAt_black, spot.white]
  show st.liftSeg c c = _
  unfold OState.liftSeg
  rw [Function.update_self]

theorem map_cornerItems_of_not {l : List D} (hc : c ∉ l) :
    l.map (st.liftAt c).cornerItems = l.map st.cornerItems :=
  List.map_congr_left fun d hd => liftAt_cornerItems_ne fun e => hc (e ▸ hd)

include hu spot in
/-- **The contour of the root tree of the vertex of `c`, with the marks**: the two marks inserted between the same two
parts, in the tree and in the contour of the corners. -/
theorem LiftSpot.items_split {w : VRec D} (hw : w ∈ st.verts) (hcw : c ∈ w.ds) :
    ∃ P Q, w.tree.items = P ++ Q ∧ (st.liftTree w c).items = P ++ [Sum.inr markOne, Sum.inr markTwo] ++ Q ∧
      (w.ds.map (st.liftAt c).cornerItems).flatten = P ++ [Sum.inr markOne, Sum.inr markTwo] ++ Q := by
  have cyc := uinv_vert_cycle hu hw
  have hit := hu.items w hw
  have hcw' : st.cornerItems c = st.seg c := by unfold OState.cornerItems; rw [spot.white]; rfl
  rcases vert_around cyc hcw with ⟨hroot, B, hB⟩ | ⟨hroot, A, B, hAB⟩
  · have hcB : c ∉ B := by
      have := cyc.nodup; rw [hB] at this; exact (List.nodup_cons.mp (List.nodup_cons.mp this).2).1
    refine ⟨[], st.seg c ++ (B.map st.cornerItems).flatten, ?_, ?_, ?_⟩
    · rw [hit, hB, List.map_cons, List.flatten_cons, hcw', List.nil_append]
    · unfold OState.liftTree
      rw [if_pos hroot]
      simp [CTree.items, CForest.items, hit, hB, hcw']
    · rw [hB, List.map_cons, List.flatten_cons, liftAt_cornerItems_c spot, map_cornerItems_of_not hcB]
      simp
  · set x := st.S.left c with hx
    set k := st.cname x with hk
    have hnd : (A ++ x :: c :: B).Nodup := by have := cyc.nodup; rw [hAB] at this; exact (List.nodup_cons.mp this).2
    have hxb : st.black x = true := by
      have h₁ := st.C.colour_at_next_vertex (st.S.left c)
      have h₂ := spot.white
      unfold OState.black at h₂ ⊢
      rw [hx, h₁, h₂]; rfl
    have hcx : st.cornerItems x = [Sum.inr k] := by unfold OState.cornerItems; rw [hxb]; rfl
    have hnot : ∀ d ∈ A ++ c :: B, ∀ i ∈ st.cornerItems d, i ≠ Sum.inr k := by
      intro d hd i hi e
      subst e
      unfold OState.cornerItems at hi
      cases hb : st.black d
      · rw [hb] at hi
        obtain ⟨n, hn⟩ := hu.seg_legs d hb _ (by simpa using hi)
        cases hn
      · rw [hb] at hi
        have hdk : st.cname d = k := (by simpa using hi : k = st.cname d).symm
        have := hu.cname_inj d x hb hxb hdk
        subst this
        rw [List.nodup_append] at hnd
        rcases List.mem_append.mp hd with hd | hd
        · exact hnd.2.2 _ hd _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp hd with hd | hd
          · exact (List.nodup_cons.mp hnd.2.1).1 (by rw [hd]; exact List.mem_cons_self)
          · exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_cons_of_mem _ hd)
    have hcA : c ∉ A := fun h => by
      rw [List.nodup_append] at hnd
      exact hnd.2.2 _ h _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    have hcB : c ∉ B := fun h => by
      rw [List.nodup_append] at hnd
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd.2.1).2).1 h
    have hxc : x ≠ c := fun e => by
      rw [List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1 (by rw [e]; exact List.mem_cons_self)
    refine ⟨(A.map st.cornerItems).flatten ++ [Sum.inr k], st.seg c ++ (B.map st.cornerItems).flatten, ?_, ?_, ?_⟩
    · rw [hit, hAB]; simp [hcx, hcw']
    · unfold OState.liftTree
      rw [if_neg hroot, CTree.items_substAt, hit, hAB]
      have e : ((A ++ x :: c :: B).map st.cornerItems).flatten =
          (A.map st.cornerItems).flatten ++ [Sum.inr k] ++ (st.seg c ++ (B.map st.cornerItems).flatten) := by
        simp [hcx, hcw']
      have hA : ((A.map st.cornerItems).flatten.flatMap fun i =>
          if i = Sum.inr k then (CTree.copy (.cons (.leaf k) (.cons (.leaf markOne) (.cons (.leaf markTwo) .nil)))).items
          else [i]) = (A.map st.cornerItems).flatten :=
        flatMap_replace_of_not k _ _ fun i hi => by
          obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hi
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
          exact hnot d (List.mem_append_left _ hd) i hil
      have hS : ((st.seg c ++ (B.map st.cornerItems).flatten).flatMap fun i =>
          if i = Sum.inr k then (CTree.copy (.cons (.leaf k) (.cons (.leaf markOne) (.cons (.leaf markTwo) .nil)))).items
          else [i]) = st.seg c ++ (B.map st.cornerItems).flatten :=
        flatMap_replace_of_not k _ _ fun i hi => by
          rcases List.mem_append.mp hi with hi | hi
          · exact hnot c (List.mem_append_right _ List.mem_cons_self) i (by rw [hcw']; exact hi)
          · obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hi
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
            exact hnot d (List.mem_append_right _ (List.mem_cons_of_mem _ hd)) i hil
      rw [e, List.flatMap_append, List.flatMap_append, hA, hS]
      simp [CTree.items, CForest.items]
      rw [if_pos rfl]
      simp
      rfl
    · rw [hAB]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        map_cornerItems_of_not hcA, map_cornerItems_of_not hcB, liftAt_cornerItems_c spot,
        liftAt_cornerItems_ne hxc, hcx]
      simp

end Lift

theorem OState.outerReading_face {st : OState D} {ds : List D} (hp : st.pieces = [.face ds]) :
    st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
  unfold Frame.outerReading
  show (match st.pieces with
    | [P] => afterMark (st.deco.pieceReading P) markOne
    | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
    | _ => []) = _
  rw [hp]
  rfl

section LiftInv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

theorem liftAt_verts_records :
    ((st.liftAt c).verts.map fun v => (v.root, v.ds)) = st.verts.map fun v => (v.root, v.ds) := by
  show ((st.verts.map fun v => if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).map
    fun v => (v.root, v.ds)) = _
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply]
  split <;> rfl

theorem itemLegs_marks (P Q : List Item) :
    itemLegs (P ++ [Sum.inr markOne, Sum.inr markTwo] ++ Q) = itemLegs (P ++ Q) := by
  simp only [itemLegs, List.filterMap_append, List.append_assoc]
  congr 1

theorem itemRights_marks (P Q : List Item) :
    itemRights (P ++ [Sum.inr markOne, Sum.inr markTwo] ++ Q) = itemRights P ++ [markOne, markTwo] ++ itemRights Q := by
  simp [itemRights, List.filterMap_append]

theorem itemRights_legs {l : List Item} (h : ∀ x ∈ l, ∃ n, x = Sum.inl n) : itemRights l = [] := by
  unfold itemRights
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨n, rfl⟩ := h x hx
  rfl

include hu hp spot in
/-- **The outer reading of the lift**: from just after the first mark, the second mark first and the first mark
last. -/
theorem LiftSpot.outerReading_lift : ∃ A B, (∀ x ∈ A ++ st.seg c ++ B, ∃ n, x = Sum.inl n) ∧
    st.deco.reading ds = A ++ st.seg c ++ B ∧
    (st.liftAt c).deco.reading ds = A ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B ∧
    (st.liftAt c).frame.outerReading = (Sum.inr markTwo :: (st.seg c ++ B)) ++ (A ++ [Sum.inr markOne]) := by
  obtain ⟨A, B, hrd, hrdL⟩ := spot.reading_split hu hp
  have hlegsA : ∀ x ∈ A ++ st.seg c ++ B, ∃ n, x = Sum.inl n := fun x hx =>
    uinv_outer_legs hu hp (by rw [hrd]; exact hx)
  refine ⟨A, B, hlegsA, hrd, hrdL, ?_⟩
  have hpL : (st.liftAt c).pieces = [.face ds] := hp
  rw [OState.outerReading_face hpL, hrdL]
  have hA : Sum.inr markOne ∉ A := fun h => by
    obtain ⟨n, hn⟩ := hlegsA _ (List.mem_append_left _ (List.mem_append_left _ h)); cases hn
  unfold afterMark
  have e : A ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B =
      A ++ (Sum.inr markOne :: (Sum.inr markTwo :: (st.seg c ++ B))) := by simp
  rw [e, List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
  have e₂ : A ++ (Sum.inr markOne :: (Sum.inr markTwo :: (st.seg c ++ B))) =
      (A ++ [Sum.inr markOne]) ++ (Sum.inr markTwo :: (st.seg c ++ B)) := by simp
  rw [e₂, show A.length + 1 = (A ++ [Sum.inr markOne]).length by simp, List.rotate_append_length_eq]

include hu hp spot in
/-- **The lift has the invariant of the open state.** -/
theorem OState.stateInv_liftAt : StateInv Kt letters decs PM (st.liftAt c) := by
  obtain ⟨pre, w, post, hv, hcw, hother⟩ := spot.vertex hu
  have hw : w ∈ st.verts := by rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  have hLv := liftAt_verts_eq hv hcw hother
  obtain ⟨P, Q, h₁, h₂, h₃⟩ := spot.items_split hu hw hcw
  have hpo : ∀ v ∈ pre ++ post, v ∈ st.verts := fun v h => by
    rw [hv]; rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have memL : ∀ v ∈ (st.liftAt c).verts, v ∈ pre ++ post ∨ v = ⟨w.root, w.ds, st.liftTree w c⟩ := by
    intro v h
    rw [hLv] at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_append_right _ h)
  have cyc := uinv_vert_cycle hu hw
  have hshore : st.C.shore w.root = false := by
    have same : st.S.left.SameCycle w.root c :=
      Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self (List.mem_cons_of_mem _ hcw))
    rw [← st.C.sameShore_of_sameVertex same]
    exact spot.shoreL
  have hlegs : (st.liftTree w c).legs = w.tree.legs := by
    rw [CTree.legs_eq_items, CTree.legs_eq_items, h₂, h₁]
    exact itemLegs_marks P Q
  have hR := spot.reading_split hu hp
  obtain ⟨A, B, hrd, hrdL⟩ := hR
  have hlegsA : ∀ x ∈ A ++ st.seg c ++ B, ∃ n, x = Sum.inl n := fun x hx =>
    uinv_outer_legs hu hp (by rw [hrd]; exact hx)
  refine
    { records := by
        rw [liftAt_verts_records]
        exact hu.records
      cname_inj := hu.cname_inj
      cname_mark := hu.cname_mark
      corners := hu.corners
      items := ?_
      seg_items := ?_
      tree_ok := ?_
      leaves_nodup := ?_
      marks_left := ?_
      fringe_ok := hu.fringe_ok
      piece_ok := by
        intro m t ht
        have : Piece.tree m t ∈ st.pieces := ht
        rw [hp] at this
        simp at this
      legs_nodup := hu.legs_nodup
      legs_obj := ?_
      region_mem := fun w' hw' => by
        rw [spot.inner_reading hu hp hw']
        exact hu.region_mem w' hw'
      inner_marks := fun w' hw' => by
        rw [spot.inner_reading hu hp hw']
        have hL : ∀ d ∈ w'.ds, st.C.faceColour d = false :=
          (hu.records.whiteCycle w'.ds (List.mem_map_of_mem hw')).2
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨n, hn⟩ := uinv_reading_legs hu hL h; cases hn
        · obtain ⟨n, hn⟩ := uinv_reading_legs hu hL h; cases hn
      pieces_shape := ?_
      outer_ok := ?_
      sel := ?_ }
  · intro v hv'
    rcases memL v hv' with h | rfl
    · rw [hu.items v (hpo v h)]
      exact congrArg List.flatten (map_cornerItems_of_not ((hother v h))).symm
    · exact h₂.trans h₃.symm
  · intro d hd x hx
    show (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo
    have hx' : x ∈ st.liftSeg c d := hx
    unfold OState.liftSeg at hx'
    by_cases e : d = c
    · subst e
      rw [Function.update_self] at hx'
      rcases List.mem_cons.mp hx' with h | h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (hu.seg_legs d hd x h)
    · rw [Function.update_of_ne e] at hx'
      exact Or.inl (hu.seg_legs d hd x hx')
  · intro v hv'
    rcases memL v hv' with h | rfl
    · exact hu.tree_ok v (hpo v h)
    · obtain ⟨t₁, t₂, t₃⟩ := hu.tree_ok w hw
      show (st.liftTree w c).WF _ letters ∧ (st.liftTree w c).word _ = st.legWord (st.liftTree w c).legs ∧
        (st.liftTree w c).DecsIn _
      rw [hlegs]
      unfold OState.liftTree
      split
      · refine ⟨⟨trivial, trivial, t₁, trivial⟩, ?_, ⟨trivial, trivial, t₃, trivial⟩⟩
        simp only [CTree.word, CForest.word, List.nil_append, List.append_nil]
        exact t₂
      · refine ⟨CTree.WF_substAt _ (s := .copy _) (by simp [CTree.WF, CForest.WF]) _ t₁, ?_,
          CTree.DecsIn_substAt _ _ (s := .copy _) (by simp [CTree.DecsIn, CForest.DecsIn]) _ t₃⟩
        have := CTree.wordLegs_substAt (letters := letters) st.ltr (st.cname (st.S.left c))
          (s := .copy (.cons (.leaf (st.cname (st.S.left c))) (.cons (.leaf markOne) (.cons (.leaf markTwo) .nil))))
          (K := Kt.strand (st.C.shore w.root)) (by simp [CTree.word, CForest.word, CTree.legs, CForest.legs])
          w.tree t₁ t₂
        have hl := hlegs
        unfold OState.liftTree at hl
        rw [if_neg (by assumption)] at hl
        exact this.trans (by rw [hl]; rfl)
  · have hr_p : ∀ j ∈ (pre ++ w :: post).flatMap (fun v => v.tree.leaves), j ≠ markOne ∧ j ≠ markTwo := by
      intro j hj
      obtain ⟨v, hv'', hj⟩ := List.mem_flatMap.mp hj
      have hvs : v ∈ st.verts := by rw [hv]; exact hv''
      exact ⟨uinv_leaf_ne_mark hu hvs hj (Or.inl rfl), uinv_leaf_ne_mark hu hvs hj (Or.inr rfl)⟩
    have hnd : ((pre ++ w :: post).flatMap fun v => v.tree.leaves).Nodup := by rw [← hv]; exact hu.leaves_nodup
    rw [hLv]
    have hwl : w.tree.leaves = itemRights P ++ itemRights Q := by
      rw [CTree.leaves_eq_items, h₁]; simp [itemRights, List.filterMap_append]
    have hll : (st.liftTree w c).leaves = itemRights P ++ [markOne, markTwo] ++ itemRights Q := by
      rw [CTree.leaves_eq_items, h₂]; exact itemRights_marks P Q
    have perm : ((pre ++ ⟨w.root, w.ds, st.liftTree w c⟩ :: post).flatMap fun v => v.tree.leaves).Perm
        (markOne :: markTwo :: ((pre ++ w :: post).flatMap fun v => v.tree.leaves)) := by
      simp only [List.flatMap_append, List.flatMap_cons, hll, hwl]
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    refine perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr
      ⟨fun h => (hr_p _ h).2 rfl, hnd⟩⟩)
    rcases List.mem_cons.mp h with h | h
    · exact markOne_ne_markTwo h
    · exact (hr_p _ h).1 rfl
  · intro v hv' hm
    rcases memL v hv' with h | rfl
    · rcases hm with hm | hm
      · exact absurd hm (uinv_items_ne_mark hu (hpo v h) (Or.inl rfl))
      · exact absurd hm (uinv_items_ne_mark hu (hpo v h) (Or.inr rfl))
    · exact hshore
  · show (st.liftAt c).objLegs.Perm st.legs
    have e : (st.liftAt c).objLegs = st.objLegs := by
      unfold OState.objLegs
      congr 2
      rw [hLv, hv]
      simp only [List.flatMap_append, List.flatMap_cons, hlegs]
    rw [e]
    exact hu.legs_obj
  · refine Or.inl ⟨.face ds, hp, ?_, ?_⟩
    · show Sum.inr markOne ∈ (st.liftAt c).deco.reading ds
      rw [hrdL]; simp
    · show Sum.inr markTwo ∈ (st.liftAt c).deco.reading ds
      rw [hrdL]; simp
  · obtain ⟨A', B', hl', hrd', hrdL', hor⟩ := spot.outerReading_lift hu hp
    unfold OState.OuterPlane
    have hpL : (st.liftAt c).pieces = [.face ds] := hp
    rw [hpL]
    refine ⟨0, fun _ => 1, (st.liftAt c).outerMap, ?_, ?_, ?_, fun l => by simp⟩
    · rw [hor]; simp; rfl
    · simpa [OState.legWord] using PM.unit
    · rw [List.drop_zero, OState.outerReading_legs hpL]
      have hleq : itemLegs ((st.liftAt c).deco.reading ds) = itemLegs (st.deco.reading ds) := by
        rw [hrdL', hrd']
        have := itemLegs_marks A' (st.seg c ++ B')
        simpa [List.append_assoc] using this
      have hmap : (st.liftAt c).outerMap = rotMap st.outerMap
          (legShift ((st.liftAt c).deco.reading ds)
            (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1))
          (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
        show st.liftMap c = _
        unfold OState.liftMap
        rw [hp]
        rfl
      rw [hmap, hleq]
      have hpl := hu.outer_plane (by rw [hp]; exact List.cons_ne_nil _ _)
      rw [OState.outerReading_legs hp] at hpl
      have hi := legShift_le ((st.liftAt c).deco.reading ds)
        (((st.liftAt c).deco.reading ds).idxOf (Sum.inr markOne) + 1)
      rw [hleq] at hi
      exact PlaneMaps.mem_rotMap PM hi (legShift_le _ _) hpl
  · have hmk : ∀ d, (st.liftAt c).markedP d ↔ d ∈ w.root :: w.ds := by
      intro d
      constructor
      · rintro ⟨v, hv', hd, hm⟩
        rcases memL v hv' with h | rfl
        · rcases hm with hm | hm
          · exact absurd hm (uinv_items_ne_mark hu (hpo v h) (Or.inl rfl))
          · exact absurd hm (uinv_items_ne_mark hu (hpo v h) (Or.inr rfl))
        · rcases hd with rfl | hd
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hd
      · intro hd
        refine ⟨⟨w.root, w.ds, st.liftTree w c⟩, by rw [hLv]; simp, ?_, Or.inl (by rw [h₂]; simp)⟩
        rcases List.mem_cons.mp hd with h | h
        · exact Or.inl h
        · exact Or.inr h
    exact
      { outerFace := hu.sel.outerFace
        outerWhite := hu.sel.outerWhite
        outerExists := hu.sel.outerExists
        outerUnique := hu.sel.outerUnique
        markedVertex := fun d => by
          rw [hmk, hmk]
          constructor
          · intro h
            change st.S.left d ∈ w.root :: w.ds at h
            have := cyc.apply_mem h
            simpa using this
          · intro h
            show st.S.left d ∈ w.root :: w.ds
            have := cyc.inv_apply_mem h
            simpa using this
        markedOuter := fun d hd => by
          rw [hmk] at hd
          refine ⟨st.S.left c, ?_, ds, mem_facePieces_of_eq hp, spot.outer⟩
          have h₁ : st.S.left.SameCycle d c :=
            Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem hd (List.mem_cons_of_mem _ hcw))
          exact h₁.trans ⟨1, by simp⟩
        twoMarks := fun a b _ ha hb _ => by
          rw [hmk] at ha hb
          exact Or.inl (Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem ha hb))
        plane := hu.sel.plane }

include hu hp spot in
/-- **The lift has the invariant of the open induction.** -/
theorem OState.openInv_liftAt : OpenInv Kt letters decs PM (st.liftAt c) := by
  refine ⟨OState.stateInv_liftAt hu hp spot, ?_, ?_, hu.supply⟩
  · obtain ⟨A, B, hl, -, -, hor⟩ := spot.outerReading_lift hu hp
    unfold OState.MarksOnce
    rw [hor]
    have hA : itemRights A = [] := itemRights_legs fun x hx => hl x (by simp [hx])
    have hB : itemRights (st.seg c ++ B) = [] := itemRights_legs fun x hx => hl x (by
      rcases List.mem_append.mp hx with h | h <;> simp [h])
    have e : itemRights ((Sum.inr markTwo :: (st.seg c ++ B)) ++ (A ++ [Sum.inr markOne])) = [markTwo, markOne] := by
      simp only [itemRights, List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr] at hA hB ⊢
      rw [hA, hB]
      rfl
    rw [e]
    exact List.Perm.swap _ _ _
  · intro t ht
    have : Piece.tree markTwo t ∈ st.pieces := ht
    rw [hp] at this
    simp at this

end LiftInv

end SymPlGH.Decision.Even.Open
