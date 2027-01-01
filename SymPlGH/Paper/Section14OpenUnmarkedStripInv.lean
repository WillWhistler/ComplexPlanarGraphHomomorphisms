module

public import SymPlGH.Paper.Section14OpenUnmarkedStripValue

/-!
# The strip keeps the invariant without marks

A marked open state with the invariant and one face piece strips to a state with the invariant `UInv` of
Lemma 14.23 (`OState.uinv_strip`): the outer map read on the rotated outer reading is plane
(`PlaneMaps.mem_rotMap`), and with the marks gone no vertex is protected.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Plane maps on rotated legs -/

/-- **A plane map read on a rotation of its legs is plane.** -/
theorem PlaneMaps.mem_rotMap {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} {N : List ℕ} {i j : ℕ}
    (hi : i ≤ N.length) (hj : j ≤ N.length) {f : List ℕ → ℂ} (hf : PM.mem ((N.rotate j).map ltr) f) :
    PM.mem ((N.rotate i).map ltr) (rotMap f i j) := by
  set w := N.map ltr with hw
  have hwl : w.length = N.length := by rw [hw, List.length_map]
  have hj' : j ≤ w.length := by omega
  have hi' : i ≤ w.length := by omega
  rw [List.map_rotate, ← hw, List.rotate_eq_drop_append_take hj'] at hf
  have h₁ := PM.rot hf
  rw [List.take_append_drop] at h₁
  have h₁' : PM.mem w fun l => f (l.rotate j) := by
    refine PM.ext h₁ fun l hl => ?_
    have hl' : l.length = w.length := hl.length_eq.symm
    rw [List.length_take, Nat.min_eq_left hj', List.rotate_eq_drop_append_take (by omega)]
  have h₂ := PM.rot (u := w.take i) (v := w.drop i) (by rw [List.take_append_drop]; exact h₁')
  rw [List.map_rotate, ← hw, List.rotate_eq_drop_append_take hi']
  refine PM.ext h₂ fun l hl => ?_
  have hl' : l.length = (w.drop i ++ w.take i).length := hl.length_eq.symm
  simp only [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left hi'] at hl'
  unfold rotMap
  have e : l.length - i = (w.drop i).length := by rw [List.length_drop]; omega
  rw [List.rotate_eq_drop_append_take (l := l) (n := l.length - i) (by omega), e]

/-- **The outer map of one piece is plane on the whole outer reading.** -/
theorem OState.mem_outerMap_of_outerPlane {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit}
    {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {P : Piece D} (hp : st.pieces = [P]) (h : st.OuterPlane Kt PM) :
    PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap := by
  unfold OState.OuterPlane at h
  rw [hp] at h
  obtain ⟨k, g₁, g₂, -, h₁, h₂, hm⟩ := h
  set A := itemLegs st.frame.outerReading
  have hj := PM.juxt h₁ h₂
  have e : st.legWord (A.take k) ++ st.legWord (A.drop k) = st.legWord A := by
    unfold OState.legWord; rw [← List.map_append, List.take_append_drop]
  rw [e] at hj
  refine PM.ext hj fun l hl => ?_
  have hl' : l.length = A.length := by
    have := hl.length_eq.symm; unfold OState.legWord at this; rwa [List.length_map] at this
  rw [hm]
  unfold OState.legWord
  rw [List.length_map, List.length_take]
  rcases Nat.le_total k A.length with hk | hk
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right hk, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

/-! ### The trees of the strip -/

theorem flatMap_strip_items : ∀ l : List Item,
    (l.flatMap fun i => if i = Sum.inr markOne then (CTree.copy .nil).items else [i]).flatMap
      (fun i => if i = Sum.inr markTwo then (CTree.copy .nil).items else [i]) = l.filter notMark
  | [] => rfl
  | x :: l => by
      rw [List.flatMap_cons, List.flatMap_append, flatMap_strip_items l]
      by_cases h₁ : x = Sum.inr markOne
      · subst h₁; simp [CTree.items, CForest.items, notMark]
      · by_cases h₂ : x = Sum.inr markTwo
        · subst h₂; simp [CTree.items, CForest.items, notMark]
        · have hn : notMark x = true := by simp [notMark, h₁, h₂]
          rw [List.filter_cons_of_pos hn, ite_eq_right_iff.mpr (fun h => absurd h h₁)]
          simp [h₂]

theorem CTree.items_stripMarks (t : CTree) : t.stripMarks.items = t.items.filter notMark := by
  unfold CTree.stripMarks
  rw [CTree.items_substAt, CTree.items_substAt, flatMap_strip_items]

theorem CTree.legs_stripMarks (t : CTree) : t.stripMarks.legs = t.legs := by
  rw [CTree.legs_eq_items, CTree.legs_eq_items, CTree.items_stripMarks]
  exact itemLegs_filter_notMark t.items

theorem CTree.leaves_stripMarks_sublist (t : CTree) : t.stripMarks.leaves.Sublist t.leaves := by
  unfold CTree.stripMarks
  rw [leaves_substAt_nil, leaves_substAt_nil]
  exact (flatMap_ite_sublist _ _).trans (flatMap_ite_sublist _ _)

theorem CTree.WF_stripMarks {K : StrandKit} {letters : List ℕ} {t : CTree} (h : t.WF K letters) :
    t.stripMarks.WF K letters :=
  CTree.WF_substAt _ (s := .copy .nil) trivial _ (CTree.WF_substAt _ (s := .copy .nil) trivial _ h)

theorem CTree.DecsIn_stripMarks {ds : List ℕ} {t : CTree} (h : t.DecsIn ds) : t.stripMarks.DecsIn ds :=
  CTree.DecsIn_substAt ds _ (s := .copy .nil) trivial _ (CTree.DecsIn_substAt ds _ (s := .copy .nil) trivial _ h)

theorem CTree.word_stripMarks {K : StrandKit} {letters : List ℕ} (ltr : ℕ → Letter) {t : CTree}
    (hW : t.WF K letters) (h : t.word K = t.legs.map ltr) : t.stripMarks.word K = t.stripMarks.legs.map ltr := by
  unfold CTree.stripMarks
  exact CTree.wordLegs_substAt (letters := letters) ltr _ (s := .copy .nil) rfl _
    (CTree.WF_substAt _ (s := .copy .nil) trivial _ hW)
    (CTree.wordLegs_substAt (letters := letters) ltr _ (s := .copy .nil) rfl _ hW h)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The invariant of the strip -/

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

theorem OState.strip_black (d : D) : st.strip.black d = st.black d := rfl

theorem OState.strip_cornerItems (inv : StateInv Kt letters decs PM st) (d : D) :
    st.strip.cornerItems d = (st.cornerItems d).filter notMark := by
  unfold OState.cornerItems
  rw [OState.strip_black]
  cases hb : st.black d
  · rfl
  · have hm := inv.cname_mark d hb
    have hn : notMark (Sum.inr (st.cname d)) = true := by
      simp [notMark, hm.1, hm.2]
    show [Sum.inr (st.cname d)] = [Sum.inr (st.cname d)].filter notMark
    rw [List.filter_cons_of_pos hn, List.filter_nil]

theorem OState.strip_outerReading_legs {ds : List D} (hp : st.pieces = [.face ds]) :
    itemLegs st.strip.frame.outerReading = (itemLegs (st.deco.reading ds)).rotate
      (legShift ((st.deco.reading ds).filter notMark)
        (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1)) := by
  have hp' : st.strip.pieces = [.face ds] := hp
  have e₁ : st.strip.frame.outerReading = afterMark ((st.deco.reading ds).filter notMark) markOne := by
    unfold Frame.outerReading
    show (match st.strip.pieces with
      | [P] => afterMark (st.deco.stripSeg.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.stripSeg.pieceReading P₁) markOne ++
          afterMark (st.deco.stripSeg.pieceReading P₂) markTwo
      | _ => []) = _
    rw [hp']
    exact congrArg (fun r => afterMark r markOne) (st.deco.stripSeg_reading ds)
  rw [e₁]
  unfold afterMark
  rw [itemLegs_rotate, itemLegs_filter_notMark]

theorem OState.outerReading_legs {ds : List D} (hp : st.pieces = [.face ds]) :
    itemLegs st.frame.outerReading = (itemLegs (st.deco.reading ds)).rotate
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
  have e₂ : st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
    unfold Frame.outerReading
    show (match st.pieces with
      | [P] => afterMark (st.deco.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
      | _ => []) = _
    rw [hp]
    rfl
  rw [e₂]
  unfold afterMark
  rw [itemLegs_rotate]

/-- **The strip of a marked state with one face piece has the invariant without marks** (Lemma 14.23: no protected
vertex). -/
theorem OState.uinv_strip (inv : StateInv Kt letters decs PM st) (hsup : Supply st.ltr) {ds : List D}
    (hp : st.pieces = [.face ds]) : UInv Kt letters decs PM st.strip where
  records := by
    have e : (st.strip.verts.map fun v => (v.root, v.ds)) = st.verts.map fun v => (v.root, v.ds) := by
      show ((st.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
        fun v => (v.root, v.ds)) = _
      rw [List.map_map]
      rfl
    rw [e]
    exact inv.records
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := by
    intro v hv
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    show v₀.tree.stripMarks.items = (v₀.ds.map st.strip.cornerItems).flatten
    rw [CTree.items_stripMarks, inv.items v₀ hv₀, List.filter_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ => (OState.strip_cornerItems inv d).symm
  seg_legs := by
    intro d hd x hx
    obtain ⟨hx, hn⟩ := List.mem_filter.mp hx
    rcases inv.seg_items d hd x hx with h | rfl | rfl
    · exact h
    · simp [notMark] at hn
    · simp [notMark] at hn
  tree_ok := by
    intro v hv
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    obtain ⟨h₁, h₂, h₃⟩ := inv.tree_ok v₀ hv₀
    exact ⟨CTree.WF_stripMarks h₁, CTree.word_stripMarks st.ltr h₁ h₂, CTree.DecsIn_stripMarks h₃⟩
  leaves_nodup := by
    refine List.Sublist.nodup ?_ inv.leaves_nodup
    show ((st.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap
      fun v => v.tree.leaves).Sublist _
    rw [List.flatMap_map]
    exact flatMap_sublist_flatMap _ _ (fun (v : VRec D) => CTree.leaves_stripMarks_sublist v.tree) _
  fringe_ok := inv.fringe_ok
  legs_nodup := inv.legs_nodup
  legs_obj := by
    have e : st.strip.objLegs = st.objLegs := by
      unfold OState.objLegs
      congr 2
      show (st.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap
        (fun v => v.tree.legs) = _
      rw [List.flatMap_map]
      exact List.flatMap_congr fun (v : VRec D) _ => CTree.legs_stripMarks v.tree
    rw [e]
    exact inv.legs_obj
  region_mem := by
    intro w hw
    have e : itemLegs (st.strip.deco.reading w.ds) = itemLegs (st.deco.reading w.ds) := by
      rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]
    rw [e]
    exact inv.region_mem w hw
  pieces_face := Or.inl ⟨ds, hp⟩
  outer_plane := by
    intro _
    have hpl := OState.mem_outerMap_of_outerPlane hp inv.outer_ok
    rw [OState.outerReading_legs hp] at hpl
    show PM.mem ((itemLegs st.strip.frame.outerReading).map st.ltr) st.stripMap
    rw [OState.strip_outerReading_legs hp]
    have e₄ : st.stripMap = rotMap st.outerMap
        (legShift ((st.deco.reading ds).filter notMark)
          (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
        (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
      unfold OState.stripMap
      rw [hp]
    rw [e₄]
    have hi := legShift_le ((st.deco.reading ds).filter notMark)
      (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1)
    rw [itemLegs_filter_notMark] at hi
    exact PlaneMaps.mem_rotMap PM hi (legShift_le _ _) hpl
  sel :=
    { outerFace := inv.sel.outerFace
      outerWhite := inv.sel.outerWhite
      outerExists := inv.sel.outerExists
      outerUnique := inv.sel.outerUnique
      markedVertex := fun _ => Iff.rfl
      markedOuter := fun _ h => h.elim
      twoMarks := fun _ _ _ h => h.elim
      plane := inv.sel.plane }
  supply := hsup

end Inv

end SymPlGH.Decision.Even.Open
