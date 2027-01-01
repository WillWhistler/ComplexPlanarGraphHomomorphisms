module

public import SymPlGH.Paper.Section14OpenUnmarkedValue

/-!
# The marks stripped from an open state

The strip of a marked open state (`OState.strip`) makes the two mark leaves of its root trees trivial
(`CTree.stripMarks`), erases the marks from the contents of the white corners, and reads the outer map on the outer
reading of the state without marks (`OState.stripMap`). With one face piece and the marks read once, the value of the
strip is the sum of the values of the state over the colours `0, …, q-1` of the two marks (`OState.value_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked

/-- An item is not a mark. -/
def notMark (x : Item) : Bool := decide (x ≠ Sum.inr markOne) && decide (x ≠ Sum.inr markTwo)

/-- **The tree with its mark leaves made trivial.** -/
def CTree.stripMarks (t : CTree) : CTree := (t.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)

theorem itemLegs_filter_notMark (l : List Item) : itemLegs (l.filter notMark) = itemLegs l := by
  unfold itemLegs
  induction l with
  | nil => rfl
  | cons x l ih =>
      by_cases h : notMark x = true
      · rw [List.filter_cons_of_pos h, List.filterMap_cons, List.filterMap_cons, ih]
      · rw [List.filter_cons_of_neg h, ih]
        cases x with
        | inl n => exact (h (by simp [notMark])).elim
        | inr k => exact (List.filterMap_cons_none rfl).symm

theorem filter_notMark_map_inl (a : List ℕ) : (a.map (Sum.inl : ℕ → Item)).filter notMark = a.map Sum.inl := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [notMark, ih]

section Deco

variable {D : Type} (dc : Deco D)

/-- The decorations with the marks erased from the contents of the white corners. -/
def Deco.stripSeg : Deco D := ⟨dc.right, dc.shore, dc.cname, fun d => (dc.seg d).filter notMark, dc.fringes⟩

theorem Deco.stripSeg_chain (p : D) : ∀ ds : List D, dc.stripSeg.chain p ds = (dc.chain p ds).filter notMark
  | [] => rfl
  | w :: ws => by
      show dc.stripSeg.chain w ws ++ dc.stripSeg.entry w p = _
      rw [Deco.stripSeg_chain w ws]
      simp only [Deco.chain, Deco.entry, Deco.stripSeg, Deco.fringeLegs, List.filter_append,
        filter_notMark_map_inl]

/-- **The reading with the marks erased.** -/
theorem Deco.stripSeg_reading (ds : List D) : dc.stripSeg.reading ds = (dc.reading ds).filter notMark := by
  unfold Deco.reading
  cases ds.getLast? with
  | none => rfl
  | some g => exact dc.stripSeg_chain g ds

/-- An item of the reading of a face is a fringe leg or an item of the contents of a white corner at `right w'`,
for a dart `w'` of the face. -/
theorem Deco.mem_chain_seg {x : Item} (p : D) : ∀ {ds : List D}, x ∈ dc.chain p ds →
    (∃ n, x = Sum.inl n) ∨ ∃ w', (w' = p ∨ w' ∈ ds) ∧ x ∈ dc.seg (dc.right w')
  | [], h => by simp [Deco.chain] at h
  | w :: ws, h => by
      simp only [Deco.chain, List.mem_append, Deco.entry, List.mem_map] at h
      rcases h with h | (⟨n, -, rfl⟩ | h)
      · rcases Deco.mem_chain_seg w h with h | ⟨w', hw', hx⟩
        · exact Or.inl h
        · refine Or.inr ⟨w', ?_, hx⟩
          rcases hw' with rfl | hw'
          · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ hw')
      · exact Or.inl ⟨n, rfl⟩
      · exact Or.inr ⟨p, Or.inl rfl, h⟩

theorem Deco.mem_reading_seg {x : Item} {ds : List D} (h : x ∈ dc.reading ds) :
    (∃ n, x = Sum.inl n) ∨ ∃ w' ∈ ds, x ∈ dc.seg (dc.right w') := by
  unfold Deco.reading at h
  cases hg : ds.getLast? with
  | none => rw [hg] at h; simp at h
  | some g =>
      rw [hg] at h
      rcases dc.mem_chain_seg g h with h | ⟨w', hw', hx⟩
      · exact Or.inl h
      · refine Or.inr ⟨w', ?_, hx⟩
        rcases hw' with rfl | hw'
        · exact List.mem_of_getLast? hg
        · exact hw'

end Deco

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D)

/-- **The outer map of the strip**: on the outer reading without the marks it reads the outer map on the outer
reading of the state. -/
def stripMap : List ℕ → ℂ :=
  match st.pieces with
  | [.face ds] =>
      rotMap st.outerMap
        (legShift ((st.deco.reading ds).filter notMark)
          (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
        (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1))
  | _ => st.outerMap

/-- **The strip of a marked open state**: the mark leaves of the root trees made trivial, the marks erased from the
contents of the white corners, and the outer map read on the outer reading without the marks. -/
def strip : OState D :=
  { st with
    verts := st.verts.map fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩
    seg := fun d => (st.seg d).filter notMark
    outerMap := st.stripMap }

theorem strip_deco : st.strip.deco = st.deco.stripSeg := rfl

end OState

/-! ### Facts of the marked invariant -/

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D}

/-- The corner at `right e` of a dart `e` of a black face is black. -/
theorem black_right_of_blacks (inv : StateInv Kt letters decs PM st) {e : D} (he : e ∈ st.blacks.flatten) :
    st.black (st.S.right e) = true := by
  obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
  have hc := (inv.records.blackCycle L hL).2 e heL
  unfold OState.black
  have := st.C.colourAtFace e
  rw [Equiv.Perm.mul_apply] at this
  rw [this, hc]

theorem mark_not_mem_corners (inv : StateInv Kt letters decs PM st) {k : ℕ} (hk : k = markOne ∨ k = markTwo) :
    k ∉ st.corners := by
  intro h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (inv.corners.mem_iff.mp h)
  have hm := inv.cname_mark _ (black_right_of_blacks inv he)
  rcases hk with hk | hk
  · exact hm.1 hk
  · exact hm.2 hk

/-- **A mark read on the outer face is a leaf of a root tree.** -/
theorem mark_mem_leaves (inv : StateInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    {k : ℕ} (hk : Sum.inr k ∈ st.deco.reading ds) : k ∈ st.verts.flatMap fun v => v.tree.leaves := by
  rcases st.deco.mem_reading_seg hk with ⟨n, hn⟩ | ⟨w', hw', hx⟩
  · cases hn
  have hds : ds ∈ facePieces st.pieces := by rw [hp]; exact List.mem_singleton_self ds
  have hw : st.C.faceColour w' = false := (inv.records.outerCycle ds hds).2 w' hw'
  have hb : st.black (st.S.right w') = false := by
    unfold OState.black
    have := st.C.colourAtFace w'
    rw [Equiv.Perm.mul_apply] at this
    rw [this, hw]
  obtain ⟨pv, hpv, hdv⟩ := List.mem_flatMap.mp (inv.records.vertCover (st.S.right w'))
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpv
  have hdv' : st.S.right w' ∈ v.ds := by
    rcases List.mem_cons.mp hdv with h | h
    · have := inv.root_black hv
      simp only at h
      rw [← h, hb] at this
      exact absurd this (by decide)
    · exact h
  refine List.mem_flatMap.mpr ⟨v, hv, OState.inr_mem_items ?_⟩
  rw [inv.items v hv]
  refine List.mem_flatten.mpr ⟨st.cornerItems (st.S.right w'), List.mem_map_of_mem hdv', ?_⟩
  unfold OState.cornerItems
  rw [hb]
  exact hx

end Facts

end SymPlGH.Decision.Even.Open
