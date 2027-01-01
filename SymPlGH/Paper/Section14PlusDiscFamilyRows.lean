module

public import SymPlGH.Paper.Section14PlusDiscFamilyFoldCost
public import SymPlGH.Paper.Section14RecordPlusDecoProgramBelow

/-! The marked rows of a disc table (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

/-- One row per node, in address order, including empty rows. -/
def discMarkedRows (r : Record) : List (Bool × ℕ × ENode) :=
  (List.range r.exprs.length).map fun i =>
    (decide (i ∈ marks r.nodeRefs r.exprs.length r.rootNode), i, r.exprs.getD i (.cup 0))

theorem discMarkedRows_length (r : Record) : (discMarkedRows r).length = r.exprs.length := by
  simp [discMarkedRows]

theorem discMarkedRows_lookup (r : Record) :
    ∀ x ∈ discMarkedRows r, x.1 = true → r.exprs[x.2.1]? = some x.2.2 := by
  intro x hx _
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hi' := List.mem_range.mp hi
  exact (List.getElem?_eq_getElem hi').trans (congrArg some (List.getD_eq_getElem _ _ hi').symm)

theorem discRefs_backward {K : RecordKit} {r : Record} (hinv : RunInv K r) :
    ∀ k, ∀ a ∈ r.nodeRefs k, a < k := by
  intro k a ha
  unfold Record.nodeRefs at ha
  by_cases hk : k < r.exprs.length
  · rw [List.getD_eq_getElem _ _ hk] at ha
    exact hinv.exprBackward k hk a ha
  · rw [List.getD_eq_default _ _ (by omega)] at ha
    simp [ENode.refs] at ha

theorem discMarkedRows_nodup {K : RecordKit} {r : Record} (hinv : RunInv K r)
    (hn : (r.below (r.exprs.length + 1) r.rootNode).Nodup) :
    ((discMarkedRows r).flatMap discUsedRefs).Nodup := by
  have aux (l : List ℕ) :
      (l.map fun i => (decide (i ∈ marks r.nodeRefs r.exprs.length r.rootNode),
        i, r.exprs.getD i (.cup 0))).flatMap discUsedRefs =
      (l.filter fun k => k ∈ marks r.nodeRefs r.exprs.length r.rootNode).flatMap r.nodeRefs := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.flatMap_cons, ih, List.filter_cons]
      by_cases hi : i ∈ marks r.nodeRefs r.exprs.length r.rootNode <;>
        simp [hi, discUsedRefs, Record.nodeRefs]
  unfold discMarkedRows
  rw [aux, List.nodup_iff_count_le_one]
  exact count_marked_refs_le r (discRefs_backward hinv) r.rootNode hn


end SymPlGH.Paper.Section14Record
