module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP

/-! Local size estimates for the stack traversal that writes detached geometry keys. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

private theorem d_innerGaps_size (m : ℕ) (G : List ℕ) :
    LNB.size (innerGaps m G) ≤ LNB.size G := by
  unfold innerGaps LNB
  induction G with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.filter_cons, listBitEncoding_size_cons']
    split
    · rw [List.map_cons, listBitEncoding_size_cons']
      have : natBitEncoding.size (x - m) ≤ natBitEncoding.size x := natBitEncoding_size_mono (Nat.sub_le _ _)
      omega
    · omega

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)

private theorem d_children_spec (t : RTree) (a : DAttr) :
    let cs := (Record.dStepItem Cat K r i s t a).2
    cs.length ≤ 2 ∧ ∀ v ∈ cs, LNB.size v.2.2.2.1 ≤ LNB.size a.2.2.1 := by
  simp only [Record.dStepItem]
  split_ifs
  all_goals try split
  all_goals
    simp only [List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      le_refl, d_innerGaps_size, and_true]
  all_goals decide

/-- Passing to a subtree only deletes gaps or translates them toward zero. -/
theorem dChild_G (t : RTree) (a : DAttr) (v : DItem)
    (hv : v ∈ (Record.dStepItem Cat K r i s t a).2) :
    LNB.size v.2.2.2.1 ≤ LNB.size a.2.2.1 :=
  (d_children_spec Cat K r i s t a).2 v hv

theorem dChildren_length (t : RTree) (a : DAttr) :
    (Record.dStepItem Cat K r i s t a).2.length ≤ 2 :=
  (d_children_spec Cat K r i s t a).1

/-- The keys appended by a step depend only on the popped item. -/
theorem dStep_keys (v : DItem) (vs : List DItem) (ks : KeyList) :
    geomKeysBits.size (Record.dStep Cat K r i s (v :: vs, ks)).2 ≤
      geomKeysBits.size ks + 100 * (dstB.size (Record.dStep Cat K r i s ([v], [])) + 1) := by
  simp only [Record.dStep, List.nil_append, dstB, prodBitEncoding_size]
  apply (lsize_append_le _ _ _).trans
  unfold geomKeysBits
  omega


end SymPlGH.Paper.Section14Composite
