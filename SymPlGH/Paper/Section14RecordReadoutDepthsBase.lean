module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase

/-!
# The depths of the readout leaves along the stages of a move (proof of Lemma 14.23)

The readout leaves of a record have depths at most the length of its program (`Record.ReadoutDepths`). This stays
true for a record whose trees are trees of the old one and whose program is at least as long
(`Record.ReadoutDepths.of_trees`), in particular for a record of the same shape with nodes appended
(`Record.ReadoutDepths.of_shapeKept`). `MoveSpecDepths`: a move maps a record of the run, where its configuration
applies, to records whose readout leaves have depths at most the length of their programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Trees of the old record, a program at least as long**: the readout depths stay below the program. -/
theorem Record.ReadoutDepths.of_trees {r s : Record} (hD : r.ReadoutDepths) (ht : ∀ t ∈ s.trees, t ∈ r.trees)
    (hp : r.program.length ≤ s.program.length) : s.ReadoutDepths := by
  intro t htt y hy
  have := hD t (ht t htt) y hy
  omega

/-- **Readout leaves of the old trees, nodes appended**: the readout depths stay below the program. -/
theorem Record.ReadoutDepths.of_leaves {r s : Record} (hD : r.ReadoutDepths)
    (hp : ∃ more, s.program = r.program ++ more)
    (hl : ∀ t ∈ s.trees, ∀ o ∈ t.readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves) : s.ReadoutDepths := by
  obtain ⟨more, hm⟩ := hp
  intro t ht o ho
  obtain ⟨u, hu, hou⟩ := hl t ht o ho
  have := hD u hu o hou
  rw [hm, List.length_append]
  omega

/-- **A record of the same shape with nodes appended** keeps the readout depths below its program. -/
theorem Record.ReadoutDepths.of_shapeKept {r s : Record} (hD : r.ReadoutDepths) (h : r.ShapeKept s) :
    s.ReadoutDepths := by
  obtain ⟨more, hm⟩ := h.program
  refine hD.of_trees (fun t ht => ?_) (by rw [hm, List.length_append]; omega)
  unfold Record.trees at ht ⊢
  rw [h.vertexTrees, h.stretches] at ht
  exact ht

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the readout depths below the program**: at a record of the run where its configuration applies,
the record it produces has readout leaves of depths at most the length of its program. -/
def MoveSpecDepths (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    ∀ r', op r d = some r' → r'.ReadoutDepths

end Specs

end SymPlGH.Paper.Section14Record
