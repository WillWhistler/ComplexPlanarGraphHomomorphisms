module

public import SymPlGH.Problem.Placed.PlacedUnaryField

/-!
# Closing neutral boundaries without adding a coupon

A port whose compensated current is zero can be left unpinned.
Closing every such port retains the same graph and mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)

/-- A gadget with neutral ports satisfies the residue law everywhere. -/
theorem law_of_neutral_ports (neutral : ∀ i, R.CurrentNeutral (word i) (G.portCurrent i)) :
    R.LawOffBoundary G.input ∅ := by
  constructor
  · intro v _
    by_cases hit : Sum.inl v ∈ Set.range G.ports
    · obtain ⟨i, read⟩ := hit
      have current := neutral i
      rw [← G.typed i,portCurrent,read] at current
      change (G.input.graph.val.leftDegree v : ZMod R.leftOrder) -
        ((G.input.leftMarks v).map R.left_grade).sum = 0 at current
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp current).symm
    · exact G.legal.1 v hit
  · intro v _
    by_cases hit : Sum.inr v ∈ Set.range G.ports
    · obtain ⟨i, read⟩ := hit
      have current := neutral i
      rw [← G.typed i,portCurrent,read] at current
      change (G.input.graph.val.rightDegree v : ZMod R.rightOrder) -
        ((G.input.rightMarks v).map R.right_grade).sum = 0 at current
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp current).symm
    · exact G.legal.2 v hit

/-- Seal the exposed neutral sites in their original drawing. -/
def sealNeutralBoundary (neutral : ∀ i, R.CurrentNeutral (word i) (G.portCurrent i)) :
    ResidueBoundaryGadget R (Fin.elim0 : Fin 0 → Bool) where
  input := G.input
  ports := ⟨Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  typed i := i.elim0
  ordered := by
    obtain ⟨D, vertices, curves, _, _⟩ := G.ordered
    exact ⟨D,vertices,curves,fun i => i.elim0,fun i => i.elim0⟩
  legal := by
    have empty : Set.range (Fin.elim0 : Fin 0 → ShoreVertices G.input.graph.val) = ∅ := by
      simp
    change R.LawOffBoundary G.input (Set.range (Fin.elim0 : Fin 0 → ShoreVertices G.input.graph.val))
    rw [empty]
    exact G.law_of_neutral_ports neutral

/-- Sealing a gadget whose ports are all neutral gives a closed gadget whose tensor is the pinned
    value with no pins. -/
theorem sealNeutralBoundary_tensor (neutral : ∀ i, R.CurrentNeutral (word i) (G.portCurrent i))
    (pins : Fin 0 → Fin l ⊕ Fin r) :
    (G.sealNeutralBoundary neutral).tensor pins =
      G.input.pinnedValue (fun _ => none) (fun _ => none) := by
  unfold tensor
  simp [portState,sealNeutralBoundary]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
