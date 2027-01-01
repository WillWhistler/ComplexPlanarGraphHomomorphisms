module

public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary
public import PlanarHom.PlaneDrawingMap
public import PlanarHom.RootedPlanarity

/-!
# Reverse a marked boundary drawing

Reflection reads the old ordered ports in reverse, with all edge
occurrences and all physical sorts on their old vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open PlanarHom.HardcoreLogicGadgets (mapPlaneDrawing)
open scoped Classical

variable {n : ℕ}

/-- Index the same port image in the opposite boundary order. -/
def reversePorts {V : Type} (ports : Fin n ↪ V) : Fin n ↪ V :=
  Fin.revPerm.toEmbedding.trans ports

/-- Reversed ports read the old ports in reverse order. -/
@[simp] theorem reversePorts_apply {V : Type} (ports : Fin n ↪ V) (i : Fin n) :
    reversePorts ports i = ports i.rev := rfl

/-- Reversing the ports does not change the set of port vertices. -/
@[simp] theorem reversePorts_range {V : Type} (ports : Fin n ↪ V) :
    Set.range (reversePorts ports) = Set.range ports := by
  ext v
  constructor
  · rintro ⟨i,hit⟩
    exact ⟨i.rev,hit⟩
  · rintro ⟨i,hit⟩
    exact ⟨i.rev,by rw [reversePorts_apply,Fin.rev_rev,hit]⟩

/-- The reflected drawing witnesses the reverse exterior order in
the same bipartite graph. -/
theorem PlaneInput.HasOrderedBoundary.reverse_order {input : PlaneInput} {ports : Fin n ↪ (Fin input.val.leftVertices ⊕ Fin input.val.rightVertices)}
    (D : input.HasOrderedBoundary ports) :
    input.HasOrderedBoundary (reversePorts ports) := by
  obtain ⟨drawing,nonnegative,inside,axis,order⟩ := D
  let reversed := mapPlaneDrawing drawing RootHalfPlaneDrawing.reflect RootHalfPlaneDrawing.reflect_injective
  refine ⟨reversed,nonnegative,inside,fun i => axis i.rev,?_⟩
  intro i j lt
  change -(drawing.point (ports i.rev)).1 < -(drawing.point (ports j.rev)).1
  exact neg_lt_neg (order (Fin.rev_lt_rev.mpr lt))

end SymPlGH.TwoSorted
