module

public import SymPlGH.Problem.Ising.IsingTwoLabelMaskCorrectness

/-!
# Exact polynomial-time Ising with an encoded edge mask

A planar graph word and one Boolean per edge occurrence form the input.
The mask compiler writes the mixed two-label graph, and the nested FKT
machine evaluates its two fixed algebraic edge weights.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

/-- Honest graph and mask inputs, with a planar underlying multigraph
and one Boolean per edge occurrence. -/
abbrev MaskedPlaneGraphInput :=
  {p : PlanarHom.Complexity.GraphCode × List Bool //
    p.1.PlanarValid ∧ p.2.length = p.1.edges.length}

/-- The public graph of a masked input. -/
def MaskedPlaneGraphInput.publicGraph
    (input : MaskedPlaneGraphInput) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid input.val.1 input.property.1

/-- The selected edges of a masked input. -/
def MaskedPlaneGraphInput.selected
    (input : MaskedPlaneGraphInput) :
    Fin input.publicGraph.val.edges.length → Bool :=
  fun edge => input.val.2.get ⟨edge.val, by
    have hi : edge.val < input.val.1.edges.length := by
      simpa [MaskedPlaneGraphInput.publicGraph,
        PlaneGraphInput.ofPlanarHomPlanarValid,
        GraphCode.ofPlanarHomCode] using edge.isLt
    simpa only [input.property.2] using hi⟩

/-- The selection of a masked input lists its mask. -/
theorem MaskedPlaneGraphInput.mask_ofFn
    (input : MaskedPlaneGraphInput) :
    List.ofFn input.selected = input.val.2 := by
  apply List.ext_getElem
  · simpa [MaskedPlaneGraphInput.publicGraph,
      PlaneGraphInput.ofPlanarHomPlanarValid,
      GraphCode.ofPlanarHomCode] using input.property.2.symm
  · intro index hleft hright
    simp [MaskedPlaneGraphInput.selected, List.getElem_ofFn]

/-- The two-label code of a masked input is the two-label Ising code of its public graph with the
    selected edges. -/
theorem MaskedPlaneGraphInput.code_eq
    (input : MaskedPlaneGraphInput) :
    twoLabelFromMaskCode input.val =
      input.publicGraph.toTwoLabelIsingCode input.selected := by
  have hsource : input.publicGraph.val.toPlanarHomCode = input.val.1 := by
    simp [MaskedPlaneGraphInput.publicGraph]
  simpa only [hsource, input.mask_ofFn] using
    (twoLabelFromMaskCode_eq_public input.publicGraph input.selected)

end SymPlGH.GHStatement
