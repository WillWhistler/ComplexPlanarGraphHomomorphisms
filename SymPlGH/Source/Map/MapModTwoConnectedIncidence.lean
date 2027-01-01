module

public import SymPlGH.Source.Map.MapModTwoOrbitIncidence

/-!
# Vertex-orbit differences lie in the edge-boundary image

Along a generated map-component path, a rotation step changes no
vertex-orbit indicator and an edge step is the boundary of one physical
edge indicator.  Telescoping gives the image statement for arbitrary
generated paths, without a global connectedness assumption.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open scoped Classical

variable (code : MapCode) (hwell : code.WellFormed)

/-- The difference of two vertex-orbit indicators in one generated
component is the boundary of an edge-invariant mod-two function. -/
theorem modTwoVertexOrbitIndicator_diff_mem_boundaryImage
    {first second : Fin code.dartCount}
    (hconnected :
      (code.componentPermutationSystem hwell).Connected first second) :
    code.modTwoVertexOrbitIndicator hwell first +
        code.modTwoVertexOrbitIndicator hwell second ∈
      Submodule.map (code.modTwoVertexBoundary hwell)
        (code.modTwoEdgeSubmodule hwell) := by
  induction hconnected with
  | rel first second hstep =>
      rcases hstep with hrotation | hpairing
      · change code.rotationPermutation hwell first = second
          at hrotation
        subst second
        rw [code.modTwoVertexOrbitIndicator_rotation hwell]
        have hzero :
            code.modTwoVertexOrbitIndicator hwell first +
              code.modTwoVertexOrbitIndicator hwell first = 0 := by
          ext dart
          exact CharTwo.add_self_eq_zero _
        rw [hzero]
        exact Submodule.zero_mem _
      · change code.pairing first = second at hpairing
        subst second
        rw [← code.modTwoVertexBoundary_edgeIndicator hwell first]
        exact ⟨code.modTwoEdgeIndicator first,
          code.modTwoEdgeIndicator_mem_edge hwell first, rfl⟩
  | refl point =>
      have hzero :
          code.modTwoVertexOrbitIndicator hwell point +
            code.modTwoVertexOrbitIndicator hwell point = 0 := by
        ext dart
        exact CharTwo.add_self_eq_zero _
      rw [hzero]
      exact Submodule.zero_mem _
  | symm first second _ ih =>
      simpa only [add_comm] using ih
  | trans first middle second _ _ ihFirst ihLast =>
      have hsum :
          code.modTwoVertexOrbitIndicator hwell first +
            code.modTwoVertexOrbitIndicator hwell second =
          (code.modTwoVertexOrbitIndicator hwell first +
            code.modTwoVertexOrbitIndicator hwell middle) +
          (code.modTwoVertexOrbitIndicator hwell middle +
            code.modTwoVertexOrbitIndicator hwell second) := by
        ext dart
        simp only [Pi.add_apply]
        have hcancel := CharTwo.add_self_eq_zero
          (code.modTwoVertexOrbitIndicator hwell middle dart)
        calc
          code.modTwoVertexOrbitIndicator hwell first dart +
              code.modTwoVertexOrbitIndicator hwell second dart =
            code.modTwoVertexOrbitIndicator hwell first dart +
              code.modTwoVertexOrbitIndicator hwell second dart + 0 := by
              rw [add_zero]
          _ = _ := by
            rw [← hcancel]
            ring
      rw [hsum]
      exact Submodule.add_mem _ ihFirst ihLast

end SymPlGH.Source.MapCode
