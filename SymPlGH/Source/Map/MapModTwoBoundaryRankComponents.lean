module

public import SymPlGH.Source.Map.MapModTwoEdgeDimension

/-!
# Boundary-map rank over all generated map components

The vertex-boundary image has codimension at most the number of
rotation/pairing components. A representative vertex-orbit indicator
is retained for each component; all other vertex-orbit indicators differ
from one of those by an actual edge boundary.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical

variable (code : MapCode) (hwell : code.WellFormed)

/-- A representative vertex indicator for each generated component. -/
noncomputable def componentVertexOrbitIndicator
    (component :
      (code.componentPermutationSystem hwell).ComponentQuotient) :
    Fin code.dartCount → ZMod 2 :=
  code.modTwoVertexOrbitIndicator hwell
    (Quotient.out component)

/-- Every vertex-invariant vector is an edge boundary plus a linear
combination of one representative vertex indicator per component. -/
theorem modTwoVertex_le_boundaryImage_sup_componentRoots :
    code.modTwoVertexSubmodule hwell ≤
      Submodule.map (code.modTwoVertexBoundary hwell)
        (code.modTwoEdgeSubmodule hwell) ⊔
      Submodule.span (ZMod 2)
        (Set.range (code.componentVertexOrbitIndicator hwell)) := by
  let system := code.componentPermutationSystem hwell
  let image := Submodule.map (code.modTwoVertexBoundary hwell)
    (code.modTwoEdgeSubmodule hwell)
  let rootSpan := Submodule.span (ZMod 2)
    (Set.range (code.componentVertexOrbitIndicator hwell))
  have hindicator (dart : Fin code.dartCount) :
      code.modTwoVertexOrbitIndicator hwell dart ∈
        image ⊔ rootSpan := by
    let component : system.ComponentQuotient := ⟦dart⟧
    let root := Quotient.out component
    have hconnected : system.Connected dart root := by
      have hquot :
          (⟦root⟧ : system.ComponentQuotient) =
            (⟦dart⟧ : system.ComponentQuotient) :=
        Quotient.out_eq component
      exact Relation.EqvGen.symm _ _ (Quotient.exact hquot)
    have hdiff :=
      code.modTwoVertexOrbitIndicator_diff_mem_boundaryImage
        hwell hconnected
    have hroot :
        code.modTwoVertexOrbitIndicator hwell root ∈
          rootSpan := by
      apply Submodule.subset_span
      exact ⟨component, rfl⟩
    have hsplit :
        code.modTwoVertexOrbitIndicator hwell dart =
          (code.modTwoVertexOrbitIndicator hwell dart +
            code.modTwoVertexOrbitIndicator hwell root) +
          code.modTwoVertexOrbitIndicator hwell root := by
      ext point
      simp only [Pi.add_apply]
      have hself := CharTwo.add_self_eq_zero
        (code.modTwoVertexOrbitIndicator hwell root point)
      calc
        code.modTwoVertexOrbitIndicator hwell dart point =
            code.modTwoVertexOrbitIndicator hwell dart point + 0 := by
          rw [add_zero]
        _ = _ := by rw [← hself]; ring
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right hroot)
  exact invariant_le_of_orbitIndicator_mem
    (code.rotationPermutation hwell) hindicator

/-- The edge-to-vertex boundary image has codimension at most the
number of map components, including for the empty map. -/
theorem vertexCount_le_finrank_modTwoBoundaryImage_add_componentCount :
    code.vertexCount ≤
      Module.finrank (ZMod 2)
        ↥(Submodule.map (code.modTwoVertexBoundary hwell)
          (code.modTwoEdgeSubmodule hwell)) +
        code.componentCount := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let system := code.componentPermutationSystem hwell
  let image := Submodule.map (code.modTwoVertexBoundary hwell)
    (code.modTwoEdgeSubmodule hwell)
  let rootSpan := Submodule.span (ZMod 2)
    (Set.range (code.componentVertexOrbitIndicator hwell))
  have hrootDim :
      Module.finrank (ZMod 2) ↥rootSpan ≤
        code.componentCount := by
    have hle := finrank_range_le_card
      (R := ZMod 2)
      (code.componentVertexOrbitIndicator hwell)
    have hcard : Fintype.card system.ComponentQuotient =
        code.componentCount := by
      rw [← Nat.card_eq_fintype_card]
      exact code.componentPermutationSystem_componentCount hwell
    have hle' : Module.finrank (ZMod 2) ↥rootSpan ≤
        Fintype.card system.ComponentQuotient := by
      simpa only [Set.finrank, rootSpan] using hle
    exact hle'.trans_eq hcard
  have hmono := Submodule.finrank_mono
    (code.modTwoVertex_le_boundaryImage_sup_componentRoots hwell)
  have hsup :
      Module.finrank (ZMod 2) ↥(image ⊔ rootSpan) ≤
        Module.finrank (ZMod 2) ↥image +
          Module.finrank (ZMod 2) ↥rootSpan :=
    Submodule.finrank_add_le_finrank_add_finrank
      (K := ZMod 2) image rootSpan
  rw [finrank_invariantModTwoSubmodule,
    ← code.vertexCount_eq_orbitCount hwell] at hmono
  change code.vertexCount ≤
    Module.finrank (ZMod 2) ↥(image ⊔ rootSpan) at hmono
  change code.vertexCount ≤
    Module.finrank (ZMod 2) ↥image + code.componentCount
  omega

end SymPlGH.Source.MapCode
