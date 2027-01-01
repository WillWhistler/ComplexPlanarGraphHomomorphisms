module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Exact value of the intrinsic shore-tag representation

The reserved unary record at each vertex selects exactly the declared
colour block. Its mixed-code evaluation is therefore the official
two-sorted block value, including graphs with isolated vertices.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains

noncomputable section

/-- An assignment is allowed by the declared tags exactly when it colours each vertex on its own
    shore. -/
theorem declaredTag_allowed_iff
    {leftColours rightColours : ℕ}
    (input : PlaneInput)
    (assignment : Fin input.toOrdinaryInput.val.toPlanarHomMixedCode.vertices →
      Fin (leftColours + rightColours)) :
    Allowed
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours)))
      input.declaredTag assignment ↔
      ∀ vertex, colourSide (assignment vertex) =
        input.val.vertexSide vertex := by
  change (∀ vertex, colourSide (assignment vertex) =
    decide (input.declaredTag vertex = 1)) ↔ _
  simp only [input.declaredTag_side]

/-- The product of the binary values over the mixed code edges is the product of the interaction
    entries at the edge endpoints. -/
theorem mixedBinaryProduct_eq_public
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput)
    (assignment : Fin input.toOrdinaryInput.val.vertices →
      Fin (leftColours + rightColours)) :
    ((input.toOrdinaryInput.val.toPlanarHomMixedCode.edges).map
      (MixedCode.binaryValue
        input.toOrdinaryInput.val.toPlanarHomMixedCode.vertices 1
        (fun _ : Fin 1 =>
          P.symmetricBlockPresentation.interaction.table)
        assignment)).prod =
      ∏ edge : Fin input.toOrdinaryInput.val.edges.length,
        P.symmetricBlockPresentation.interaction.table
          (assignment ((input.toOrdinaryInput.val.toGraph
            (Classical.choose input.toOrdinaryInput.property)).src edge))
          (assignment ((input.toOrdinaryInput.val.toGraph
            (Classical.choose input.toOrdinaryInput.property)).dst edge)) := by
  change ((input.toOrdinaryInput.val.edges.map
      (fun ends => (ends.1, (ends.2, 0)))).map
      (MixedCode.binaryValue input.toOrdinaryInput.val.vertices 1
        (fun _ : Fin 1 =>
          P.symmetricBlockPresentation.interaction.table)
        assignment)).prod = _
  conv_lhs =>
    rw [← List.ofFn_get input.toOrdinaryInput.val.edges]
  simp only [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro edge _
  have hvalid := input.toOrdinaryInput.val.to_planar_hom_valid
    (Classical.choose input.toOrdinaryInput.property)
      (input.toOrdinaryInput.val.edges.get edge) (List.get_mem _ _)
  have hEdge : (input.toOrdinaryInput.val.edges.get edge).1 <
      input.toOrdinaryInput.val.vertices ∧
      (input.toOrdinaryInput.val.edges.get edge).2 <
        input.toOrdinaryInput.val.vertices := by
    simpa [GraphCode.toPlanarHomCode] using hvalid
  unfold MixedCode.binaryValue
  simp only [Function.comp_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hEdge.1, hEdge.2, Nat.zero_lt_one⟩)

/-- The mixed code with intrinsic declared-shore records evaluates
to the exact bare two-sorted block value. -/
theorem markedMixedValue_eq_bareValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    markedMixedValue P input = bareValue P input := by
  rw [← orientationValue_declared_eq_bareValue P input]
  unfold markedMixedValue PlaneInput.markedMixedCode
  rw [evaluate_withDomains
    input.toOrdinaryInput.val.toPlanarHomMixedCode
    (input.toOrdinaryInput.val.toPlanarHomMixedCode_valid
      (Classical.choose input.toOrdinaryInput.property))
    (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
    (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)
    (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
      (colourSide (leftColours := leftColours)
        (rightColours := rightColours))) input.declaredTag]
  unfold evaluateRestricted orientationValue
  simp only [GraphCode.toPlanarHomMixedCode,
    List.map_nil, List.prod_nil, mul_one,
    Finset.prod_const_one, one_mul]
  apply Finset.sum_congr rfl
  intro assignment _
  have hallowed := declaredTag_allowed_iff
    (leftColours := leftColours) (rightColours := rightColours)
    input assignment
  have hallowed' :
      Allowed
        (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
          (colourSide (leftColours := leftColours)
            (rightColours := rightColours)))
        input.declaredTag assignment ↔
      ∀ vertex : Fin input.toOrdinaryInput.val.vertices,
        colourSide (assignment vertex) =
          input.val.vertexSide vertex := by
    simpa only [GraphCode.toPlanarHomMixedCode] using hallowed
  simp only [hallowed']
  split_ifs
  · exact mixedBinaryProduct_eq_public P input assignment
  · rfl

end
end SymPlGH.TwoSorted
