module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedCode
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Fielded two-sorted GH as one fixed mixed-language evaluation

The two shore palettes occupy disjoint unary-label blocks. The value on
the wrong colour block is immaterial because an intrinsic domain record
at each vertex restricts that vertex to its declared shore.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains

noncomputable section

/-- The field unaries of a presentation as unary tables on all colours, equal to one on the colours
    of the other shore. -/
def Presentation.fieldUnary
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Fin (P.leftFields.length + P.rightFields.length) →
      Fin (leftColours + rightColours) → P.field.K :=
  fun label colour =>
    match finSumFinEquiv.symm label, finSumFinEquiv.symm colour with
    | Sum.inl field, Sum.inl state => P.leftFields.get field state
    | Sum.inr field, Sum.inr state => P.rightFields.get field state
    | _, _ => 1

/-- The field unary of a left field at a left colour is the left field value. -/
@[simp] theorem Presentation.fieldUnary_left
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (field : Fin P.leftFields.length) (state : Fin leftColours) :
    P.fieldUnary (Fin.castAdd P.rightFields.length field)
      (Fin.castAdd rightColours state) =
        P.leftFields.get field state := by
  simp [Presentation.fieldUnary]

/-- The field unary of a right field at a right colour is the right field value. -/
@[simp] theorem Presentation.fieldUnary_right
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (field : Fin P.rightFields.length) (state : Fin rightColours) :
    P.fieldUnary (Fin.natAdd P.leftFields.length field)
      (Fin.natAdd leftColours state) =
        P.rightFields.get field state := by
  simp [Presentation.fieldUnary]

/-- The input fields are ordinary unary occurrences; the additional two
unary labels are the reserved shore indicators. -/
def fieldedMixedValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) : P.field.K :=
  input.fieldedMixedCode.evaluate input.fieldedMixedCode_valid
    (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries P.fieldUnary
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => 1)

private theorem product_map_flatMap
    {α β : Type} {R : Type} [CommMonoid R]
    (vertices : List α) (marks : α → List β) (weight : β → R) :
    ((vertices.flatMap marks).map weight).prod =
      (vertices.map fun vertex => ((marks vertex).map weight).prod).prod := by
  rw [List.map_flatMap]
  have hflatten :
      (vertices.flatMap fun vertex => (marks vertex).map weight) =
        (vertices.map fun vertex => (marks vertex).map weight).flatten := by
    rw [← List.flatMap_id, List.flatMap_map]
    simp
  rw [hflatten, List.prod_flatten, List.map_map]
  simp only [Function.comp_def]

private theorem leftOccurrences_product
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P)
    (assignment : Fin (input.graph.val.leftVertices + input.graph.val.rightVertices) →
      Fin (leftColours + rightColours)) :
    ((input.leftOccurrences).map
      (MixedCode.unaryValue (input.graph.val.leftVertices + input.graph.val.rightVertices)
        (P.leftFields.length + P.rightFields.length)
        P.fieldUnary assignment)).prod =
      ∏ vertex : Fin input.graph.val.leftVertices,
        ((input.leftMarks vertex).map (fun field =>
          P.fieldUnary (Fin.castAdd P.rightFields.length field)
            (assignment (Fin.castAdd input.graph.val.rightVertices
              vertex)))).prod := by
  unfold FieldedInput.leftOccurrences
  rw [product_map_flatMap]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro vertex _
  apply congrArg List.prod
  rw [List.map_map]
  apply List.map_congr_left
  intro field _
  have hvertex : vertex.val < (input.graph.val.leftVertices + input.graph.val.rightVertices) :=
    Nat.lt_add_right _ vertex.isLt
  have hfield : field.val < P.leftFields.length +
      P.rightFields.length := Nat.lt_add_right _ field.isLt
  simp only [Function.comp_apply, MixedCode.unaryValue, hvertex, hfield,
    and_self, ↓reduceDIte]
  congr 1

private theorem rightOccurrences_product
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P)
    (assignment : Fin (input.graph.val.leftVertices + input.graph.val.rightVertices) →
      Fin (leftColours + rightColours)) :
    ((input.rightOccurrences).map
      (MixedCode.unaryValue (input.graph.val.leftVertices + input.graph.val.rightVertices)
        (P.leftFields.length + P.rightFields.length)
        P.fieldUnary assignment)).prod =
      ∏ vertex : Fin input.graph.val.rightVertices,
        ((input.rightMarks vertex).map (fun field =>
          P.fieldUnary (Fin.natAdd P.leftFields.length field)
            (assignment (Fin.natAdd input.graph.val.leftVertices
              vertex)))).prod := by
  unfold FieldedInput.rightOccurrences
  rw [product_map_flatMap]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro vertex _
  apply congrArg List.prod
  rw [List.map_map]
  apply List.map_congr_left
  intro field _
  have hvertex : input.graph.val.leftVertices + vertex.val <
      (input.graph.val.leftVertices + input.graph.val.rightVertices) :=
    Nat.add_lt_add_left vertex.isLt _
  have hfield : P.leftFields.length + field.val <
      P.leftFields.length + P.rightFields.length :=
    Nat.add_lt_add_left field.isLt _
  simp only [Function.comp_apply, MixedCode.unaryValue, hvertex, hfield,
    and_self, ↓reduceDIte]
  congr 1

private theorem fieldUnaries_product
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P)
    (assignment : Fin (input.graph.val.leftVertices +
      input.graph.val.rightVertices) →
        Fin (leftColours + rightColours)) :
    ((input.fieldBaseCode.unaries).map
      (MixedCode.unaryValue input.fieldBaseCode.vertices
        (P.leftFields.length + P.rightFields.length)
        P.fieldUnary assignment)).prod =
      (∏ vertex : Fin input.graph.val.leftVertices,
        ((input.leftMarks vertex).map (fun field =>
          P.fieldUnary (Fin.castAdd P.rightFields.length field)
            (assignment (Fin.castAdd input.graph.val.rightVertices
              vertex)))).prod) *
      (∏ vertex : Fin input.graph.val.rightVertices,
        ((input.rightMarks vertex).map (fun field =>
          P.fieldUnary (Fin.natAdd P.leftFields.length field)
            (assignment (Fin.natAdd input.graph.val.leftVertices
              vertex)))).prod) := by
  change (((input.leftOccurrences ++ input.rightOccurrences).map
    (MixedCode.unaryValue
      (input.graph.val.leftVertices + input.graph.val.rightVertices)
      (P.leftFields.length + P.rightFields.length)
      P.fieldUnary assignment))).prod = _
  rw [List.map_append, List.prod_append,
    leftOccurrences_product P input assignment,
    rightOccurrences_product P input assignment]

private theorem taggedFieldUnaries_product
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P)
    (leftAssignment : Fin input.graph.val.leftVertices → Fin leftColours)
    (rightAssignment : Fin input.graph.val.rightVertices → Fin rightColours) :
    ((input.fieldBaseCode.unaries).map
      (MixedCode.unaryValue input.fieldBaseCode.vertices
        (P.leftFields.length + P.rightFields.length)
        P.fieldUnary
          (input.graph.val.taggedAssignment
            leftAssignment rightAssignment))).prod =
      (∏ vertex : Fin input.graph.val.leftVertices,
        ((input.leftMarks vertex).map
          (fun field => P.leftFields.get field
            (leftAssignment vertex))).prod) *
      (∏ vertex : Fin input.graph.val.rightVertices,
        ((input.rightMarks vertex).map
          (fun field => P.rightFields.get field
            (rightAssignment vertex))).prod) := by
  rw [fieldUnaries_product P input]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro vertex _ <;>
    apply congrArg List.prod <;>
    apply List.map_congr_left <;> intro field _ <;>
    simp

private theorem taggedBinaryProduct_eq_block
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P)
    (leftAssignment : Fin input.graph.val.leftVertices → Fin leftColours)
    (rightAssignment : Fin input.graph.val.rightVertices → Fin rightColours) :
    ((input.fieldBaseCode.edges).map
      (MixedCode.binaryValue input.fieldBaseCode.vertices 1
        (fun _ : Fin 1 =>
          P.symmetricBlockPresentation.interaction.table)
        (input.graph.val.taggedAssignment
          leftAssignment rightAssignment))).prod =
      ∏ edge : Fin input.graph.val.edges.length,
        P.block
          (leftAssignment
            ⟨(input.graph.val.edges.get edge).1,
              (Classical.choose input.graph.property edge).1⟩)
          (rightAssignment
            ⟨(input.graph.val.edges.get edge).2,
              (Classical.choose input.graph.property edge).2⟩) := by
  change ((input.graph.toOrdinaryInput.val.toPlanarHomMixedCode.edges).map
    (MixedCode.binaryValue
      input.graph.toOrdinaryInput.val.toPlanarHomMixedCode.vertices 1
      (fun _ : Fin 1 =>
        P.symmetricBlockPresentation.interaction.table)
      (input.graph.val.taggedAssignment
        leftAssignment rightAssignment))).prod = _
  rw [mixedBinaryProduct_eq_public P input.graph]
  let g := input.graph.val
  let h : g.Valid := Classical.choose input.graph.property
  let graph := input.graph.toOrdinaryInput.val.toGraph
    (Classical.choose input.graph.toOrdinaryInput.property)
  calc
    (∏ edge : Fin input.graph.toOrdinaryInput.val.edges.length,
      P.symmetricBlockPresentation.interaction.table
        (g.taggedAssignment leftAssignment rightAssignment
          (graph.src edge))
        (g.taggedAssignment leftAssignment rightAssignment
          (graph.dst edge))) =
        ∏ edge : Fin g.edges.length,
          P.symmetricBlockPresentation.interaction.table
            (g.taggedAssignment leftAssignment rightAssignment
              (graph.src (g.edgeEquiv edge)))
            (g.taggedAssignment leftAssignment rightAssignment
              (graph.dst (g.edgeEquiv edge))) := by
          symm
          apply Fintype.prod_equiv g.edgeEquiv
          intro edge
          rfl
    _ = _ := by
      apply Finset.prod_congr rfl
      intro edge _
      exact g.taggedAssignment_edge P h
        leftAssignment rightAssignment edge

/-- The mixed code reads each input unary mark once and restricts every
vertex to its declared shore. Its value is the official fielded sum,
including empty graphs, isolates and repeated marks. -/
theorem fieldedMixedValue_eq_fieldedValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    fieldedMixedValue P input = fieldedValue P input := by
  classical
  let M : Matrix (Fin (leftColours + rightColours))
      (Fin (leftColours + rightColours)) P.field.K :=
    symmetricBlock P.block
  let f : (Fin (input.graph.val.leftVertices +
      input.graph.val.rightVertices) →
        Fin (leftColours + rightColours)) → P.field.K :=
    fun assignment =>
      ((input.fieldBaseCode.edges).map
        (MixedCode.binaryValue input.fieldBaseCode.vertices 1
          (fun _ : Fin 1 => M) assignment)).prod *
      ((input.fieldBaseCode.unaries).map
        (MixedCode.unaryValue input.fieldBaseCode.vertices
          (P.leftFields.length + P.rightFields.length)
          P.fieldUnary assignment)).prod
  unfold fieldedMixedValue FieldedInput.fieldedMixedCode
  rw [evaluate_withDomains input.fieldBaseCode
    input.fieldBaseCode_valid
    (fun _ : Fin 1 =>
      P.symmetricBlockPresentation.interaction.table)
    P.fieldUnary (fun _ => 1)
    (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
      (colourSide (leftColours := leftColours)
        (rightColours := rightColours))) input.graph.declaredTag]
  unfold evaluateRestricted
  simp only [Finset.prod_const_one, one_mul]
  have hallowed (assignment : Fin
      (input.graph.val.leftVertices +
        input.graph.val.rightVertices) →
          Fin (leftColours + rightColours)) :
      Allowed
        (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
          (colourSide (leftColours := leftColours)
            (rightColours := rightColours)))
        input.graph.declaredTag assignment ↔
          ∀ vertex, colourSide (assignment vertex) =
            input.graph.val.vertexSide vertex := by
    exact declaredTag_allowed_iff input.graph assignment
  simp only [hallowed]
  change (∑ assignment,
    if ∀ vertex, colourSide (assignment vertex) =
        input.graph.val.vertexSide vertex then
      f assignment else 0) = fieldedValue P input
  rw [input.graph.val.sum_typedAssignments f]
  unfold fieldedValue f
  apply Finset.sum_congr rfl
  intro leftAssignment _
  apply Finset.sum_congr rfl
  intro rightAssignment _
  have hM : M = P.symmetricBlockPresentation.interaction.table := rfl
  rw [hM]
  rw [taggedBinaryProduct_eq_block P input
    leftAssignment rightAssignment,
    taggedFieldUnaries_product P input
      leftAssignment rightAssignment]
  rw [mul_assoc]

end
end SymPlGH.TwoSorted
