module

public import SymPlGH.Problem.Ising.IsingTwoLabelFKTSamples
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison

/-!
# Public plane graphs with a two-class edge mask

The mask assigns one of two binary labels to each ordered edge
occurrence. Forgetting the labels recovers the exact original graph,
so the topological plane promise and all loops, parallel edges and
isolates pass through unchanged.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- One source mixed edge per public occurrence, with label zero or one
chosen by the Boolean mask. -/
def PlaneGraphInput.toTwoLabelIsingCode
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) : MixedCode where
  vertices := input.val.vertices
  edges := List.ofFn (fun edge : Fin input.val.edges.length =>
    ((input.val.edges.get edge).1,
      ((input.val.edges.get edge).2,
        if selected edge then 1 else 0)))
  unaries := []

/-- The two-label Ising code has the input graph as underlying code. -/
theorem PlaneGraphInput.toTwoLabelIsingCode_underlying
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (input.toTwoLabelIsingCode selected).underlying =
      input.val.toPlanarHomCode := by
  change (⟨input.val.vertices,
    (List.ofFn (fun edge : Fin input.val.edges.length =>
      ((input.val.edges.get edge).1,
        ((input.val.edges.get edge).2,
          if selected edge then 1 else 0)))).map
      (fun edge => (edge.1, edge.2.1))⟩ :
        PlanarHom.Complexity.GraphCode) = input.val.toPlanarHomCode
  congr 1
  rw [List.map_ofFn]
  simp only [Function.comp_def]
  change List.ofFn (fun edge : Fin input.val.edges.length =>
      input.val.edges.get edge) = input.val.edges
  exact List.ofFn_get _

/-- The two-label Ising code is valid. -/
theorem PlaneGraphInput.toTwoLabelIsingCode_valid
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (input.toTwoLabelIsingCode selected).Valid 2 0 := by
  constructor
  · intro edge hedge
    change edge ∈ List.ofFn (fun index : Fin input.val.edges.length =>
      ((input.val.edges.get index).1,
        ((input.val.edges.get index).2,
          if selected index then 1 else 0))) at hedge
    rw [List.ofFn_eq_map] at hedge
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hedge
    have hvalid := (Classical.choose input.property) index
    exact ⟨hvalid.1, hvalid.2,
      by cases selected index <;> simp⟩
  · intro unary hunary
    cases hunary

/-- The two-label Ising code of a plane graph input is planar valid. -/
theorem PlaneGraphInput.toTwoLabelIsingCode_planarValid
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (input.toTwoLabelIsingCode selected).PlanarValid 2 0 := by
  constructor
  · exact input.toTwoLabelIsingCode_valid selected
  · rw [input.toTwoLabelIsingCode_underlying]
    exact input.to_planar_hom_planar_valid

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped BigOperators

/-- The two labelled source matrices over an exact field, on the
official two-colour set. -/
def twoLabelIsingMatrixField
    (field : ExactFieldPresentation)
    (first second : field.K) (label : Fin 2) :
    Matrix (Fin 2) (Fin 2) field.K :=
  fun left right =>
    if left = right then 1 else if label.val = 0 then first else second

/-- The labelled source query has precisely the public masked Ising
value. The proof identifies every edge occurrence in its original
position, including duplicate endpoint pairs and loops. -/
theorem twoWeightIsingValue_eq_twoLabelMixed
    (field : ExactFieldPresentation)
    (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    twoWeightIsingValue field first second input selected =
      (input.toTwoLabelIsingCode selected).evaluate
        (input.toTwoLabelIsingCode_valid selected)
        (twoLabelIsingMatrixField field first second)
        (fun label : Fin 0 => Fin.elim0 label)
        (fun _ => 1) := by
  classical
  unfold twoWeightIsingValue MixedCode.evaluate
  simp only [PlaneGraphInput.toTwoLabelIsingCode,
    List.map_nil, List.prod_nil, mul_one,
    Finset.prod_const_one, one_mul]
  apply Finset.sum_congr rfl
  intro assignment _
  simp only [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro edge _
  have hv := (Classical.choose input.property) edge
  have hlabel : (if selected edge then 1 else 0) < 2 := by
    cases selected edge <;> simp
  have hvalid :
      (input.val.edges.get edge).1 < input.val.vertices ∧
        (input.val.edges.get edge).2 < input.val.vertices ∧
          (if selected edge then 1 else 0) < 2 :=
    ⟨hv.1, hv.2, hlabel⟩
  simp only [Function.comp_apply, MixedCode.binaryValue, dite_eq_left hvalid]
  by_cases hselected : selected edge = true
  · simp [twoLabelIsingMatrixField, hselected, GraphCode.toGraph]
  · have hfalse : selected edge = false := by
      cases h : selected edge <;> simp_all
    simp [twoLabelIsingMatrixField, hfalse, GraphCode.toGraph]

/-- The fixed rational FKT program supplies every point in the
two-dimensional geometric sample grid for a public edge mask. -/
theorem rationalFKT_twoWeight_sample
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (firstCopies secondCopies : ℕ) :
    PlanarHom.FKTIsingMachines.value (2 : ℚ)
        (((input.toTwoLabelIsingCode selected).parallelLabel 0 firstCopies).parallelLabel
          1 secondCopies) =
      twoWeightIsingValue rationalExactField
        ((2 : ℚ) ^ firstCopies) ((2 : ℚ) ^ secondCopies)
        input selected := by
  let graph := input.toTwoLabelIsingCode selected
  have hvalid : graph.Valid 2 0 :=
    input.toTwoLabelIsingCode_valid selected
  have hplanar : graph.PlanarValid 2 0 :=
    input.toTwoLabelIsingCode_planarValid selected
  have hmatrix :
      (fun label : Fin 2 => fun left right : Fin 2 =>
        twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
          ((2 : ℚ) ^ secondCopies) label
          (finTwoEquiv left) (finTwoEquiv right)) =
      twoLabelIsingMatrixField rationalExactField
        ((2 : ℚ) ^ firstCopies) ((2 : ℚ) ^ secondCopies) := by
    funext label left right
    fin_cases label <;> fin_cases left <;> fin_cases right <;>
      simp [twoLabelIsingMatrixField, twoLabelIsingMatrix,
        PlanarHom.FKTIsingMachines.matrix]
  have hunary :
      (fun label : Fin 0 => fun colour : Fin 2 =>
        (Fin.elim0 label : Bool → ℚ) (finTwoEquiv colour)) =
      (fun label : Fin 0 => Fin.elim0 label) := by
    funext label
    exact Fin.elim0 label
  have hcolors :=
    MixedCode.evaluate_color_equiv finTwoEquiv graph hvalid
      (twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
        ((2 : ℚ) ^ secondCopies))
      (fun label : Fin 0 => Fin.elim0 label)
      (fun _ => 1)
  calc
    PlanarHom.FKTIsingMachines.value (2 : ℚ)
        ((graph.parallelLabel 0 firstCopies).parallelLabel 1 secondCopies) =
      graph.evaluate hvalid
        (twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
          ((2 : ℚ) ^ secondCopies))
        (fun label : Fin 0 => Fin.elim0 label)
        (fun _ => 1) :=
      rationalFKT_twoLabel_sample graph hplanar firstCopies secondCopies
    _ = graph.evaluate hvalid
        (twoLabelIsingMatrixField rationalExactField
          ((2 : ℚ) ^ firstCopies) ((2 : ℚ) ^ secondCopies))
        (fun label : Fin 0 => Fin.elim0 label)
        (fun _ => 1) := by
      simpa only [hmatrix, hunary] using hcolors.symm
    _ = twoWeightIsingValue rationalExactField
          ((2 : ℚ) ^ firstCopies) ((2 : ℚ) ^ secondCopies)
          input selected :=
      (twoWeightIsingValue_eq_twoLabelMixed rationalExactField
        _ _ input selected).symm

/-- The two-weight public sum commutes with rational inclusion into
every supplied exact algebraic field. -/
theorem rationalTwoWeight_algebraMap
    (field : ExactFieldPresentation)
    (first second : ℚ)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (algebraMap ℚ field.K)
        (twoWeightIsingValue rationalExactField first second input selected) =
      twoWeightIsingValue field
        ((algebraMap ℚ field.K) first)
        ((algebraMap ℚ field.K) second) input selected := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  change (algebraMap ℚ field.K)
      (∑ assignment : Fin input.val.vertices → Fin 2,
        ∏ edge : Fin input.val.edges.length,
          if assignment (graph.src edge) = assignment (graph.dst edge)
          then (1 : ℚ) else if selected edge then second else first) =
    ∑ assignment : Fin input.val.vertices → Fin 2,
      ∏ edge : Fin input.val.edges.length,
        if assignment (graph.src edge) = assignment (graph.dst edge)
        then (1 : field.K)
        else if selected edge then (algebraMap ℚ field.K) second
        else (algebraMap ℚ field.K) first
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro edge _
  split_ifs <;> simp

/-- A rational FKT sample, embedded in the target field, is exactly
the public two-weight sum at its pair of interpolation nodes. -/
theorem isingTwoWeightSample_algebraMap
    (field : ExactFieldPresentation)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (firstCopies secondCopies : ℕ) :
    (algebraMap ℚ field.K)
      (PlanarHom.FKTIsingMachines.value (2 : ℚ)
        (((input.toTwoLabelIsingCode selected).parallelLabel 0 firstCopies).parallelLabel
          1 secondCopies)) =
      twoWeightIsingValue field
        (isingParallelNode field firstCopies)
        (isingParallelNode field secondCopies)
        input selected := by
  rw [rationalFKT_twoWeight_sample]
  exact rationalTwoWeight_algebraMap field _ _ input selected

end SymPlGH.GHStatement
