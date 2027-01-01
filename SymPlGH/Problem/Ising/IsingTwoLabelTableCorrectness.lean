module

public import SymPlGH.Problem.Ising.IsingTwoLabelTableMachine
public import SymPlGH.Problem.Ising.IsingTwoWeightInterpolation

/-!
# Correctness of the costed two-label FKT table

For a public plane graph and an edge mask, the inner and outer tables
are exactly the nested interpolation tables for the two edge weights.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

private theorem twoLabel_edge_length
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (input.toTwoLabelIsingCode selected).edges.length =
      input.val.edges.length := by
  simp [PlaneGraphInput.toTwoLabelIsingCode]

/-- Every inner row of the source machine is the official Ising value
at its two interpolation nodes. -/
theorem isingTwoLabelInnerTable_eq_official
    (field : ExactFieldPresentation)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (outer : ℕ) :
    isingTwoLabelInnerTable field
      ((input.val.edges.length + 1,
          input.toTwoLabelIsingCode selected), outer) =
      List.ofFn (fun index : Fin (input.val.edges.length + 1) =>
        (isingParallelNode field index.val,
          twoWeightIsingValue field
            (isingParallelNode field index.val)
            (isingParallelNode field (min (input.val.edges.length + 1) outer))
            input selected)) := by
  change (List.range (input.val.edges.length + 1)).map (fun inner =>
    isingTwoLabelInnerRow field
      (((input.val.edges.length + 1,
          input.toTwoLabelIsingCode selected), outer), inner)) = _
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  apply List.map_congr_left
  intro index _
  have hlt : index.val < input.val.edges.length + 1 := index.isLt
  have hmin : min (input.val.edges.length + 1) index.val =
      index.val := min_eq_right (Nat.le_of_lt hlt)
  change ((2 : field.K) ^ min (input.val.edges.length + 1) index.val,
      (algebraMap ℚ field.K)
        (PlanarHom.FKTIsingMachines.value (2 : ℚ)
          (((input.toTwoLabelIsingCode selected).parallelLabel 0
            (min (input.val.edges.length + 1) index.val)).parallelLabel 1
            (min (input.val.edges.length + 1) outer)))) = _
  rw [hmin]
  apply Prod.ext
  · simp [isingParallelNode, map_pow]
  · exact isingTwoWeightSample_algebraMap field input selected
      index.val (min (input.val.edges.length + 1) outer)

/-- The first recovery pass evaluates the first edge weight at each
second-weight node. -/
theorem isingTwoLabelOuterRow_eq_official
    (field : ExactFieldPresentation) (first : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (outer : Fin (input.val.edges.length + 1)) :
    isingTwoLabelOuterRow field first
      ((input.val.edges.length + 1,
          input.toTwoLabelIsingCode selected), outer.val) =
      (isingParallelNode field outer.val,
        twoWeightIsingValue field first
          (isingParallelNode field outer.val) input selected) := by
  have hmin : min (input.val.edges.length + 1) outer.val =
      outer.val := min_eq_right (Nat.le_of_lt outer.isLt)
  change ((2 : field.K) ^ min (input.val.edges.length + 1) outer.val,
      PlanarHom.MaterializedPolynomialInterpolationMachines.recover first
        (isingTwoLabelInnerTable field
          ((input.val.edges.length + 1,
            input.toTwoLabelIsingCode selected), outer.val))) = _
  rw [hmin, isingTwoLabelInnerTable_eq_official]
  simp only [hmin]
  apply Prod.ext
  · simp [isingParallelNode, map_pow]
  · exact twoWeightIsing_firstInterpolation field first
      (isingParallelNode field outer.val) input selected

/-- The fully materialized source table is the official outer
interpolation table. -/
theorem isingTwoLabelOuterTable_eq_official
    (field : ExactFieldPresentation) (first : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    isingTwoLabelOuterTable field first
      (input.toTwoLabelIsingCode selected) =
      List.ofFn (fun index : Fin (input.val.edges.length + 1) =>
        (isingParallelNode field index.val,
          twoWeightIsingValue field first
            (isingParallelNode field index.val) input selected)) := by
  change (List.range ((input.toTwoLabelIsingCode selected).edges.length + 1)).map
    (fun outer => isingTwoLabelOuterRow field first
      (((input.toTwoLabelIsingCode selected).edges.length + 1,
        input.toTwoLabelIsingCode selected), outer)) = _
  rw [twoLabel_edge_length]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  apply List.map_congr_left
  intro index _
  exact isingTwoLabelOuterRow_eq_official field first input selected index

/-- The costed rational FKT and nested interpolation machine recovers
the two-weight planar Ising value at any pair of fixed field elements. -/
theorem isingTwoLabelRecover_correct
    (field : ExactFieldPresentation) (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover second
      (isingTwoLabelOuterTable field first
        (input.toTwoLabelIsingCode selected)) =
      twoWeightIsingValue field first second input selected := by
  rw [isingTwoLabelOuterTable_eq_official]
  exact twoWeightIsing_secondInterpolation field first second input selected

end SymPlGH.GHStatement
