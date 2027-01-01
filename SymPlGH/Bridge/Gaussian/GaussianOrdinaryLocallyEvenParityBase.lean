module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenPrincipalProduct
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParityComplete

/-!
# Locally even assignments satisfy the costed chart parity system

The vertex parity solver concerns occupied mode counts, not nonzero
chart coefficients. An assignment with all occupied vertex blocks
even satisfies its exact public row equations even if some local
Pfaffians or scalars are zero. This lets the corrected signing be
analyzed over the entire even-parity sector.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

variable {P : Presentation 2}

private theorem modTwo_even_sum_eq
    (a b : ℕ) (heven : (a + b) % 2 = 0) :
    (a : ZMod 2) = b := by
  have hzero : ((a + b : ℕ) : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr
      (Nat.even_iff.mpr heven)
  rw [Nat.cast_add] at hzero
  have hself : (b : ZMod 2) + b = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    (a : ZMod 2) = (a : ZMod 2) + ((b : ZMod 2) + b) := by
      rw [hself, add_zero]
    _ = (b : ZMod 2) := by
      rw [← add_assoc, hzero, zero_add]

/-- Even occupied-plus-auxiliary size gives the row's actual parity
equation, with no hypothesis on its table coefficient. -/
theorem ordinaryEvenRow_parity
    {e : ℕ} {s : Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2)
    (heven :
      ((occupiedBooleanPorts
        (ordinaryRowLocalAssignment row harity assignment)).card +
          chart.auxiliaryCount) % 2 = 0) :
    rowParitySum row (ordinaryOccupationBits assignment) =
      (chart.auxiliaryCount : ZMod 2) := by
  rw [rowParitySum_ordinaryOccupationBits]
  let transport : Fin row.ports.length ≃ Fin s.arity :=
    (Fin.castOrderIso harity).toEquiv
  have hcard :
      (occupiedBooleanPorts
        (fun port : Fin row.ports.length =>
          assignment (row.ports.get port))).card =
      (occupiedBooleanPorts
        (fun port : Fin s.arity =>
          assignment (row.ports.get
            ⟨port.val, by simp [harity]⟩))).card := by
    apply Finset.card_equiv transport
    intro port
    simp [occupiedBooleanPorts, transport]
  rw [hcard]
  exact modTwo_even_sum_eq _ _ heven

/-- Under a locally even assignment, the parity of the occupied ports of a left row equals the
    auxiliary count of its chart modulo `2`. -/
theorem ordinaryLocallyEven_leftRow_parity
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    rowParitySum row (ordinaryOccupationBits assignment) =
      (chart.auxiliaryCount : ZMod 2) := by
  intro row hvalid chart
  let selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length :=
    ⟨index, by rw [rawCodeOrdinaryNumericPlacedBlocks_length]; omega⟩
  have hwordEven := heven selected
  have hlength := ordinaryActualLeftVertex_wordLength
    tables input assignment index hindex
  dsimp only at hlength
  have hchartEven :
      ((occupiedBooleanPorts
        (ordinaryRowLocalAssignment row hvalid.2 assignment)).card +
          chart.auxiliaryCount) % 2 = 0 := by
    rw [← hlength]
    exact hwordEven
  exact ordinaryEvenRow_parity chart row hvalid.2
    assignment hchartEven

/-- Under a locally even assignment, the parity of the occupied ports of a right row equals the
    auxiliary count of its chart modulo `2`. -/
theorem ordinaryLocallyEven_rightRow_parity
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    rowParitySum row (ordinaryOccupationBits assignment) =
      (chart.auxiliaryCount : ZMod 2) := by
  intro row hvalid chart
  let selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length :=
    ⟨input.val.left.length + index, by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega⟩
  have hwordEven := heven selected
  have hlength := ordinaryActualRightVertex_wordLength
    tables input assignment index hindex
  dsimp only at hlength
  have hchartEven :
      ((occupiedBooleanPorts
        (ordinaryRowLocalAssignment row hvalid.2 assignment)).card +
          chart.auxiliaryCount) % 2 = 0 := by
    rw [← hlength]
    exact hwordEven
  exact ordinaryEvenRow_parity chart row hvalid.2
    assignment hchartEven

/-- Every locally even assignment is itself a solution of the
printed chart vertex-parity equations. -/
theorem ordinaryLocallyEven_parityBase
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    OrdinaryChartParityBase tables input.val
      (ordinaryOccupationBits assignment) := by
  constructor
  · intro index
    let row := input.val.left.get index
    let hvalid := input.property.1.1 row
      (List.get_mem input.val.left index)
    refine ⟨⟨row.label, hvalid.1⟩, rfl, ?_⟩
    exact ordinaryLocallyEven_leftRow_parity
      tables input assignment heven index.val index.isLt
  · intro index
    let row := input.val.right.get index
    let hvalid := input.property.1.2.1 row
      (List.get_mem input.val.right index)
    refine ⟨⟨row.label, hvalid.1⟩, rfl, ?_⟩
    exact ordinaryLocallyEven_rightRow_parity
      tables input assignment heven index.val index.isLt

/-- Any locally even term differs from any successful solver base by
an even public edge flow, including when a chart value vanishes. -/
theorem ordinaryLocallyEven_add_parityBase_evenFlow
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (base : Fin input.val.edgeCount → ZMod 2)
    (hbase : OrdinaryChartParityBase tables input.val base) :
    ordinaryOccupationBits assignment + base ∈
      evenEdgeFlows input.val := by
  have hterm := ordinaryLocallyEven_parityBase
    tables input assignment heven
  constructor
  · intro row hrow
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hrow
    obtain ⟨i, hi, htermRow⟩ := hterm.1 index
    obtain ⟨j, hj, hbaseRow⟩ := hbase.1 index
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst j
    simp only [rowParitySum, Pi.add_apply,
      Finset.sum_add_distrib]
    change rowParitySum (input.val.left.get index)
        (ordinaryOccupationBits assignment) +
      rowParitySum (input.val.left.get index) base = 0
    rw [htermRow, hbaseRow]
    exact CharTwo.add_self_eq_zero _
  · intro row hrow
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hrow
    obtain ⟨i, hi, htermRow⟩ := hterm.2 index
    obtain ⟨j, hj, hbaseRow⟩ := hbase.2 index
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    subst j
    simp only [rowParitySum, Pi.add_apply,
      Finset.sum_add_distrib]
    change rowParitySum (input.val.right.get index)
        (ordinaryOccupationBits assignment) +
      rowParitySum (input.val.right.get index) base = 0
    rw [htermRow, hbaseRow]
    exact CharTwo.add_self_eq_zero _

/-- A locally even assignment witnesses a concrete solution of the
costed numeric vertex-parity system. -/
theorem ordinaryLocallyEven_numericSolution
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    NumericIncidenceSolution
      (numericOrdinaryVertexTargets tables input.val.toNumeric)
      (numericOrdinaryVertexEndpointPairs input.val.toNumeric)
      (ordinaryVectorList input.val
        (ordinaryOccupationBits assignment)) := by
  apply ordinaryParityBase_numericSolution
    tables input.val input.property.1
      (ordinaryVectorList input.val
        (ordinaryOccupationBits assignment))
  · simp
  · simpa using ordinaryLocallyEven_parityBase
      tables input assignment heven

/-- A locally even term forces the parity solver to return a base;
the returned base itself may have a zero chart coefficient. -/
theorem ordinaryLocallyEven_solver_some
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    ∃ baseBits : List Bool,
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits := by
  cases hresult :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val with
  | some bits => exact ⟨bits, rfl⟩
  | none =>
      have hno := solveNumericIncidenceParity_none_no_solution
        (numericOrdinaryVertexTargets tables input.val.toNumeric)
        (numericOrdinaryVertexEndpointPairs input.val.toNumeric)
        (by simpa only
          [rawCodeOrdinaryVertexParitySolverProgram_run]
            using hresult)
      exact False.elim (hno ⟨ordinaryVectorList input.val
        (ordinaryOccupationBits assignment),
        ordinaryLocallyEven_numericSolution
          tables input assignment heven⟩)

end SymPlGH.Bridge.Gaussian
