module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySourceRowLocalCell

/-!
# Official ordinary vertex cells from their supplied charts

At each public vertex, the occupied source-paid numeric mode word
has the chart's local order and the signed sparse packet has the
chart's bordered cells. These are the concrete per-vertex equalities
needed to identify the even-block Pfaffians with row coefficients.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- The actual filtered left vertex word has exactly the dimension
of its occupied bordered chart matrix. -/
theorem ordinaryActualLeftVertex_wordLength
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val)[index]'(by
          rw [rawCodeOrdinaryNumericPlacedBlocks_length]
          omega)
    (selected.indices.filter
      (ordinaryKeepNumericMode assignment)).length =
      occupied.card + chart.auxiliaryCount := by
  intro row hvalid chart occupied selected
  let auxiliary := (List.range
    (ordinaryRowAuxiliaryCount tables false row)).map
      (fun mode =>
        2 * (rawCodeOrdinaryEdgeTokensProgram.run input.val).length +
          (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
            input.val).take index).sum + mode)
  have hsource : selected.indices =
      ordinaryRowNumericPhysicalWord false row.ports ++
        auxiliary :=
    (ordinaryRawCodeLeft_block_forcedAuxOrder
      tables input.val input.property.1 assignment index hindex).1
  have haux : ∀ mode ∈ auxiliary,
      2 * input.val.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length
      input.val input.property.1]
    omega
  have hlength := ordinaryRowNumeric_filter_chartLength_of_source
    (P := P) false row hvalid.2 assignment auxiliary
      selected.indices hsource haux
  simpa [occupied, chart, auxiliary,
    ordinaryRowAuxiliaryCount_left_chart tables row hvalid.1]
    using hlength

/-- The corresponding right vertex length includes its source-paid
auxiliary rank and no modes from earlier vertices. -/
theorem ordinaryActualRightVertex_wordLength
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val)[input.val.left.length + index]'(by
          rw [rawCodeOrdinaryNumericPlacedBlocks_length]
          omega)
    (selected.indices.filter
      (ordinaryKeepNumericMode assignment)).length =
      occupied.card + chart.auxiliaryCount := by
  intro row hvalid chart occupied selected
  let auxiliary := (List.range
    (ordinaryRowAuxiliaryCount tables true row)).map
      (fun mode =>
        2 * (rawCodeOrdinaryEdgeTokensProgram.run input.val).length +
          (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
            input.val).take
              (input.val.left.length + index)).sum + mode)
  have hsource : selected.indices =
      ordinaryRowNumericPhysicalWord true row.ports ++
        auxiliary :=
    (ordinaryRawCodeRight_block_forcedAuxOrder
      tables input.val input.property.1 assignment index hindex).1
  have haux : ∀ mode ∈ auxiliary,
      2 * input.val.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length
      input.val input.property.1]
    omega
  have hlength := ordinaryRowNumeric_filter_chartLength_of_source
    (P := P) true row hvalid.2 assignment auxiliary
      selected.indices hsource haux
  simpa [occupied, chart, auxiliary,
    ordinaryRowAuxiliaryCount_right_chart tables row hvalid.1]
    using hlength

/-- The official signed local matrix at an occupied left source row
is the bordered chart matrix on exactly the chosen port positions. -/
theorem ordinaryActualLeftVertex_chartCell
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    ∀ i j : Fin (occupied.card + chart.auxiliaryCount),
      let selected :=
        (rawCodeOrdinaryNumericPlacedBlocks
          tables input.val)[index]'(by
            rw [rawCodeOrdinaryNumericPlacedBlocks_length]
            omega)
      numericSkewCell
        (((selected.indices.filter
          (ordinaryKeepNumericMode assignment))[i.val]?.getD 0),
         ((selected.indices.filter
          (ordinaryKeepNumericMode assignment))[j.val]?.getD 0))
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 =
        borderedOccupiedQuadratic chart.quadratic chart.linear
          occupied i j := by
  intro row hvalid chart occupied i j selected
  let auxiliary := (List.range
    (ordinaryRowAuxiliaryCount tables false row)).map
      (fun mode =>
        2 * (rawCodeOrdinaryEdgeTokensProgram.run input.val).length +
          (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
            input.val).take index).sum + mode)
  have hsource : selected.indices =
      ordinaryRowNumericPhysicalWord false row.ports ++
        auxiliary := by
    exact (ordinaryRawCodeLeft_block_forcedAuxOrder
      tables input.val input.property.1 assignment index hindex).1
  have haux : ∀ mode ∈ auxiliary,
      2 * input.val.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length
      input.val input.property.1]
    omega
  have hauxLength : auxiliary.length = chart.auxiliaryCount := by
    simp [auxiliary, chart,
      ordinaryRowAuxiliaryCount_left_chart
        tables row hvalid.1]
  have hsize : selected.indices.length =
      (P.palette.left.get ⟨row.label, hvalid.1⟩).arity +
        chart.auxiliaryCount := by
    rw [hsource, List.length_append, hauxLength]
    simpa only [ordinaryRowNumericPhysicalWord,
      List.length_map] using
      congrArg (fun count => count + chart.auxiliaryCount)
        hvalid.2
  have hrecords : selected.records =
      ordinaryLocalBorderedBlock chart := by
    exact ordinaryRawCodeLeft_block_records_chart
      tables input.val index hindex hvalid.1
  have hsizeAux : selected.indices.length =
      (P.palette.left.get ⟨row.label, hvalid.1⟩).arity +
        auxiliary.length := by
    simpa only [hauxLength] using hsize
  have hfiltered :
      selected.indices.filter
        (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun chosen : Fin
        (occupied.card + chart.auxiliaryCount) =>
        selected.indices.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex
              (r := chart.auxiliaryCount)
              occupied chosen))) := by
    have h := ordinaryRowNumeric_filter_chartOrder_of_source
      (P := P) false row hvalid.2 assignment
        auxiliary selected.indices hsource haux hsizeAux
    calc
      selected.indices.filter
          (ordinaryKeepNumericMode assignment) =
        List.ofFn (fun chosen : Fin
          (occupied.card + auxiliary.length) =>
          selected.indices.get
            (Fin.cast hsizeAux.symm
              (forcedAuxModeIndex
                (r := auxiliary.length)
                occupied chosen))) := by
          simpa only [occupied] using h
      _ = _ := forcedAuxSourceWord_auxCast
        hauxLength occupied selected.indices hsizeAux
  let indexFin : Fin
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).length :=
    ⟨index, by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega⟩
  exact ordinarySourceRow_filteredCell_eq_chart
    tables signing input indexFin chart hsize hrecords
      (ordinaryKeepNumericMode assignment) occupied
      hfiltered i j

/-- The right source row has the same chart-cell identity. Its
auxiliary prefix includes every left vertex and all preceding right
vertices, exactly as in the official compiler. -/
theorem ordinaryActualRightVertex_chartCell
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    ∀ i j : Fin (occupied.card + chart.auxiliaryCount),
      let selected :=
        (rawCodeOrdinaryNumericPlacedBlocks
          tables input.val)[input.val.left.length + index]'(by
            rw [rawCodeOrdinaryNumericPlacedBlocks_length]
            omega)
      numericSkewCell
        (((selected.indices.filter
          (ordinaryKeepNumericMode assignment))[i.val]?.getD 0),
         ((selected.indices.filter
          (ordinaryKeepNumericMode assignment))[j.val]?.getD 0))
        ((planeInputOrdinarySignedSparseDataProgram
          tables signing).run input).2.1 =
        borderedOccupiedQuadratic chart.quadratic chart.linear
          occupied i j := by
  intro row hvalid chart occupied i j selected
  let auxiliary := (List.range
    (ordinaryRowAuxiliaryCount tables true row)).map
      (fun mode =>
        2 * (rawCodeOrdinaryEdgeTokensProgram.run input.val).length +
          (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
            input.val).take
              (input.val.left.length + index)).sum + mode)
  have hsource : selected.indices =
      ordinaryRowNumericPhysicalWord true row.ports ++
        auxiliary := by
    exact (ordinaryRawCodeRight_block_forcedAuxOrder
      tables input.val input.property.1 assignment index hindex).1
  have haux : ∀ mode ∈ auxiliary,
      2 * input.val.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length
      input.val input.property.1]
    omega
  have hauxLength : auxiliary.length = chart.auxiliaryCount := by
    simp [auxiliary, chart,
      ordinaryRowAuxiliaryCount_right_chart
        tables row hvalid.1]
  have hsize : selected.indices.length =
      (P.palette.right.get ⟨row.label, hvalid.1⟩).arity +
        chart.auxiliaryCount := by
    rw [hsource, List.length_append, hauxLength]
    simpa only [ordinaryRowNumericPhysicalWord,
      List.length_map] using
      congrArg (fun count => count + chart.auxiliaryCount)
        hvalid.2
  have hrecords : selected.records =
      ordinaryLocalBorderedBlock chart := by
    exact ordinaryRawCodeRight_block_records_chart
      tables input.val index hindex hvalid.1
  have hsizeAux : selected.indices.length =
      (P.palette.right.get ⟨row.label, hvalid.1⟩).arity +
        auxiliary.length := by
    simpa only [hauxLength] using hsize
  have hfiltered :
      selected.indices.filter
        (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun chosen : Fin
        (occupied.card + chart.auxiliaryCount) =>
        selected.indices.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex
              (r := chart.auxiliaryCount)
              occupied chosen))) := by
    have h := ordinaryRowNumeric_filter_chartOrder_of_source
      (P := P) true row hvalid.2 assignment
        auxiliary selected.indices hsource haux hsizeAux
    calc
      selected.indices.filter
          (ordinaryKeepNumericMode assignment) =
        List.ofFn (fun chosen : Fin
          (occupied.card + auxiliary.length) =>
          selected.indices.get
            (Fin.cast hsizeAux.symm
              (forcedAuxModeIndex
                (r := auxiliary.length)
                occupied chosen))) := by
          simpa only [occupied] using h
      _ = _ := forcedAuxSourceWord_auxCast
        hauxLength occupied selected.indices hsizeAux
  let indexFin : Fin
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).length :=
    ⟨input.val.left.length + index, by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega⟩
  exact ordinarySourceRow_filteredCell_eq_chart
    tables signing input indexFin chart hsize hrecords
      (ordinaryKeepNumericMode assignment) occupied
      hfiltered i j

end SymPlGH.Bridge.Gaussian
