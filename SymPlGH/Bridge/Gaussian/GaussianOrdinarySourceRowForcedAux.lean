module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryNumericForcedAuxOrder
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlockModeWord

/-!
# Source-paid row blocks have the chart's occupied mode order

The numeric index list attached to each public source row has its
physical ports first, then the complete local auxiliary interval.
On a well-formed code the interval lies above all physical modes, so
the official occupation filter selects the chart's forced-auxiliary
positions in exactly the local packet order.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform

variable {P : Presentation 2}

/-- At a left public vertex, the actual source-paid block filtered by
the edge assignment has the chart's occupied physical positions,
followed by all its auxiliary positions, in local order. -/
theorem ordinaryRawCodeLeft_block_forcedAuxOrder
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < code.left.length) :
    let row := code.left[index]
    let physical := ordinaryRowNumericPhysicalWord false row.ports
    let auxiliary := (List.range
      (ordinaryRowAuxiliaryCount tables false row)).map
        (fun mode =>
          2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
            (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
              code).take index).sum + mode)
    let source :=
      ((rawCodeOrdinaryNumericPlacedBlocks tables code)[index]'(by
        rw [rawCodeOrdinaryNumericPlacedBlocks_length]
        omega)).indices
    source = physical ++ auxiliary ∧
      source.filter (ordinaryKeepNumericMode assignment) =
        List.ofFn (fun selected : Fin
          ((occupiedBooleanPorts
            (ordinaryRowNumericLocalAssignment
              false row.ports assignment)).card +
              auxiliary.length) =>
          (physical ++ auxiliary).get (Fin.cast (by
            simp : physical.length + auxiliary.length =
              (physical ++ auxiliary).length)
            (forcedAuxModeIndex
              (r := auxiliary.length)
              (occupiedBooleanPorts
                (ordinaryRowNumericLocalAssignment
                  false row.ports assignment)) selected))) := by
  intro row physical auxiliary source
  have hsource : source = physical ++ auxiliary := by
    simpa [source, row, physical, auxiliary,
      ordinaryRowNumericPhysicalWord,
      Bool.false_eq_true, ite_false] using
      rawCodeOrdinaryNumericPlacedBlocks_left_indices
        tables code hwell index hindex
  refine ⟨hsource, ?_⟩
  have haux : ∀ mode ∈ auxiliary,
      2 * code.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length code hwell]
    omega
  rw [hsource]
  exact ordinaryRowNumeric_filter_forcedAux
    false row.ports assignment auxiliary haux

/-- The right shore has the same local selected order, with physical
indices `2e+1` and an auxiliary prefix continuing after the left
shore. -/
theorem ordinaryRawCodeRight_block_forcedAuxOrder
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < code.right.length) :
    let row := code.right[index]
    let physical := ordinaryRowNumericPhysicalWord true row.ports
    let auxiliary := (List.range
      (ordinaryRowAuxiliaryCount tables true row)).map
        (fun mode =>
          2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
            (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
              code).take (code.left.length + index)).sum + mode)
    let source :=
      ((rawCodeOrdinaryNumericPlacedBlocks tables code)[code.left.length + index]'(by
          rw [rawCodeOrdinaryNumericPlacedBlocks_length]
          omega)).indices
    source = physical ++ auxiliary ∧
      source.filter (ordinaryKeepNumericMode assignment) =
        List.ofFn (fun selected : Fin
          ((occupiedBooleanPorts
            (ordinaryRowNumericLocalAssignment
              true row.ports assignment)).card +
              auxiliary.length) =>
          (physical ++ auxiliary).get (Fin.cast (by
            simp : physical.length + auxiliary.length =
              (physical ++ auxiliary).length)
            (forcedAuxModeIndex
              (r := auxiliary.length)
              (occupiedBooleanPorts
                (ordinaryRowNumericLocalAssignment
                  true row.ports assignment)) selected))) := by
  intro row physical auxiliary source
  have hsource : source = physical ++ auxiliary := by
    simpa [source, row, physical, auxiliary,
      ordinaryRowNumericPhysicalWord] using
      rawCodeOrdinaryNumericPlacedBlocks_right_indices
        tables code hwell index hindex
  refine ⟨hsource, ?_⟩
  have haux : ∀ mode ∈ auxiliary,
      2 * code.edgeCount ≤ mode := by
    intro mode hmode
    obtain ⟨localMode, _, rfl⟩ := List.mem_map.mp hmode
    rw [rawCodeOrdinaryEdgeTokensProgram_length code hwell]
    omega
  rw [hsource]
  exact ordinaryRowNumeric_filter_forcedAux
    true row.ports assignment auxiliary haux

set_option backward.proofsInPublic true in
/-- The left source-paid block carries the chart's local records,
before numeric placement changes their endpoints. -/
theorem ordinaryRawCodeLeft_block_records_chart
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.left.length)
    (hlabel : code.left[index].label < P.palette.left.length) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code)[index]'(by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega)).records =
        ordinaryLocalBorderedBlock
          (tables.left ⟨code.left[index].label, hlabel⟩) := by
  unfold rawCodeOrdinaryNumericPlacedBlocks
  rw [List.getElem_append_left (by
    simpa [ordinarySideNumericBlocks] using hindex)]
  simp only [ordinarySideNumericBlocks,
    List.getElem_mapIdx, List.getElem_map,
    ordinaryFlatRowNumericBlock]
  rw [flatRowOrdinaryLocalPacketProgram_run]
  simpa only [flattenRow, ordinaryLocalBorderedPacket]
    using congrArg (fun packet : OrdinaryLocalBorderedPacket P =>
      packet.2.2)
      (fixedOrdinaryLocalPackets_left_get tables
        ⟨code.left[index].label, hlabel⟩)

set_option backward.proofsInPublic true in
/-- The right source-paid block likewise retains the selected chart's
unplaced bordered records. -/
theorem ordinaryRawCodeRight_block_records_chart
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.right.length)
    (hlabel : code.right[index].label < P.palette.right.length) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code)[code.left.length + index]'(by
        rw [rawCodeOrdinaryNumericPlacedBlocks_length]
        omega)).records =
        ordinaryLocalBorderedBlock
          (tables.right ⟨code.right[index].label, hlabel⟩) := by
  unfold rawCodeOrdinaryNumericPlacedBlocks
  rw [List.getElem_append_right (by
    simp [ordinarySideNumericBlocks])]
  simp only [ordinarySideNumericBlocks,
    List.getElem_mapIdx, List.getElem_map,
    ordinaryFlatRowNumericBlock]
  simp only [List.length_mapIdx, List.length_map,
    Nat.add_sub_cancel_left]
  rw [flatRowOrdinaryLocalPacketProgram_run]
  simpa only [flattenRow, ordinaryLocalBorderedPacket]
    using congrArg (fun packet : OrdinaryLocalBorderedPacket P =>
      packet.2.2)
      (fixedOrdinaryLocalPackets_right_get tables
        ⟨code.right[index].label, hlabel⟩)

end SymPlGH.Bridge.Gaussian
