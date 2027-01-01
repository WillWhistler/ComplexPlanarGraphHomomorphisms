module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySparseDataProgram
public import SymPlGH.Problem.GaussianBlockPacketProgram

/-!
# Off-diagonal certificate for ordinary placed chart blocks

Official unit incidence prevents two ports of one vertex from
referring to the same edge. The physical map is therefore injective
inside each vertex, and the auxiliary suffix has fresh indices. This
establishes that every placed local record stays off diagonal.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Problem.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

private theorem row_ports_nodup_of_side_unit_incidence
    {e : ℕ} (rows : List (Row e))
    (hunit : ∀ edge : Fin e,
      (sidePorts rows).count edge = 1)
    (row : Row e) (hrow : row ∈ rows) :
    row.ports.Nodup := by
  have hside : (sidePorts rows).Nodup :=
    List.nodup_iff_count_le_one.mpr
      (fun edge => (hunit edge).le)
  obtain ⟨before, after, hsplit, _⟩ :=
    List.eq_append_cons_of_mem hrow
  rw [hsplit] at hside
  simp only [sidePorts, List.flatMap_append,
    List.flatMap_cons] at hside
  exact (List.nodup_append.mp
    (List.nodup_append.mp hside).2.1).1

/-- The placed block of a left row has no diagonal edges. -/
theorem flatRowOrdinaryPlacedBlockProgram_left_offDiagonal
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (physical : List Unit)
    (hlen : physical.length = code.edgeCount)
    (earlier : ℕ) :
    EdgeListOffDiagonal
      ((flatRowOrdinaryPlacedBlockProgram tables false).run
        ((physical, flattenRow row), earlier)) := by
  obtain ⟨hlabel, harity⟩ := hwell.1 row hrow
  let label : Fin P.palette.left.length := ⟨row.label, hlabel⟩
  let chart := tables.left label
  have hpacket :
      (flatRowOrdinaryLocalPacketProgram tables false).run
        (flattenRow row) =
          ordinaryLocalBorderedPacket chart := by
    rw [flatRowOrdinaryLocalPacketProgram_run]
    simpa only [flattenRow, chart, label] using
      fixedOrdinaryLocalPackets_left_get tables label
  have htokens :
      ((flatRowOrdinaryAuxiliaryTokensProgram tables false).run
        (flattenRow row)).length = chart.auxiliaryCount := by
    rw [show flattenRow row =
      (label.val, row.ports.map Fin.val) by rfl,
      flatRowOrdinaryAuxiliaryTokensProgram_left]
    simp [chart]
  exact flatRowOrdinaryPlacedBlockProgram_offDiagonal_of_chart
    tables false chart row physical earlier hlen harity
      (row_ports_nodup_of_side_unit_incidence code.left
        hwell.2.2.1 row hrow) hpacket htokens

/-- The placed block of a right row has no diagonal edges. -/
theorem flatRowOrdinaryPlacedBlockProgram_right_offDiagonal
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (row : Row code.edgeCount) (hrow : row ∈ code.right)
    (physical : List Unit)
    (hlen : physical.length = code.edgeCount)
    (earlier : ℕ) :
    EdgeListOffDiagonal
      ((flatRowOrdinaryPlacedBlockProgram tables true).run
        ((physical, flattenRow row), earlier)) := by
  obtain ⟨hlabel, harity⟩ := hwell.2.1 row hrow
  let label : Fin P.palette.right.length := ⟨row.label, hlabel⟩
  let chart := tables.right label
  have hpacket :
      (flatRowOrdinaryLocalPacketProgram tables true).run
        (flattenRow row) =
          ordinaryLocalBorderedPacket chart := by
    rw [flatRowOrdinaryLocalPacketProgram_run]
    simpa only [flattenRow, chart, label] using
      fixedOrdinaryLocalPackets_right_get tables label
  have htokens :
      ((flatRowOrdinaryAuxiliaryTokensProgram tables true).run
        (flattenRow row)).length = chart.auxiliaryCount := by
    rw [show flattenRow row =
      (label.val, row.ports.map Fin.val) by rfl,
      flatRowOrdinaryAuxiliaryTokensProgram_right]
    simp [chart]
  exact flatRowOrdinaryPlacedBlockProgram_offDiagonal_of_chart
    tables true chart row physical earlier hlen harity
      (row_ports_nodup_of_side_unit_incidence code.right
        hwell.2.2.2 row hrow) hpacket htokens

/-- All local blocks in the concrete official sparse packet have
distinct endpoints. The exact right-shore prefix value plays no role
in this diagonal certificate. -/
theorem rawCodeOrdinaryPlacedBlocksProgram_offDiagonal
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (block : List (NumericWeightedEdge P.K))
    (hblock : block ∈
      (rawCodeOrdinaryPlacedBlocksProgram tables).run code) :
    EdgeListOffDiagonal block := by
  rw [rawCodeOrdinaryPlacedBlocksProgram_run] at hblock
  have hlen :
      (rawCodeOrdinaryEdgeTokensProgram.run code).length =
        code.edgeCount :=
    rawCodeOrdinaryEdgeTokensProgram_length code hwell
  rcases List.mem_append.mp hblock with hleft | hright
  · rw [flatSideOrdinaryPlacedBlocksProgram_run] at hleft
    obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp hleft
    have hi' : i < code.left.length := by
      simpa using hi
    let row := code.left[i]
    have hrow : row ∈ code.left :=
      List.getElem_mem hi'
    have hflat : (code.left.map flattenRow)[i] =
        flattenRow row := by simp [row]
    rw [hflat] at heq
    rw [← heq]
    exact flatRowOrdinaryPlacedBlockProgram_left_offDiagonal
      tables code hwell row hrow
        (rawCodeOrdinaryEdgeTokensProgram.run code) hlen _
  · rw [flatSideOrdinaryPlacedBlocksProgram_run] at hright
    obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp hright
    have hi' : i < code.right.length := by
      simpa using hi
    let row := code.right[i]
    have hrow : row ∈ code.right :=
      List.getElem_mem hi'
    have hflat : (code.right.map flattenRow)[i] =
        flattenRow row := by simp [row]
    rw [hflat] at heq
    rw [← heq]
    exact flatRowOrdinaryPlacedBlockProgram_right_offDiagonal
      tables code hwell row hrow
        (rawCodeOrdinaryEdgeTokensProgram.run code) hlen _

/-- The local blocks of the sparse data are off the diagonal. -/
theorem planeInputOrdinarySparseDataProgram_localOffDiagonal
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    EdgeListOffDiagonal
      ((planeInputOrdinarySparseDataProgram tables).run input).2.1 := by
  rw [planeInputOrdinarySparseDataProgram_run,
    rawCodeOrdinarySparseDataProgram_run]
  exact edgeListOffDiagonal_flatten _
    (fun block hblock =>
      rawCodeOrdinaryPlacedBlocksProgram_offDiagonal
        tables input.val input.property.1 block hblock)

/-- The concrete ordinary sparse data is a certified even skew input.
An odd auxiliary total receives one zero-coupled dummy mode, so this
certificate does not assume a parity restriction on the palette. -/
theorem planeInputOrdinarySparseDataProgram_certified
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    IsCertifiedSparseMatrixData P
      ((planeInputOrdinarySparseDataProgram tables).run input) := by
  obtain ⟨m, hmode⟩ :=
    rawCodeOrdinaryEvenModeRangeProgram_even tables input.val
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [planeInputOrdinarySparseDataProgram_run,
      rawCodeOrdinarySparseDataProgram_run]
    exact hmode
  · exact planeInputOrdinarySparseDataProgram_localOffDiagonal
      tables input
  · rw [planeInputOrdinarySparseDataProgram_run,
      rawCodeOrdinarySparseDataProgram_run,
      rawCodeOrdinaryWireRecordsProgram_official P input]
    exact canonicalWireEdges_offDiagonal _ _

end SymPlGH.Bridge.Gaussian
