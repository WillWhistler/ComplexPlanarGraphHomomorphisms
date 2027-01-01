module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryAuxiliaryFramesProgram
public import SymPlGH.Bridge.Gaussian.GaussianBorderedAuxiliaryGlobalIndexProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.TM2.NatShift

/-!
# Global placement of supplied ordinary bordered chart blocks

For an edge numbered `e`, its left and right Boolean modes are `2e`
and `2e+1`. Every auxiliary mode follows the physical prefix of all
edges, with chart-local auxiliary order and left-then-right vertex
prefixes. These programs remap exact local records through that
explicit order. Their mathematical Pfaffian contraction sign remains
a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

abbrev ordinaryPairEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- The bit encoding of global edges: a numeric pair and a field weight. -/
noncomputable abbrev ordinaryGlobalEdgeEncoding
    (P : Presentation 2) :=
  prodBitEncoding ordinaryPairEncoding P.bitEncoding

/-- The bit encoding of global blocks. -/
noncomputable abbrev ordinaryGlobalBlockEncoding
    (P : Presentation 2) :=
  listBitEncoding (ordinaryGlobalEdgeEncoding P)

/-- The bit encoding of lists of global blocks. -/
noncomputable abbrev ordinaryGlobalBlocksEncoding
    (P : Presentation 2) :=
  listBitEncoding (ordinaryGlobalBlockEncoding P)

abbrev ordinaryVertexContextEncoding :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    flatRowEncoding

abbrev ordinaryVertexInputEncoding :=
  prodBitEncoding ordinaryVertexContextEncoding
    natBitEncoding

/-- The global numeric mode positions of one chart's ordered physical
ports and its local auxiliary modes. -/
noncomputable def flatRowOrdinaryGlobalIndicesProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program ((List Unit × FlatRow) × ℕ) (List ℕ)
      ordinaryVertexInputEncoding
      (listBitEncoding natBitEncoding) := by
  let context := projectFirst ordinaryVertexContextEncoding
    natBitEncoding
  let physicalPairs := (projectFirst
    (listBitEncoding unitBitEncoding)
    flatRowEncoding).comp context
  let row := (projectSecond
    (listBitEncoding unitBitEncoding)
    flatRowEncoding).comp context
  let earlier := projectSecond ordinaryVertexContextEncoding
    natBitEncoding
  let ports := (projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)).comp row
  let physical := (mapFramedList
    (if right then
      SymPlGH.Complexity.TM2NatShift.doubleAddOneProgram
     else
      SymPlGH.Complexity.TM2NatShift.doubleProgram)).comp ports
  let tokens := (flatRowOrdinaryAuxiliaryTokensProgram
    tables right).comp row
  let auxiliary := numericBorderedAuxiliaryGlobalIndicesProgram.comp
    (((lengthFramedList unitBitEncoding).comp physicalPairs).fanout
      (earlier.fanout tokens))
  exact (appendFramedList natBitEncoding).comp
    (physical.fanout auxiliary)

/-- The global indices program places the local modes of a row after the earlier modes. -/
theorem flatRowOrdinaryGlobalIndicesProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (physicalPairs : List Unit)
    (row : FlatRow) (earlier : ℕ) :
    (flatRowOrdinaryGlobalIndicesProgram tables right).run
        ((physicalPairs, row), earlier) =
      (row.2.map fun edge =>
        if right then 2 * edge + 1 else 2 * edge) ++
      (List.range
        ((flatRowOrdinaryAuxiliaryTokensProgram tables right).run
          row).length).map fun mode =>
        2 * physicalPairs.length + earlier + mode := by
  change
    ((mapFramedList
      (if right then
        SymPlGH.Complexity.TM2NatShift.doubleAddOneProgram
       else
        SymPlGH.Complexity.TM2NatShift.doubleProgram)).run
          row.2) ++
      numericBorderedAuxiliaryGlobalIndicesProgram.run
        (physicalPairs.length, (earlier,
          (flatRowOrdinaryAuxiliaryTokensProgram tables right).run
            row)) = _
  rw [numericBorderedAuxiliaryGlobalIndicesProgram_run]
  cases right <;> simp [SymPlGH.Complexity.TM2NatShift.doubleProgram,
    SymPlGH.Complexity.TM2NatShift.doubleAddOneProgram]

/-- Unit incidence at one shore makes the globally placed physical
indices distinct. The auxiliary suffix is also distinct and lies
beyond every physical endpoint. -/
theorem flatRowOrdinaryGlobalIndicesProgram_nodup
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (physicalPairs : List Unit)
    (row : FlatRow) (earlier : ℕ)
    (hports : row.2.Nodup)
    (hbounds : ∀ edge ∈ row.2,
      edge < physicalPairs.length) :
    ((flatRowOrdinaryGlobalIndicesProgram tables right).run
      ((physicalPairs, row), earlier)).Nodup := by
  rw [flatRowOrdinaryGlobalIndicesProgram_run]
  apply List.nodup_append.mpr
  constructor
  · apply hports.map
    intro first second h
    cases right <;> dsimp at h <;> omega
  constructor
  · apply List.nodup_range.map
    intro first second h
    dsimp at h
    omega
  · intro physical hphysical auxiliary hauxiliary
    obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hphysical
    obtain ⟨mode, hmode, rfl⟩ := List.mem_map.mp hauxiliary
    have hedgeBound := hbounds edge hedge
    simp only [List.mem_range] at hmode
    split_ifs <;> omega

/-- Remap one exact local upper-pair record through the physically
printed global mode row. The coefficient and record orientation are
preserved. -/
noncomputable def numericPlacedOrdinaryEdgeProgram
    (P : Presentation 2) :
    Program (List ℕ × NumericWeightedEdge P.K)
      (NumericWeightedEdge P.K)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (ordinaryGlobalEdgeEncoding P))
      (ordinaryGlobalEdgeEncoding P) := by
  let indices := projectFirst
    (listBitEncoding natBitEncoding)
    (ordinaryGlobalEdgeEncoding P)
  let record := projectSecond
    (listBitEncoding natBitEncoding)
    (ordinaryGlobalEdgeEncoding P)
  let endpoints := (projectFirst ordinaryPairEncoding
    P.bitEncoding).comp record
  let coefficient := (projectSecond ordinaryPairEncoding
    P.bitEncoding).comp record
  let localFirst := (projectFirst natBitEncoding
    natBitEncoding).comp endpoints
  let localSecond := (projectSecond natBitEncoding
    natBitEncoding).comp endpoints
  let placedFirst := (selectFramedListGetD natBitEncoding 0).comp
    (localFirst.fanout indices)
  let placedSecond := (selectFramedListGetD natBitEncoding 0).comp
    (localSecond.fanout indices)
  exact (placedFirst.fanout placedSecond).fanout coefficient

/-- The placed edge program renames the endpoints of a record by the indices. -/
@[simp] theorem numericPlacedOrdinaryEdgeProgram_run
    (P : Presentation 2) (indices : List ℕ)
    (record : NumericWeightedEdge P.K) :
    (numericPlacedOrdinaryEdgeProgram P).run (indices, record) =
      ((indices[record.1.1]?.getD 0,
        indices[record.1.2]?.getD 0), record.2) := rfl

/-- Injective global mode numbering preserves the off-diagonal
certificate of every exact local upper-pair record. -/
theorem numericPlacedOrdinaryEdges_offDiagonal
    (P : Presentation 2)
    (indices : List ℕ)
    (records : List (NumericWeightedEdge P.K))
    (hvalid : ∀ record ∈ records,
      record.1.1 < indices.length ∧
        record.1.2 < indices.length)
    (hnodup : indices.Nodup)
    (hdiag : EdgeListOffDiagonal records) :
    EdgeListOffDiagonal
      (records.map fun record =>
        (numericPlacedOrdinaryEdgeProgram P).run
          (indices, record)) := by
  intro edge hedge
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.mp hedge
  obtain ⟨hfirst, hsecond⟩ := hvalid record hrecord
  have hneq := hdiag record hrecord
  rw [numericPlacedOrdinaryEdgeProgram_run]
  simp only [List.getElem?_eq_getElem hfirst,
    List.getElem?_eq_getElem hsecond,
    Option.getD_some]
  intro heq
  exact hneq ((hnodup.getElem_inj_iff).mp heq)

/-- The entire fixed local bordered block after global placement. -/
noncomputable def flatRowOrdinaryPlacedBlockProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program ((List Unit × FlatRow) × ℕ)
      (List (NumericWeightedEdge P.K))
      ordinaryVertexInputEncoding
      (ordinaryGlobalBlockEncoding P) := by
  let context := projectFirst ordinaryVertexContextEncoding
    natBitEncoding
  let row := (projectSecond
    (listBitEncoding unitBitEncoding)
    flatRowEncoding).comp context
  let packet := (flatRowOrdinaryLocalPacketProgram
    tables right).comp row
  let rest := (projectSecond natBitEncoding
    (prodBitEncoding P.bitEncoding
      (ordinaryGlobalBlockEncoding P))).comp packet
  let block := (projectSecond P.bitEncoding
    (ordinaryGlobalBlockEncoding P)).comp rest
  exact (retainedWordRow
    (numericPlacedOrdinaryEdgeProgram P)).comp
      ((flatRowOrdinaryGlobalIndicesProgram tables right).fanout
        block)

/-- The placed block program of a row maps each record of the row's local packet to the pair of
    global indices of its two local positions, keeping the record's payload. -/
@[simp] theorem flatRowOrdinaryPlacedBlockProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (physicalPairs : List Unit)
    (row : FlatRow) (earlier : ℕ) :
    (flatRowOrdinaryPlacedBlockProgram tables right).run
        ((physicalPairs, row), earlier) =
      ((flatRowOrdinaryLocalPacketProgram tables right).run
        row).2.2.map fun record =>
          let indices :=
            (flatRowOrdinaryGlobalIndicesProgram tables right).run
              ((physicalPairs, row), earlier)
          ((indices[record.1.1]?.getD 0,
            indices[record.1.2]?.getD 0), record.2) := rfl

/-- The local packet certificate and one occurrence of each incident
edge imply that a placed chart block is still off diagonal. This
form works on either shore and at any auxiliary prefix. -/
theorem flatRowOrdinaryPlacedBlockProgram_offDiagonal_of_chart
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    {e : ℕ} (row : Row e)
    (physical : List Unit) (earlier : ℕ)
    (hlen : physical.length = e)
    (harity : row.ports.length = s.arity)
    (hports : row.ports.Nodup)
    (hpacket :
      (flatRowOrdinaryLocalPacketProgram tables right).run
        (flattenRow row) =
          ordinaryLocalBorderedPacket chart)
    (htokens :
      ((flatRowOrdinaryAuxiliaryTokensProgram tables right).run
        (flattenRow row)).length = chart.auxiliaryCount) :
    EdgeListOffDiagonal
      ((flatRowOrdinaryPlacedBlockProgram tables right).run
        ((physical, flattenRow row), earlier)) := by
  let indices :=
    (flatRowOrdinaryGlobalIndicesProgram tables right).run
      ((physical, flattenRow row), earlier)
  have hindexLength :
      indices.length = s.arity + chart.auxiliaryCount := by
    change
      ((flatRowOrdinaryGlobalIndicesProgram tables right).run
        ((physical, flattenRow row), earlier)).length = _
    rw [flatRowOrdinaryGlobalIndicesProgram_run,
      List.length_append, List.length_map, List.length_map,
      List.length_range, htokens]
    simp [flattenRow, harity]
  have hnumbered : (flattenRow row).2.Nodup := by
    change (row.ports.map Fin.val).Nodup
    exact hports.map Fin.val_injective
  have hbounded : ∀ edge ∈ (flattenRow row).2,
      edge < physical.length := by
    intro edge hedge
    change edge ∈ row.ports.map Fin.val at hedge
    obtain ⟨port, _, rfl⟩ := List.mem_map.mp hedge
    rw [hlen]
    exact port.isLt
  have hindices : indices.Nodup :=
    flatRowOrdinaryGlobalIndicesProgram_nodup
      tables right physical (flattenRow row) earlier
        hnumbered hbounded
  rw [flatRowOrdinaryPlacedBlockProgram_run, hpacket]
  change EdgeListOffDiagonal
    ((ordinaryLocalBorderedBlock chart).map fun record =>
      (numericPlacedOrdinaryEdgeProgram P).run
        (indices, record))
  apply numericPlacedOrdinaryEdges_offDiagonal P indices
    (ordinaryLocalBorderedBlock chart)
  · intro record hrecord
    obtain ⟨hfirst, hsecond⟩ :=
      ordinaryLocalBorderedBlock_endpoints_lt
        chart record hrecord
    rw [hindexLength]
    exact ⟨hfirst, hsecond⟩
  · exact hindices
  · exact ordinaryLocalBorderedBlock_offDiagonal chart

abbrev ordinarySideRowsOffsetsEncoding :=
  prodBitEncoding (listBitEncoding flatRowEncoding)
    (listBitEncoding natBitEncoding)

abbrev ordinarySideInputEncoding :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    ordinarySideRowsOffsetsEncoding

/-- Apply the checked one-vertex placer to every physically framed
row of one shore, retaining the edge-token row. -/
noncomputable def flatSideOrdinaryPlacedBlocksProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program (List Unit × (List FlatRow × List ℕ))
      (List (List (NumericWeightedEdge P.K)))
      ordinarySideInputEncoding
      (ordinaryGlobalBlocksEncoding P) := by
  let physical := projectFirst
    (listBitEncoding unitBitEncoding)
    ordinarySideRowsOffsetsEncoding
  let rowsOffsets := projectSecond
    (listBitEncoding unitBitEncoding)
    ordinarySideRowsOffsetsEncoding
  let paired := (zipFramedListsWithDefault
    flatRowEncoding natBitEncoding 0).comp rowsOffsets
  let client : Program (List Unit × (FlatRow × ℕ))
      (List (NumericWeightedEdge P.K))
      (prodBitEncoding (listBitEncoding unitBitEncoding)
        (prodBitEncoding flatRowEncoding natBitEncoding))
      (ordinaryGlobalBlockEncoding P) :=
    (flatRowOrdinaryPlacedBlockProgram tables right).comp
      (associateLeftProduct
        (listBitEncoding unitBitEncoding)
        flatRowEncoding natBitEncoding)
  exact (retainedWordRow client).comp
    (physical.fanout paired)

/-- The placed blocks program of a side runs the placed block program on each row, with the prefix
    at that row's index (default `0`) as the earlier count. -/
theorem flatSideOrdinaryPlacedBlocksProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (physical : List Unit)
    (rows : List FlatRow) (prefixes : List ℕ) :
    (flatSideOrdinaryPlacedBlocksProgram tables right).run
        (physical, (rows, prefixes)) =
      rows.mapIdx fun index row =>
        (flatRowOrdinaryPlacedBlockProgram tables right).run
          ((physical, row), prefixes[index]?.getD 0) := by
  simp [flatSideOrdinaryPlacedBlocksProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  funext i
  rfl

/-- All public local blocks, placed in one global mode numbering and
listed in the original left-then-right vertex order. -/
noncomputable def rawCodeOrdinaryPlacedBlocksProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode
      (List (List (NumericWeightedEdge P.K)))
      rawCodeBitEncoding (ordinaryGlobalBlocksEncoding P) := by
  let physical := rawCodeOrdinaryEdgeTokensProgram
  let prefixes := rawCodeOrdinaryAuxiliaryPrefixProgram tables
  let sides := rawCodeFlatSidesProgram
  let leftRows := (projectFirst
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  let rightRows := (projectSecond
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  let leftCount := (lengthFramedList flatRowEncoding).comp
    leftRows
  let splitPrefixes := (splitAtFramedList natBitEncoding).comp
    (leftCount.fanout prefixes)
  let leftPrefixes := (projectFirst
    (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)).comp splitPrefixes
  let rightPrefixes := (projectSecond
    (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)).comp splitPrefixes
  let leftBlocks :=
    (flatSideOrdinaryPlacedBlocksProgram tables false).comp
      (physical.fanout (leftRows.fanout leftPrefixes))
  let rightBlocks :=
    (flatSideOrdinaryPlacedBlocksProgram tables true).comp
      (physical.fanout (rightRows.fanout rightPrefixes))
  exact (appendFramedList (ordinaryGlobalBlockEncoding P)).comp
    (leftBlocks.fanout rightBlocks)

/-- The placed blocks program of a raw code concatenates the placed blocks of the flattened left
    rows and of the flattened right rows, splitting the auxiliary prefixes at the number of left
    rows. -/
theorem rawCodeOrdinaryPlacedBlocksProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryPlacedBlocksProgram tables).run code =
      let physical := rawCodeOrdinaryEdgeTokensProgram.run code
      let prefixes :=
        (rawCodeOrdinaryAuxiliaryPrefixProgram tables).run code
      (flatSideOrdinaryPlacedBlocksProgram tables false).run
          (physical,
            (code.left.map flattenRow,
              prefixes.take code.left.length)) ++
        (flatSideOrdinaryPlacedBlocksProgram tables true).run
          (physical,
            (code.right.map flattenRow,
              prefixes.drop code.left.length)) := by
  change
    (flatSideOrdinaryPlacedBlocksProgram tables false).run
        (rawCodeOrdinaryEdgeTokensProgram.run code,
          ((rawCodeFlatSidesProgram.run code).1,
            ((rawCodeOrdinaryAuxiliaryPrefixProgram tables).run
              code).take
              (rawCodeFlatSidesProgram.run code).1.length)) ++
      (flatSideOrdinaryPlacedBlocksProgram tables true).run
        (rawCodeOrdinaryEdgeTokensProgram.run code,
          ((rawCodeFlatSidesProgram.run code).2,
            ((rawCodeOrdinaryAuxiliaryPrefixProgram tables).run
              code).drop
              (rawCodeFlatSidesProgram.run code).1.length)) = _
  rw [rawCodeFlatSidesProgram_run]
  simp only [List.length_map]

end SymPlGH.Bridge.Gaussian
