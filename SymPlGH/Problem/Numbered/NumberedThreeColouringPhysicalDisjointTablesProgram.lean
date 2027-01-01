module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalCellTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Numbered disjoint physical blocks for the triangular planarizer

The checked cell inventory is folded into one numeric rotation/pairing
table. All crossing blocks precede the marked prism blocks, each in
source cell order. The resulting code is the literal numbered disjoint
sum of those fixed maps. The seven-family request packet and per-block
offsets are retained for later physical joins. This module does not
perform any join or claim planarity or a colouring count for the joined
grid.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalCellTablesProgram
open Potts

set_option maxRecDepth 8192

abbrev N_numberedThreeColouringPhysicalDisjointTablesProgram := natBitEncoding
abbrev NL_numberedThreeColouringPhysicalDisjointTablesProgram := listBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev Rows_numberedThreeColouringPhysicalDisjointTablesProgram := prodBitEncoding NL_numberedThreeColouringPhysicalDisjointTablesProgram NL_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev Cell_numberedThreeColouringPhysicalDisjointTablesProgram := prodBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram N_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev CellRows_numberedThreeColouringPhysicalDisjointTablesProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram := listBitEncoding CellRows_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev Packet_numberedThreeColouringPhysicalDisjointTablesProgram := prodBitEncoding CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalDisjointTablesProgram.RowsList := listBitEncoding Rows_numberedThreeColouringPhysicalDisjointTablesProgram
open NumberedNumberedThreeColouringPhysicalDisjointTablesProgram
abbrev IndexedCellRows := prodBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram CellRows_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalDisjointTablesProgram.OffsetRow := prodBitEncoding Cell_numberedThreeColouringPhysicalDisjointTablesProgram N_numberedThreeColouringPhysicalDisjointTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalDisjointTablesProgram.OffsetRows := listBitEncoding OffsetRow
abbrev NumberedNumberedThreeColouringPhysicalDisjointTablesProgram.OffsetPacket := prodBitEncoding OffsetRows OffsetRows
private abbrev Mark := prodBitEncoding Cell_numberedThreeColouringPhysicalDisjointTablesProgram boolBitEncoding
private abbrev Marks := listBitEncoding Mark
private abbrev Join := prodBitEncoding Cell_numberedThreeColouringPhysicalDisjointTablesProgram Cell_numberedThreeColouringPhysicalDisjointTablesProgram
private abbrev Joins := listBitEncoding Join
private abbrev Triple := prodBitEncoding Cell_numberedThreeColouringPhysicalDisjointTablesProgram Join
private abbrev Triples := listBitEncoding Triple
private abbrev GridResourceEncoding :=
  prodBitEncoding Marks
    (prodBitEncoding Joins
      (prodBitEncoding Joins
        (prodBitEncoding Triples Joins)))
private abbrev FullResourceEncoding :=
  prodBitEncoding GridResourceEncoding
    (prodBitEncoding Joins Joins)

/-- Zero darts supply a uniform initial accumulator even when the
source graph has fewer than two vertices and no half-matrix cells. -/
def emptyBlockCode : MapCode :=
  ⟨0, id, id⟩

/-- The empty block code has empty Potts tables. -/
@[simp] theorem rawPottsTables_emptyBlockCode :
    rawPottsTables emptyBlockCode = ([], []) := by
  rfl

/-- The exact component order used by the public numeric fold. -/
def cellBlockCodes (requests : List ((ℕ × ℕ) × Bool)) :
    List MapCode :=
  requests.map (fun _ => booleanCrossGuardedCode) ++
    (requests.filter fun request => request.2).map
      (fun _ => prismPhysicalFullCode)

/-- The disjoint sum of the cell blocks of the requests. -/
def literalCellForestCode (requests : List ((ℕ × ℕ) × Bool)) :
    MapCode :=
  disjointSumList emptyBlockCode (cellBlockCodes requests)

/-- The empty block code is planar. -/
theorem emptyBlockCode_isPlanar : emptyBlockCode.IsPlanar := by decide

/-- Every cell block code is planar. -/
theorem cellBlockCodes_all_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    ∀ code ∈ cellBlockCodes requests, code.IsPlanar := by
  intro code hcode
  have hcross : booleanCrossGuardedCode.IsPlanar :=
    (booleanCrossGuardedCode.isPlanar_iff_isPlane_of_connected
      booleanCrossGuardedCode_isPlane.2.2.1
      booleanCrossGuardedCode_isPlane.2.1).mpr
        booleanCrossGuardedCode_isPlane
  have hprism : prismPhysicalFullCode.IsPlanar :=
    (prismPhysicalFullCode.isPlanar_iff_isPlane_of_connected
      prismPhysicalFullCode_isPlane.2.2.1
      prismPhysicalFullCode_isPlane.2.1).mpr
        prismPhysicalFullCode_isPlane
  simp only [cellBlockCodes, List.mem_append, List.mem_map] at hcode
  rcases hcode with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact hcross
  · exact hprism

/-- Before any requested joins, the literal physical block forest is
planar componentwise, including the empty-grid case. -/
theorem literalCellForestCode_isPlanar
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestCode requests).IsPlanar := by
  exact disjointSumList_isPlanar emptyBlockCode
    (cellBlockCodes requests) emptyBlockCode_isPlanar
    (cellBlockCodes_all_isPlanar requests)

/-- The Potts forest input of the cell blocks of the requests. -/
def literalCellForestInput
    (requests : List ((ℕ × ℕ) × Bool)) :
    FixedPlanarPottsForestInput (literalCellForestCode requests).dartCount :=
  ⟨(literalCellForestCode requests).rotation,
    (literalCellForestCode requests).pairing,
      literalCellForestCode_isPlanar requests⟩

/-- The literal cell forest input decodes to the literal cell forest code. -/
@[simp] theorem literalCellForestInput_toCode
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestInput requests).toCode =
      literalCellForestCode requests := rfl

/-- Strip coordinates but retain complete rotation and pairing rows
in the same block order as cellBlockCodes. -/
def packetBlockRows (packet : PhysicalCellTablePacket) :
    List (List ℕ × List ℕ) :=
  packet.1.map Prod.snd ++ packet.2.map Prod.snd

noncomputable def packetCrossingRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet_numberedThreeColouringPhysicalDisjointTablesProgram RowsList :=
  (mapFramedList (projectSecond Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram)).comp
    (projectFirst CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram)

noncomputable def packetPrismRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet_numberedThreeColouringPhysicalDisjointTablesProgram RowsList :=
  (mapFramedList (projectSecond Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram)).comp
    (projectSecond CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram)

/-- The polynomial-time program sending `packet` to `packetBlockRows packet`. -/
noncomputable def packetBlockRowsProgram :
    Program PhysicalCellTablePacket
      (List (List ℕ × List ℕ)) Packet_numberedThreeColouringPhysicalDisjointTablesProgram RowsList :=
  (appendFramedList Rows_numberedThreeColouringPhysicalDisjointTablesProgram).comp
    (packetCrossingRowsProgram.fanout packetPrismRowsProgram)

/-- Running `packetBlockRowsProgram` on `packet` returns `packetBlockRows packet`. -/
@[simp] theorem packetBlockRowsProgram_run
    (packet : PhysicalCellTablePacket) :
    packetBlockRowsProgram.run packet = packetBlockRows packet := by
  have hrow : (projectSecond Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram).run =
      (Prod.snd : (ℕ × ℕ) × (List ℕ × List ℕ) →
        List ℕ × List ℕ) := rfl
  simp [packetBlockRowsProgram, packetBlockRows,
    packetCrossingRowsProgram, packetPrismRowsProgram,
    hrow]

/-- The source-paid capped fold shifts every successor by
the preceding block's dart count and concatenates the two rows. -/
noncomputable def packetDisjointTablesProgram :
    Program PhysicalCellTablePacket
      (List ℕ × List ℕ) Packet_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram := by
  let initial : Program PhysicalCellTablePacket
      (List ℕ × List ℕ) Packet_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram :=
    constant Packet_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram ([], [])
  exact disjointSumListCappedTablesProgram.comp
    (initial.fanout packetBlockRowsProgram)

/-- The start position of every physical block in the literal
disjoint sum. Crossing offsets use 740 darts per preceding crossing;
marked prisms start after every crossing and use 330 darts each. -/
abbrev BlockOffsets :=
  List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)

/-- The block offsets of a table packet. -/
def packetBlockOffsets (packet : PhysicalCellTablePacket) :
    BlockOffsets :=
  (packet.1.mapIdx fun index entry =>
      (entry.1, 740 * index),
    packet.2.mapIdx fun index entry =>
      (entry.1, 740 * packet.1.length + 330 * index))

noncomputable def crossingOffsetEntryProgram :
    Program (ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ)))
      ((ℕ × ℕ) × ℕ) IndexedCellRows OffsetRow := by
  let indexed := projectSecond N_numberedThreeColouringPhysicalDisjointTablesProgram CellRows_numberedThreeColouringPhysicalDisjointTablesProgram
  let cell := (projectFirst Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram).comp indexed
  let index := projectFirst N_numberedThreeColouringPhysicalDisjointTablesProgram CellRows_numberedThreeColouringPhysicalDisjointTablesProgram
  let offset := multiplication.comp
    ((constant IndexedCellRows N_numberedThreeColouringPhysicalDisjointTablesProgram 740).fanout index)
  exact cell.fanout offset

private theorem crossingOffsetEntryProgram_run
    (index : ℕ)
    (entry : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    crossingOffsetEntryProgram.run (index, entry) =
      (entry.1, 740 * index) := by
  simp [crossingOffsetEntryProgram]

noncomputable def crossingOffsetsProgram :
    Program (List ((ℕ × ℕ) × (List ℕ × List ℕ)))
      (List ((ℕ × ℕ) × ℕ)) CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram OffsetRows :=
  (mapFramedList crossingOffsetEntryProgram).comp
    (enumerateFramedList CellRows_numberedThreeColouringPhysicalDisjointTablesProgram)

private theorem crossingOffsetsProgram_run
    (entries : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    crossingOffsetsProgram.run entries =
      entries.mapIdx fun index entry =>
        (entry.1, 740 * index) := by
  have hentry : crossingOffsetEntryProgram.run =
      (fun indexed => (indexed.2.1, 740 * indexed.1)) := by
    funext ⟨index, entry⟩
    exact crossingOffsetEntryProgram_run index entry
  simp [crossingOffsetsProgram, hentry]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

noncomputable def prismOffsetEntryProgram :
    Program (ℕ × (ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ))))
      ((ℕ × ℕ) × ℕ)
      (prodBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram IndexedCellRows) OffsetRow := by
  let indexed := projectSecond N_numberedThreeColouringPhysicalDisjointTablesProgram IndexedCellRows
  let cell := (projectFirst Cell_numberedThreeColouringPhysicalDisjointTablesProgram Rows_numberedThreeColouringPhysicalDisjointTablesProgram).comp
    ((projectSecond N_numberedThreeColouringPhysicalDisjointTablesProgram CellRows_numberedThreeColouringPhysicalDisjointTablesProgram).comp indexed)
  let index := (projectFirst N_numberedThreeColouringPhysicalDisjointTablesProgram CellRows_numberedThreeColouringPhysicalDisjointTablesProgram).comp indexed
  let base := projectFirst N_numberedThreeColouringPhysicalDisjointTablesProgram IndexedCellRows
  let extra := multiplication.comp
    ((constant (prodBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram IndexedCellRows) N_numberedThreeColouringPhysicalDisjointTablesProgram 330).fanout
      index)
  let offset := add.comp (base.fanout extra)
  exact cell.fanout offset

private theorem prismOffsetEntryProgram_run
    (base index : ℕ)
    (entry : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    prismOffsetEntryProgram.run (base, (index, entry)) =
      (entry.1, base + 330 * index) := by
  simp [prismOffsetEntryProgram]

noncomputable def prismOffsetsProgram :
    Program (ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ)))
      (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding N_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram) OffsetRows := by
  let base := projectFirst N_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram
  let entries := projectSecond N_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram
  let indexed := (enumerateFramedList CellRows_numberedThreeColouringPhysicalDisjointTablesProgram).comp entries
  exact (retainedWordRow prismOffsetEntryProgram).comp
    (base.fanout indexed)

private theorem prismOffsetsProgram_run
    (base : ℕ)
    (entries : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    prismOffsetsProgram.run (base, entries) =
      entries.mapIdx fun index entry =>
        (entry.1, base + 330 * index) := by
  have hentry : prismOffsetEntryProgram.run =
      (fun input => (input.2.2.1,
        input.1 + 330 * input.2.1)) := by
    funext ⟨base, index, entry⟩
    exact prismOffsetEntryProgram_run base index entry
  simp [prismOffsetsProgram, hentry]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

noncomputable def packetCrossingOffsetProgram :
    Program PhysicalCellTablePacket
      (List ((ℕ × ℕ) × ℕ)) Packet_numberedThreeColouringPhysicalDisjointTablesProgram OffsetRows :=
  crossingOffsetsProgram.comp
    (projectFirst CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram)

noncomputable def packetPrismOffsetProgram :
    Program PhysicalCellTablePacket
      (List ((ℕ × ℕ) × ℕ)) Packet_numberedThreeColouringPhysicalDisjointTablesProgram OffsetRows := by
  let crossings := projectFirst CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram
  let prisms := projectSecond CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram CellRowsList_numberedThreeColouringPhysicalDisjointTablesProgram
  let crossingCount := (lengthFramedList CellRows_numberedThreeColouringPhysicalDisjointTablesProgram).comp crossings
  let base := multiplication.comp
    ((constant Packet_numberedThreeColouringPhysicalDisjointTablesProgram N_numberedThreeColouringPhysicalDisjointTablesProgram 740).fanout crossingCount)
  exact prismOffsetsProgram.comp (base.fanout prisms)

/-- Source-paid printer for every numbered block's offset. -/
noncomputable def packetBlockOffsetsProgram :
    Program PhysicalCellTablePacket BlockOffsets
      Packet_numberedThreeColouringPhysicalDisjointTablesProgram OffsetPacket :=
  packetCrossingOffsetProgram.fanout packetPrismOffsetProgram

/-- Running `packetBlockOffsetsProgram` on `packet` returns `packetBlockOffsets packet`. -/
@[simp] theorem packetBlockOffsetsProgram_run
    (packet : PhysicalCellTablePacket) :
    packetBlockOffsetsProgram.run packet =
      packetBlockOffsets packet := by
  simp [packetBlockOffsetsProgram, packetBlockOffsets,
    packetCrossingOffsetProgram, packetPrismOffsetProgram,
    crossingOffsetsProgram_run, prismOffsetsProgram_run]

/-- The official graph source word pays for the complete disjoint
table, the exact offsets, and the original seven-family request
packet. No table is joined at this stage. -/
noncomputable def graphDisjointTablesProgram :=
  packetDisjointTablesProgram.comp graphCellTablesProgram

/-- The program printing the block offsets of a graph. -/
noncomputable def graphBlockOffsetsProgram :=
  packetBlockOffsetsProgram.comp graphCellTablesProgram

/-- The program printing the preparation data and block offsets of a graph. -/
noncomputable def graphDisjointPreparationProgram :=
  graphPhysicalPreparationProgram.fanout
    (graphBlockOffsetsProgram.fanout graphDisjointTablesProgram)

/-- Running `graphDisjointTablesProgram` on `graph` returns `packetDisjointTablesProgram.run
    (graphCellTables graph)`. -/
@[simp] theorem graphDisjointTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphDisjointTablesProgram.run graph =
      packetDisjointTablesProgram.run (graphCellTables graph) := by
  simp [graphDisjointTablesProgram]

/-- The block offsets program computes the block offsets. -/
@[simp] theorem graphBlockOffsetsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphBlockOffsetsProgram.run graph =
      packetBlockOffsets (graphCellTables graph) := by
  simp [graphBlockOffsetsProgram]

/-- The disjoint preparation program returns the grid resources, the cell tables, their block
    offsets and the disjoint forest tables. -/
@[simp] theorem graphDisjointPreparationProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphDisjointPreparationProgram.run graph =
      ((fullGridResources graph, graphCellTables graph),
        (packetBlockOffsets (graphCellTables graph),
          packetDisjointTablesProgram.run (graphCellTables graph))) := by
  simp [graphDisjointPreparationProgram]

/-- The zero-dart seed contributes no physical darts. -/
theorem literalCellForestCode_dartCount
    (requests : List ((ℕ × ℕ) × Bool)) :
    (literalCellForestCode requests).dartCount =
      printedDartBudget (cellTables requests) := by
  rw [literalCellForestCode, disjointSumList_dartCount]
  simp [cellBlockCodes, emptyBlockCode, printedDartBudget,
    cellTables, List.map_append,
    booleanCrossGuardedCode_dartCount,
    prismPhysicalFullCode_dartCount]
  omega

end SymPlGH.Problem.NumberedThreeColouringPhysicalDisjointTablesProgram
