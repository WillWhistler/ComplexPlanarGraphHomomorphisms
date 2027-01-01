module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlockCell
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySignedSparseData
public import SymPlGH.Algorithm.Pfaffian.GaussianSparseMatrix
/-!
# Entrywise support of globally placed ordinary blocks

The ordinary compiler prints one list of sparse records per vertex.
Every record of a vertex has both endpoints in that vertex's placed
mode list. Consequently a global cell receives contributions only
from blocks containing both endpoints. These lemmas retain the
individual record lists, including repeated and zero-coefficient
records, so later matrix comparison needs no informal block-diagonal
argument.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity.Structured

/-- A local sparse record block together with its global mode order. -/
structure NumericPlacedBlock (K : Type) where
  indices : List ℕ
  records : List (NumericWeightedEdge K)

namespace NumericPlacedBlock

/-- Every local sparse endpoint indexes the supplied mode word. -/
def Valid {K : Type} (block : NumericPlacedBlock K) : Prop :=
  ∀ record ∈ block.records,
    record.1.1 < block.indices.length ∧
      record.1.2 < block.indices.length

/-- The actual global sparse records after placement. -/
def placedRecords {K : Type} (block : NumericPlacedBlock K) :
    List (NumericWeightedEdge K) :=
  block.records.map fun record =>
    ((block.indices[record.1.1]?.getD 0,
      block.indices[record.1.2]?.getD 0), record.2)

/-- A cell between two modes of one placed block is its exact local
cell, even when local records repeat. -/
theorem cell_eq_local
    {K : Type} [AddCommGroup K]
    (block : NumericPlacedBlock K)
    (hvalid : block.Valid)
    (hnodup : block.indices.Nodup)
    (i j : Fin block.indices.length) :
    numericSkewCell
      (block.indices[i.val], block.indices[j.val])
      block.placedRecords =
        numericSkewCell (i.val, j.val) block.records :=
  numericSkewCell_placed_of_nodup
    block.indices block.records hnodup hvalid i j

/-- A placed block contributes nothing to a cell whose first mode
does not belong to the block. -/
theorem cell_zero_of_row_not_mem
    {K : Type} [AddCommGroup K]
    (block : NumericPlacedBlock K)
    (hvalid : block.Valid)
    (row column : ℕ)
    (hrow : row ∉ block.indices) :
    numericSkewCell (row, column) block.placedRecords = 0 :=
  numericSkewCell_placed_zero_of_not_mem
    block.indices block.records hvalid row column hrow

/-- A placed block contributes nothing when the second cell mode
does not belong to the block. No off-diagonal assumption is needed. -/
theorem cell_zero_of_column_not_mem
    {K : Type} [AddCommGroup K]
    (block : NumericPlacedBlock K)
    (hvalid : block.Valid)
    (row column : ℕ)
    (hcolumn : column ∉ block.indices) :
    numericSkewCell (row, column) block.placedRecords = 0 := by
  apply numericSkewCell_eq_zero_of_not_support
  rintro ⟨edge, hedge, hfits⟩
  obtain ⟨record, hrecord, rfl⟩ :=
    List.mem_map.mp hedge
  obtain ⟨hfirst, hsecond⟩ :=
    hvalid record hrecord
  rcases hfits with hforward | hreverse
  · apply hcolumn
    have hmode : column =
        block.indices[record.1.2]?.getD 0 := by
      simpa only [Prod.fst, Prod.snd] using hforward.2
    rw [hmode,
      List.getElem?_eq_getElem hsecond,
      Option.getD_some]
    exact List.getElem_mem hsecond
  · apply hcolumn
    have hmode : column =
        block.indices[record.1.1]?.getD 0 := by
      simpa only [Prod.fst, Prod.snd] using hreverse.2
    rw [hmode,
      List.getElem?_eq_getElem hfirst,
      Option.getD_some]
    exact List.getElem_mem hfirst

end NumericPlacedBlock

/-- The global sparse local packet retains the order of its
individual placed vertex blocks. -/
def numericPlacedBlocksRecords {K : Type}
    (blocks : List (NumericPlacedBlock K)) :
    List (NumericWeightedEdge K) :=
  (blocks.map NumericPlacedBlock.placedRecords).flatten

/-- Sparse skew cells add over concatenated record lists. -/
theorem numericSkewCell_append
    {K : Type} [AddCommGroup K]
    (cell : ℕ × ℕ)
    (first second : List (NumericWeightedEdge K)) :
    numericSkewCell cell (first ++ second) =
      numericSkewCell cell first +
        numericSkewCell cell second := by
  simp [numericSkewCell, List.map_append, List.sum_append]

/-- A family of placed blocks contributes zero if each block misses
at least one endpoint of the queried cell. -/
theorem numericPlacedBlocksCell_zero_of_avoids
    {K : Type} [AddCommGroup K]
    (blocks : List (NumericPlacedBlock K))
    (hvalid : ∀ block ∈ blocks, block.Valid)
    (row column : ℕ)
    (havoids : ∀ block ∈ blocks,
      row ∉ block.indices ∨ column ∉ block.indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords blocks) = 0 := by
  induction blocks with
  | nil => simp [numericPlacedBlocksRecords, numericSkewCell]
  | cons block rest ih =>
      have hblock : block.Valid := hvalid block (by simp)
      have hrest : ∀ b ∈ rest, b.Valid := by
        intro b hb
        exact hvalid b (by simp [hb])
      have hrestAvoids : ∀ b ∈ rest,
          row ∉ b.indices ∨ column ∉ b.indices := by
        intro b hb
        exact havoids b (by simp [hb])
      have hhead :
          numericSkewCell (row, column)
            block.placedRecords = 0 := by
        rcases havoids block (by simp) with hrow | hcolumn
        · exact block.cell_zero_of_row_not_mem
            hblock row column hrow
        · exact block.cell_zero_of_column_not_mem
            hblock row column hcolumn
      change numericSkewCell (row, column)
        (block.placedRecords ++ numericPlacedBlocksRecords rest) = 0
      rw [numericSkewCell_append, hhead,
        ih hrest hrestAvoids]
      simp

/-- If the queried first mode is absent from every other vertex,
the global cell equals the selected placed vertex cell. -/
theorem numericPlacedBlocksCell_eq_middle
    {K : Type} [AddCommGroup K]
    (before after : List (NumericPlacedBlock K))
    (selected : NumericPlacedBlock K)
    (hbefore : ∀ block ∈ before, block.Valid)
    (hafter : ∀ block ∈ after, block.Valid)
    (row column : ℕ)
    (hrowBefore : ∀ block ∈ before, row ∉ block.indices)
    (hrowAfter : ∀ block ∈ after, row ∉ block.indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords
        (before ++ selected :: after)) =
      numericSkewCell (row, column) selected.placedRecords := by
  have hbeforeAvoid : ∀ block ∈ before,
      row ∉ block.indices ∨ column ∉ block.indices := by
    intro block hblock
    exact Or.inl (hrowBefore block hblock)
  have hafterAvoid : ∀ block ∈ after,
      row ∉ block.indices ∨ column ∉ block.indices := by
    intro block hblock
    exact Or.inl (hrowAfter block hblock)
  have hzeroBefore :=
    numericPlacedBlocksCell_zero_of_avoids
      before hbefore row column hbeforeAvoid
  have hzeroAfter :=
    numericPlacedBlocksCell_zero_of_avoids
      after hafter row column hafterAvoid
  simp only [numericPlacedBlocksRecords,
    List.map_append, List.map_cons,
    List.flatten_append, List.flatten_cons]
  rw [numericSkewCell_append,
    numericSkewCell_append]
  simp only [numericPlacedBlocksRecords] at hzeroBefore hzeroAfter
  rw [hzeroBefore, hzeroAfter]
  simp

/-- In a globally duplicate-free placed word, a numeric row in one
selected vertex occurs in no other vertex. The whole packet's cell
therefore equals that vertex's placed-record cell for any column. -/
theorem numericPlacedBlocksCell_eq_selected_of_nodup
    {K : Type} [AddCommGroup K]
    (before after : List (NumericPlacedBlock K))
    (selected : NumericPlacedBlock K)
    (hvalid : ∀ block ∈ before ++ selected :: after,
      block.Valid)
    (hnodup :
      ((before ++ selected :: after).map
        NumericPlacedBlock.indices).flatten.Nodup)
    (row column : ℕ)
    (hrow : row ∈ selected.indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords
        (before ++ selected :: after)) =
      numericSkewCell (row, column) selected.placedRecords := by
  have hword :
      (((before.map NumericPlacedBlock.indices).flatten) ++
        (selected.indices ++
          (after.map NumericPlacedBlock.indices).flatten)).Nodup := by
    simpa only [List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons,
      List.append_assoc] using hnodup
  obtain ⟨_, htail, hbeforeTail⟩ :=
    List.nodup_append.mp hword
  obtain ⟨_, _, hselectedAfter⟩ :=
    List.nodup_append.mp htail
  have hbefore : ∀ block ∈ before, block.Valid := by
    intro block hblock
    exact hvalid block (List.mem_append.mpr (.inl hblock))
  have hafter : ∀ block ∈ after, block.Valid := by
    intro block hblock
    exact hvalid block
      (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hblock)))
  have hbeforeRow : ∀ block ∈ before,
      row ∉ block.indices := by
    intro block hblock hmem
    exact hbeforeTail _
      (List.mem_flatten.mpr ⟨block.indices,
        List.mem_map.mpr ⟨block, hblock, rfl⟩, hmem⟩)
      _ (List.mem_append.mpr (.inl hrow)) rfl
  have hafterRow : ∀ block ∈ after,
      row ∉ block.indices := by
    intro block hblock hmem
    exact hselectedAfter _ hrow
      _ (List.mem_flatten.mpr ⟨block.indices,
        List.mem_map.mpr ⟨block, hblock, rfl⟩, hmem⟩) rfl
  exact numericPlacedBlocksCell_eq_middle
    before after selected hbefore hafter
      row column hbeforeRow hafterRow

/-- A single no-duplication certificate for the flattened global mode
word supplies both within-block injectivity and uniqueness of the
vertex owning the queried row. -/
theorem numericPlacedBlocksCell_eq_local_of_nodup
    {K : Type} [AddCommGroup K]
    (before after : List (NumericPlacedBlock K))
    (selected : NumericPlacedBlock K)
    (hvalid : ∀ block ∈ before ++ selected :: after,
      block.Valid)
    (hnodup :
      ((before ++ selected :: after).map
        NumericPlacedBlock.indices).flatten.Nodup)
    (i j : Fin selected.indices.length) :
    numericSkewCell
      (selected.indices[i.val], selected.indices[j.val])
      (numericPlacedBlocksRecords
        (before ++ selected :: after)) =
      numericSkewCell (i.val, j.val) selected.records := by
  have hselectedValid : selected.Valid :=
    hvalid selected
      (List.mem_append.mpr (.inr (List.mem_cons_self)))
  have hselectedNodup : selected.indices.Nodup :=
    (List.nodup_flatten.mp hnodup).1 selected.indices
      (List.mem_map.mpr ⟨selected,
        List.mem_append.mpr (.inr List.mem_cons_self), rfl⟩)
  exact (numericPlacedBlocksCell_eq_selected_of_nodup
    before after selected hvalid hnodup _ _
      (List.getElem_mem i.isLt)).trans
    (selected.cell_eq_local
      hselectedValid hselectedNodup i j)

/-- The cross-block zero law indexed by the two actual list positions.
This form avoids constructing an append decomposition when the
positions originate in a filtered vertex-word family. -/
theorem numericPlacedBlocksCell_zero_of_distinct_positions
    {K : Type} [AddCommGroup K]
    (blocks : List (NumericPlacedBlock K))
    (hvalid : ∀ block ∈ blocks, block.Valid)
    (hnodup :
      ((blocks.map NumericPlacedBlock.indices).flatten).Nodup)
    (first second : Fin blocks.length)
    (hne : first ≠ second)
    (row column : ℕ)
    (hrow : row ∈ (blocks.get first).indices)
    (hcolumn : column ∈ (blocks.get second).indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords blocks) = 0 := by
  have hpair : List.Pairwise
      (fun a b : NumericPlacedBlock K =>
        List.Disjoint a.indices b.indices) blocks := by
    simpa only [List.pairwise_map] using
      (List.nodup_flatten.mp hnodup).2
  have hseparate (a b : Fin blocks.length)
      (hab : a ≠ b) (mode : ℕ)
      (hmode : mode ∈ (blocks.get a).indices) :
      mode ∉ (blocks.get b).indices := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hpair.rel_get_of_lt hlt) hmode
    · exact (hpair.rel_get_of_lt hgt).symm hmode
  apply numericPlacedBlocksCell_zero_of_avoids blocks hvalid
    row column
  intro block hblock
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hblock
  by_cases hfirst : index = first
  · subst index
    exact Or.inr (hseparate second first hne.symm column hcolumn)
  · exact Or.inl (hseparate first index (Ne.symm hfirst)
      row hrow)

/-- A mode in one placed block has no local coupling to a numeric
mode outside that block. The latter need not belong to any other
block, so this also covers a padded dummy mode. -/
theorem numericPlacedBlocksCell_zero_outside_block
    {K : Type} [AddCommGroup K]
    (blocks : List (NumericPlacedBlock K))
    (hvalid : ∀ block ∈ blocks, block.Valid)
    (hnodup :
      ((blocks.map NumericPlacedBlock.indices).flatten).Nodup)
    (selected : Fin blocks.length)
    (row column : ℕ)
    (hrow : row ∈ (blocks.get selected).indices)
    (hcolumn : column ∉ (blocks.get selected).indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords blocks) = 0 := by
  have hpair : List.Pairwise
      (fun a b : NumericPlacedBlock K =>
        List.Disjoint a.indices b.indices) blocks := by
    simpa only [List.pairwise_map] using
      (List.nodup_flatten.mp hnodup).2
  apply numericPlacedBlocksCell_zero_of_avoids blocks hvalid
    row column
  intro block hblock
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hblock
  by_cases heq : index = selected
  · subst index
    exact Or.inr hcolumn
  · left
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · exact (hpair.rel_get_of_lt hlt).symm hrow
    · exact (hpair.rel_get_of_lt hgt) hrow

/-- The transposed outside-block zero law needs no skewness or
off-diagonal assumption on the record list. -/
theorem numericPlacedBlocksCell_zero_into_block
    {K : Type} [AddCommGroup K]
    (blocks : List (NumericPlacedBlock K))
    (hvalid : ∀ block ∈ blocks, block.Valid)
    (hnodup :
      ((blocks.map NumericPlacedBlock.indices).flatten).Nodup)
    (selected : Fin blocks.length)
    (row column : ℕ)
    (hrow : row ∉ (blocks.get selected).indices)
    (hcolumn : column ∈ (blocks.get selected).indices) :
    numericSkewCell (row, column)
      (numericPlacedBlocksRecords blocks) = 0 := by
  have hpair : List.Pairwise
      (fun a b : NumericPlacedBlock K =>
        List.Disjoint a.indices b.indices) blocks := by
    simpa only [List.pairwise_map] using
      (List.nodup_flatten.mp hnodup).2
  apply numericPlacedBlocksCell_zero_of_avoids blocks hvalid
    row column
  intro block hblock
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hblock
  by_cases heq : index = selected
  · subst index
    exact Or.inl hrow
  · right
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · exact (hpair.rel_get_of_lt hlt).symm hcolumn
    · exact (hpair.rel_get_of_lt hgt) hcolumn

/-- One actual compiler row, retaining both the exact local packet
and the numeric mode list used to place its records. -/
noncomputable def ordinaryFlatRowNumericBlock
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    (physical : List Unit)
    (row : FlatRow)
    (earlier : ℕ) :
    NumericPlacedBlock P.K where
  indices :=
    (flatRowOrdinaryGlobalIndicesProgram tables right).run
      ((physical, row), earlier)
  records :=
    ((flatRowOrdinaryLocalPacketProgram tables right).run
      row).2.2

/-- The chart's endpoint certificate makes the actual placed compiler
row valid when its public ports have the chart arity. This proof does
not require injectivity of the global placement; that is a separate
incidence obligation used when comparing matrix cells. -/
theorem ordinaryFlatRowNumericBlock_valid_of_chart
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    {e : ℕ} (row : Row e)
    (physical : List Unit) (earlier : ℕ)
    (harity : row.ports.length = s.arity)
    (hpacket :
      (flatRowOrdinaryLocalPacketProgram tables right).run
        (flattenRow row) =
          ordinaryLocalBorderedPacket chart)
    (htokens :
      ((flatRowOrdinaryAuxiliaryTokensProgram tables right).run
        (flattenRow row)).length = chart.auxiliaryCount) :
    (ordinaryFlatRowNumericBlock tables right physical
      (flattenRow row) earlier).Valid := by
  have hsize :
      ((flatRowOrdinaryGlobalIndicesProgram tables right).run
        ((physical, flattenRow row), earlier)).length =
        s.arity + chart.auxiliaryCount := by
    rw [flatRowOrdinaryGlobalIndicesProgram_run,
      List.length_append, List.length_map,
      List.length_map, List.length_range, htokens]
    simpa only [flattenRow, List.length_map] using
      congrArg (fun n : ℕ => n + chart.auxiliaryCount) harity
  intro record hrecord
  change record ∈
      ((flatRowOrdinaryLocalPacketProgram tables right).run
        (flattenRow row)).2.2 at hrecord
  rw [hpacket] at hrecord
  obtain ⟨hfirst, hsecond⟩ :=
    ordinaryLocalBorderedBlock_endpoints_lt chart record hrecord
  change record.1.1 <
      ((flatRowOrdinaryGlobalIndicesProgram tables right).run
        ((physical, flattenRow row), earlier)).length ∧
    record.1.2 <
      ((flatRowOrdinaryGlobalIndicesProgram tables right).run
        ((physical, flattenRow row), earlier)).length
  rw [hsize]
  exact ⟨hfirst, hsecond⟩

/-- A well-formed left row makes every local record endpoint valid in
the compiler's actual globally placed mode list. -/
theorem ordinaryFlatRowNumericBlock_left_valid
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (row : Row code.edgeCount) (hrow : row ∈ code.left)
    (physical : List Unit) (earlier : ℕ) :
    (ordinaryFlatRowNumericBlock tables false physical
      (flattenRow row) earlier).Valid := by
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
  exact ordinaryFlatRowNumericBlock_valid_of_chart
    tables false chart row physical earlier harity
      hpacket htokens

/-- The same endpoint bound for a well-formed right row. -/
theorem ordinaryFlatRowNumericBlock_right_valid
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (row : Row code.edgeCount) (hrow : row ∈ code.right)
    (physical : List Unit) (earlier : ℕ) :
    (ordinaryFlatRowNumericBlock tables true physical
      (flattenRow row) earlier).Valid := by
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
  exact ordinaryFlatRowNumericBlock_valid_of_chart
    tables true chart row physical earlier harity
      hpacket htokens

/-- Preserve each side's printed row order and its source-paid
auxiliary prefix. -/
noncomputable def ordinarySideNumericBlocks
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    (physical : List Unit)
    (rows : List FlatRow)
    (prefixes : List ℕ) :
    List (NumericPlacedBlock P.K) :=
  rows.mapIdx fun index row =>
    ordinaryFlatRowNumericBlock tables right physical row
      (prefixes[index]?.getD 0)

/-- The placed records of the numeric side blocks are the output of the flat side placed blocks
    program. -/
theorem ordinarySideNumericBlocks_placedRecords
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    (physical : List Unit)
    (rows : List FlatRow)
    (prefixes : List ℕ) :
    (ordinarySideNumericBlocks tables right physical rows
      prefixes).map NumericPlacedBlock.placedRecords =
      (flatSideOrdinaryPlacedBlocksProgram tables right).run
        (physical, (rows, prefixes)) := by
  rw [flatSideOrdinaryPlacedBlocksProgram_run]
  simp only [ordinarySideNumericBlocks,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext index
  rfl

/-- The actual left-then-right compiler packet, retaining the
per-vertex mode lists that the flat sparse packet erases. -/
noncomputable def rawCodeOrdinaryNumericPlacedBlocks
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    List (NumericPlacedBlock P.K) :=
  let physical := rawCodeOrdinaryEdgeTokensProgram.run code
  let prefixes :=
    (rawCodeOrdinaryAuxiliaryPrefixProgram tables).run code
  ordinarySideNumericBlocks tables false physical
      (code.left.map flattenRow)
      (prefixes.take code.left.length) ++
    ordinarySideNumericBlocks tables true physical
      (code.right.map flattenRow)
      (prefixes.drop code.left.length)

/-- Erasing the exact per-vertex annotations recovers the original
costed compiler's sparse local records verbatim. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_records
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    numericPlacedBlocksRecords
      (rawCodeOrdinaryNumericPlacedBlocks tables code) =
      ((rawCodeOrdinaryPlacedBlocksProgram tables).run
        code).flatten := by
  rw [rawCodeOrdinaryPlacedBlocksProgram_run]
  simp only [numericPlacedBlocksRecords,
    rawCodeOrdinaryNumericPlacedBlocks,
    List.map_append, List.flatten_append]
  rw [ordinarySideNumericBlocks_placedRecords,
    ordinarySideNumericBlocks_placedRecords]

/-- Every block of the actual source-paid compiler has valid local
endpoints on an official well-formed input. This is the exact
hypothesis needed by the global zero-cell lemma above. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_valid
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    ∀ block ∈ rawCodeOrdinaryNumericPlacedBlocks tables code,
      block.Valid := by
  intro block hblock
  unfold rawCodeOrdinaryNumericPlacedBlocks at hblock
  rcases List.mem_append.mp hblock with hleft | hright
  · unfold ordinarySideNumericBlocks at hleft
    obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp hleft
    have hi' : i < code.left.length := by simpa using hi
    let row := code.left[i]
    have hrow : row ∈ code.left := List.getElem_mem hi'
    have hflat : (code.left.map flattenRow)[i] =
        flattenRow row := by simp [row]
    rw [hflat] at heq
    rw [← heq]
    exact ordinaryFlatRowNumericBlock_left_valid
      tables code hwell row hrow _ _
  · unfold ordinarySideNumericBlocks at hright
    obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp hright
    have hi' : i < code.right.length := by simpa using hi
    let row := code.right[i]
    have hrow : row ∈ code.right := List.getElem_mem hi'
    have hflat : (code.right.map flattenRow)[i] =
        flattenRow row := by simp [row]
    rw [hflat] at heq
    rw [← heq]
    exact ordinaryFlatRowNumericBlock_right_valid
      tables code hwell row hrow _ _

/-- The signed official compiler changes only the physical wire
records. Its local matrix input is precisely the globally placed
vertex block list, including every zero and repeated record. -/
theorem planeInputOrdinarySignedSparseData_localRecords
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    ((planeInputOrdinarySignedSparseDataProgram
      tables signing).run input).2.1 =
      numericPlacedBlocksRecords
        (rawCodeOrdinaryNumericPlacedBlocks tables input.val) := by
  rw [planeInputOrdinarySignedSparseDataProgram_run,
    planeInputOrdinarySparseDataProgram_run,
    rawCodeOrdinarySparseDataProgram_run]
  exact (rawCodeOrdinaryNumericPlacedBlocks_records
    tables input.val).symm

/-- Under the global no-duplication certificate, the actual signed
compiler's local matrix cell at a chosen vertex is its exact local
chart cell. The wire records live in the separate sparse-data slot. -/
theorem planeInputOrdinarySignedSparseData_localCell_of_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (before after : List (NumericPlacedBlock P.K))
    (selected : NumericPlacedBlock P.K)
    (hsplit : rawCodeOrdinaryNumericPlacedBlocks
      tables input.val = before ++ selected :: after)
    (hnodup :
      ((rawCodeOrdinaryNumericPlacedBlocks
        tables input.val).map
          NumericPlacedBlock.indices).flatten.Nodup)
    (i j : Fin selected.indices.length) :
    numericSkewCell
      (selected.indices[i.val], selected.indices[j.val])
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 =
      numericSkewCell (i.val, j.val) selected.records := by
  rw [planeInputOrdinarySignedSparseData_localRecords,
    hsplit]
  apply numericPlacedBlocksCell_eq_local_of_nodup
    before after selected
  · simpa only [hsplit] using
      rawCodeOrdinaryNumericPlacedBlocks_valid
        tables input.val input.property.1
  · simpa only [hsplit] using hnodup

end SymPlGH.Bridge.Gaussian
