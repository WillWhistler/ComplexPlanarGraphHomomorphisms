module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlockGlobalCell
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledNumericModes
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompilerAuxiliarySizes

/-!
# The numeric mode word of ordinary placed blocks

The sparse compiler places each row's physical modes before a local
auxiliary interval. This file relates its source-paid prefix sums to
the semantic auxiliary-row decomposition. The final aim is a global
no-duplication certificate for the exact printed block list.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

/-- Occupying every Boolean wire leaves exactly one physical mode on
each shore of each public edge. -/
theorem ordinaryAllOne_wireModeBlock
    {e : ℕ} (edge : Fin e) (right : Bool) :
    wireModeBlock (ordinaryOccupiedWidth
      (fun _ : Fin e => (1 : Fin 2))) edge right =
        [(edge, 0, right)] := by
  simp [wireModeBlock, ordinaryOccupiedWidth]

/-- The semantic all-occupied physical rows use exactly the numeric
`2e` and `2e+1` positions printed by the sparse compiler. -/
theorem ordinaryAllOne_physicalNumericRows
    (code : RawCode) :
    (ordinaryCodePhysicalBlocks code
      (fun _ : Fin code.edgeCount => (1 : Fin 2))).map
        (fun row => row.map ordinaryCompilerModeNumber) =
      (code.left.map fun row =>
        row.ports.map fun edge => 2 * edge.val) ++
      (code.right.map fun row =>
        row.ports.map fun edge => 2 * edge.val + 1) := by
  unfold ordinaryCodePhysicalBlocks
  simp only [List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro row _
  · simp [leftWireModeBlock, ordinaryAllOne_wireModeBlock,
      List.map_flatMap, ordinaryCompilerModeNumber]
    induction row.ports with
    | nil => rfl
    | cons edge rest ih => simpa using ih
  · simp [rightWireModeBlock, ordinaryAllOne_wireModeBlock,
      List.map_flatMap, ordinaryCompilerModeNumber]
    induction row.ports with
    | nil => rfl
    | cons edge rest ih => simpa using ih

/-- The source-paid prefix printer agrees at every vertex with the
sum of all preceding fixed chart ranks. -/
theorem rawCodeOrdinaryAuxiliaryPrefix_getElem
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ)
    (hindex : index <
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).length) :
    ((rawCodeOrdinaryAuxiliaryPrefixProgram tables).run
      code)[index]?.getD 0 =
      (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).take index).sum := by
  rw [rawCodeOrdinaryAuxiliaryPrefixProgram_run]
  have hlength :=
    rawCodeOrdinaryAuxiliaryCountsProgram_length tables code
  have hi : index < code.left.length + code.right.length := by
    simpa only [hlength] using hindex
  simp [hi]

/-- The left-shore slice of the public prefix row uses global vertex
offsets without renumbering. -/
theorem rawCodeOrdinaryAuxiliaryPrefix_left_getD
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.left.length) :
    (((rawCodeOrdinaryAuxiliaryPrefixProgram tables).run
      code).take code.left.length)[index]?.getD 0 =
      (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).take index).sum := by
  rw [List.getElem?_take, ite_eq_left hindex]
  apply rawCodeOrdinaryAuxiliaryPrefix_getElem
  rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
  omega

/-- The right-shore slice continues after all left vertex ranks. -/
theorem rawCodeOrdinaryAuxiliaryPrefix_right_getD
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.right.length) :
    (((rawCodeOrdinaryAuxiliaryPrefixProgram tables).run
      code).drop code.left.length)[index]?.getD 0 =
      (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code).take (code.left.length + index)).sum := by
  rw [List.getElem?_drop]
  apply rawCodeOrdinaryAuxiliaryPrefix_getElem
  rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
  omega

/-- On a valid left row, the actual placed block has the expected
physical prefix and source-paid auxiliary interval. -/
theorem ordinaryFlatRowNumericBlock_left_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.left.length)
    (physical : List Unit) (earlier : ℕ) :
    (ordinaryFlatRowNumericBlock tables false physical
      (flattenRow row) earlier).indices =
      (row.ports.map fun edge => 2 * edge.val) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables false row)).map
          fun mode => 2 * physical.length + earlier + mode := by
  change (flatRowOrdinaryGlobalIndicesProgram tables false).run
      ((physical, flattenRow row), earlier) = _
  rw [flatRowOrdinaryGlobalIndicesProgram_run]
  rw [ordinaryAuxiliaryTokens_left_length tables row hlabel]
  simp only [flattenRow, List.map_map,
    Function.comp_def]
  simp

/-- The right shore prints `2e+1` for each physical port and keeps
the same global auxiliary offset convention. -/
theorem ordinaryFlatRowNumericBlock_right_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.right.length)
    (physical : List Unit) (earlier : ℕ) :
    (ordinaryFlatRowNumericBlock tables true physical
      (flattenRow row) earlier).indices =
      (row.ports.map fun edge => 2 * edge.val + 1) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables true row)).map
          fun mode => 2 * physical.length + earlier + mode := by
  change (flatRowOrdinaryGlobalIndicesProgram tables true).run
      ((physical, flattenRow row), earlier) = _
  rw [flatRowOrdinaryGlobalIndicesProgram_run]
  rw [ordinaryAuxiliaryTokens_right_length tables row hlabel]
  simp only [flattenRow, List.map_map,
    Function.comp_def]
  simp

/-- Each actual left compiler block uses its precise public port row
and the cumulative auxiliary rank before that source vertex. -/
theorem ordinarySideNumericBlocks_left_getElem_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (index : ℕ) (hindex : index < code.left.length) :
    let physical := rawCodeOrdinaryEdgeTokensProgram.run code
    let prefixes :=
      (rawCodeOrdinaryAuxiliaryPrefixProgram tables).run code
    let blocks := ordinarySideNumericBlocks tables false physical
      (code.left.map flattenRow)
      (prefixes.take code.left.length)
    blocks[index]'(by
      simpa [blocks, ordinarySideNumericBlocks] using hindex) |>.indices =
      (code.left[index].ports.map fun edge => 2 * edge.val) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables false
            code.left[index])).map
          fun mode =>
            2 * physical.length +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take index).sum + mode := by
  simp only [ordinarySideNumericBlocks,
    List.getElem_mapIdx, List.getElem_map]
  rw [rawCodeOrdinaryAuxiliaryPrefix_left_getD
    tables code index hindex]
  apply ordinaryFlatRowNumericBlock_left_indices
  exact (hwell.1 code.left[index]
    (List.getElem_mem hindex)).1

/-- Each right compiler block starts after the whole left auxiliary
prefix and retains its own public right-port order. -/
theorem ordinarySideNumericBlocks_right_getElem_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (index : ℕ) (hindex : index < code.right.length) :
    let physical := rawCodeOrdinaryEdgeTokensProgram.run code
    let prefixes :=
      (rawCodeOrdinaryAuxiliaryPrefixProgram tables).run code
    let blocks := ordinarySideNumericBlocks tables true physical
      (code.right.map flattenRow)
      (prefixes.drop code.left.length)
    blocks[index]'(by
      simpa [blocks, ordinarySideNumericBlocks] using hindex) |>.indices =
      (code.right[index].ports.map fun edge =>
        2 * edge.val + 1) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables true
            code.right[index])).map
          fun mode =>
            2 * physical.length +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take (code.left.length + index)).sum + mode := by
  simp only [ordinarySideNumericBlocks,
    List.getElem_mapIdx, List.getElem_map]
  rw [rawCodeOrdinaryAuxiliaryPrefix_right_getD
    tables code index hindex]
  apply ordinaryFlatRowNumericBlock_right_indices
  exact (hwell.2.1 code.right[index]
    (List.getElem_mem hindex)).1

/-- The annotated sparse packet retains exactly one block for each
public vertex, including charts with no auxiliary modes. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryNumericPlacedBlocks tables code).length =
      code.left.length + code.right.length := by
  simp [rawCodeOrdinaryNumericPlacedBlocks,
    ordinarySideNumericBlocks]

/-- At each vertex, numeric labels of the semantic all-occupied block
split into its physical row and its consecutive auxiliary interval. -/
theorem ordinaryAllOne_compiledNumericBlock_getElem
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ)
    (hindex : index < code.left.length + code.right.length) :
    let assignment : Fin code.edgeCount → Fin 2 := fun _ => 1
    let blocks := ordinaryCompiledModeBlocks tables code assignment
    let counts :=
      (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code
    (blocks.map (fun block =>
      (block.1 ++ block.2).map ordinaryCompilerModeNumber)).get
        ⟨index, by
          simpa [blocks, ordinaryCompiledModeBlocks_length]
            using hindex⟩ =
      ((ordinaryCodePhysicalBlocks code assignment)[index]'(by
        simpa [ordinaryCodePhysicalBlocks_length] using hindex)).map
          ordinaryCompilerModeNumber ++
        ((ordinaryAuxiliaryRows counts 0)[index]'(by
          rw [ordinaryAuxiliaryRows_length,
            rawCodeOrdinaryAuxiliaryCountsProgram_length]
          exact hindex)).map
            (fun mode => 2 * code.edgeCount + mode) := by
  dsimp only
  rw [List.get_eq_getElem]
  simp only [List.getElem_map, ordinaryCompiledModeBlocks,
    List.getElem_zip, List.map_append,
    List.getElem_map, List.map_map,
    Function.comp_def, ordinaryCompilerModeNumber]

/-- The left row's printed rank is exactly its entry in the combined
left-then-right count word. -/
theorem ordinaryAuxiliaryCounts_left_getElem
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.left.length) :
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code)[index]?.getD 0 =
      ordinaryRowAuxiliaryCount tables false
        code.left[index] := by
  rw [ordinaryCompiledAuxiliaryCounts_rows]
  simp [List.getElem?_append, hindex]

/-- The right row's printed rank follows the complete left prefix. -/
theorem ordinaryAuxiliaryCounts_right_getElem
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.right.length) :
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code)[code.left.length + index]?.getD 0 =
      ordinaryRowAuxiliaryCount tables true
        code.right[index] := by
  rw [ordinaryCompiledAuxiliaryCounts_rows]
  simp [hindex]

/-- The semantic all-occupied block at a left vertex is the exact
numeric row-and-prefix word found in the printed sparse block. -/
theorem ordinaryAllOne_compiledLeftNumericBlock
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.left.length) :
    let assignment : Fin code.edgeCount → Fin 2 := fun _ => 1
    let blocks := ordinaryCompiledModeBlocks tables code assignment
    (blocks.map fun block =>
      (block.1 ++ block.2).map ordinaryCompilerModeNumber).get
        ⟨index, by
          rw [List.length_map, ordinaryCompiledModeBlocks_length]
          omega⟩ =
      (code.left[index].ports.map fun edge => 2 * edge.val) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables false
            code.left[index])).map
          fun mode =>
            2 * code.edgeCount +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take index).sum + mode := by
  have hblock := ordinaryAllOne_compiledNumericBlock_getElem
    tables code index (by omega)
  dsimp only at hblock ⊢
  rw [hblock]
  have hphysical :
      ((ordinaryCodePhysicalBlocks code
        (fun _ : Fin code.edgeCount => (1 : Fin 2)))[index]'(by
          rw [ordinaryCodePhysicalBlocks_length]
          omega)).map ordinaryCompilerModeNumber =
        code.left[index].ports.map (fun edge => 2 * edge.val) := by
    have h := congrArg
      (fun rows : List (List ℕ) => rows[index]?.getD [])
      (ordinaryAllOne_physicalNumericRows code)
    have hfull : index <
        (ordinaryCodePhysicalBlocks code
          (fun _ : Fin code.edgeCount => (1 : Fin 2))).length := by
      rw [ordinaryCodePhysicalBlocks_length]
      omega
    simpa [List.getElem?_map, List.getElem?_append,
      hindex, hfull] using h
  rw [hphysical]
  let counts :=
    (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code
  have hcountAt : counts[index]'(by
        rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
        omega) =
      ordinaryRowAuxiliaryCount tables false code.left[index] := by
    have h := ordinaryAuxiliaryCounts_left_getElem
      tables code index hindex
    rw [List.getElem?_eq_getElem] at h
    simpa only [Option.getD_some] using h
  have haux := ordinaryAuxiliaryRows_getElem
    counts 0 index (by
      rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
      omega)
  rw [haux, hcountAt]
  simp [counts, List.map_map, Nat.add_assoc]

/-- The same exact numeric comparison at a right vertex retains the
left-shore auxiliary ranks in its prefix. -/
theorem ordinaryAllOne_compiledRightNumericBlock
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (index : ℕ) (hindex : index < code.right.length) :
    let assignment : Fin code.edgeCount → Fin 2 := fun _ => 1
    let blocks := ordinaryCompiledModeBlocks tables code assignment
    (blocks.map fun block =>
      (block.1 ++ block.2).map ordinaryCompilerModeNumber).get
        ⟨code.left.length + index, by
          rw [List.length_map, ordinaryCompiledModeBlocks_length]
          omega⟩ =
      (code.right[index].ports.map fun edge =>
        2 * edge.val + 1) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables true
            code.right[index])).map
          fun mode =>
            2 * code.edgeCount +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take (code.left.length + index)).sum + mode := by
  have hblock := ordinaryAllOne_compiledNumericBlock_getElem
    tables code (code.left.length + index) (by omega)
  dsimp only at hblock ⊢
  rw [hblock]
  have hphysical :
      ((ordinaryCodePhysicalBlocks code
        (fun _ : Fin code.edgeCount => (1 : Fin 2)))[code.left.length + index]'(by
          rw [ordinaryCodePhysicalBlocks_length]
          omega)).map ordinaryCompilerModeNumber =
        code.right[index].ports.map
          (fun edge => 2 * edge.val + 1) := by
    have h := congrArg
      (fun rows : List (List ℕ) =>
        rows[code.left.length + index]?.getD [])
      (ordinaryAllOne_physicalNumericRows code)
    have hfull : code.left.length + index <
        (ordinaryCodePhysicalBlocks code
          (fun _ : Fin code.edgeCount => (1 : Fin 2))).length := by
      rw [ordinaryCodePhysicalBlocks_length]
      omega
    simpa [List.getElem?_map, List.getElem?_append,
      hindex, hfull] using h
  rw [hphysical]
  let counts :=
    (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code
  have hcountAt : counts[code.left.length + index]'(by
        rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
        omega) =
      ordinaryRowAuxiliaryCount tables true code.right[index] := by
    have h := ordinaryAuxiliaryCounts_right_getElem
      tables code index hindex
    rw [List.getElem?_eq_getElem] at h
    simpa only [Option.getD_some] using h
  have haux := ordinaryAuxiliaryRows_getElem
    counts 0 (code.left.length + index) (by
      rw [rawCodeOrdinaryAuxiliaryCountsProgram_length]
      omega)
  rw [haux, hcountAt]
  simp [counts, List.map_map, Nat.add_assoc]

set_option backward.proofsInPublic true in
/-- The left part of the complete annotated compiler list is exactly
the side list already identified above. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_left_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (index : ℕ) (hindex : index < code.left.length) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code)[index]'(by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega)).indices =
      (code.left[index].ports.map fun edge => 2 * edge.val) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables false
            code.left[index])).map
          fun mode =>
            2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take index).sum + mode := by
  unfold rawCodeOrdinaryNumericPlacedBlocks
  rw [List.getElem_append_left (by
    simpa [ordinarySideNumericBlocks] using hindex)]
  exact ordinarySideNumericBlocks_left_getElem_indices
    tables code hwell index hindex

set_option backward.proofsInPublic true in
/-- The complete compiler list continues with the right shore after
all left vertices, without resetting the auxiliary prefix. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_right_indices
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (index : ℕ) (hindex : index < code.right.length) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code)[code.left.length + index]'(by
        rw [rawCodeOrdinaryNumericPlacedBlocks_length]
        omega)).indices =
      (code.right[index].ports.map fun edge =>
        2 * edge.val + 1) ++
        (List.range
          (ordinaryRowAuxiliaryCount tables true
            code.right[index])).map
          fun mode =>
            2 * (rawCodeOrdinaryEdgeTokensProgram.run code).length +
              (((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
                code).take (code.left.length + index)).sum + mode := by
  unfold rawCodeOrdinaryNumericPlacedBlocks
  rw [List.getElem_append_right (by
    simp [ordinarySideNumericBlocks])]
  simpa [ordinarySideNumericBlocks] using
    ordinarySideNumericBlocks_right_getElem_indices
      tables code hwell index hindex

/-- The exact numeric index lists printed for every vertex coincide
with numeric labels of the semantic all-occupied block word. This
identifies the source-paid auxiliary prefixes and both physical
shores in one equality of ordered lists. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_indices_allOne
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    (rawCodeOrdinaryNumericPlacedBlocks tables code).map
      NumericPlacedBlock.indices =
    (ordinaryCompiledModeBlocks tables code
      (fun _ : Fin code.edgeCount => (1 : Fin 2))).map
      (fun block =>
        (block.1 ++ block.2).map ordinaryCompilerModeNumber) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map,
      rawCodeOrdinaryNumericPlacedBlocks_length,
      ordinaryCompiledModeBlocks_length]
  · intro index hleftLength hrightLength
    have hindex : index <
        code.left.length + code.right.length := by
      simpa only [List.length_map,
        rawCodeOrdinaryNumericPlacedBlocks_length] using
          hleftLength
    have hphysical :
        (rawCodeOrdinaryEdgeTokensProgram.run code).length =
          code.edgeCount :=
      rawCodeOrdinaryEdgeTokensProgram_length code hwell
    rw [List.getElem_map, List.getElem_map]
    by_cases hleft : index < code.left.length
    · have hraw :=
        rawCodeOrdinaryNumericPlacedBlocks_left_indices
          tables code hwell index hleft
      have hsemantic :=
        ordinaryAllOne_compiledLeftNumericBlock
          tables code index hleft
      dsimp only at hsemantic
      rw [List.get_eq_getElem] at hsemantic
      rw [List.getElem_map] at hsemantic
      rw [hraw, hphysical]
      exact hsemantic.symm
    · let rightIndex := index - code.left.length
      have hright : rightIndex < code.right.length := by
        dsimp [rightIndex]
        omega
      have heq : code.left.length + rightIndex = index := by
        dsimp [rightIndex]
        omega
      have hraw :=
        rawCodeOrdinaryNumericPlacedBlocks_right_indices
          tables code hwell rightIndex hright
      have hsemantic :=
        ordinaryAllOne_compiledRightNumericBlock
          tables code rightIndex hright
      dsimp only at hsemantic
      rw [List.get_eq_getElem] at hsemantic
      rw [List.getElem_map] at hsemantic
      have hmatch :
          ((rawCodeOrdinaryNumericPlacedBlocks tables code)[code.left.length + rightIndex]'(by
              rw [rawCodeOrdinaryNumericPlacedBlocks_length]
              omega)).indices =
            (((ordinaryCompiledModeBlocks tables code
              (fun _ : Fin code.edgeCount => (1 : Fin 2)))[code.left.length + rightIndex]'(by
                rw [ordinaryCompiledModeBlocks_length]
                omega)).1 ++
              ((ordinaryCompiledModeBlocks tables code
                (fun _ : Fin code.edgeCount => (1 : Fin 2)))[code.left.length + rightIndex]'(by
                  rw [ordinaryCompiledModeBlocks_length]
                  omega)).2).map ordinaryCompilerModeNumber := by
        rw [hraw, hphysical]
        exact hsemantic.symm
      simpa only [heq] using hmatch

/-- Flattening numeric vertex blocks is numeric mapping of their
semantic interleaved word. -/
theorem numericInterleavedBlocks_flatten
    {e : ℕ}
    (blocks : List
      (List (EdgeModeLetter e ⊕ ℕ) ×
        List (EdgeModeLetter e ⊕ ℕ))) :
    (blocks.map fun block =>
      (block.1 ++ block.2).map
        ordinaryCompilerModeNumber).flatten =
      (interleavedModeBlocks blocks).map
        ordinaryCompilerModeNumber := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      change
        (block.1 ++ block.2).map
            ordinaryCompilerModeNumber ++
          (rest.map fun next =>
            (next.1 ++ next.2).map
              ordinaryCompilerModeNumber).flatten =
        ((block.1 ++ block.2) ++
          interleavedModeBlocks rest).map
            ordinaryCompilerModeNumber
      rw [ih]
      simp only [List.map_append]

/-- Public unit incidence and the source-paid consecutive auxiliary
prefix make **every** numeric mode in the actual placed compiler
block list globally unique. This discharges the hypothesis of the
official local-cell theorem in the preceding module. -/
theorem rawCodeOrdinaryNumericPlacedBlocks_indices_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    ((rawCodeOrdinaryNumericPlacedBlocks tables code).map
      NumericPlacedBlock.indices).flatten.Nodup := by
  rw [rawCodeOrdinaryNumericPlacedBlocks_indices_allOne
    tables code hwell]
  rw [numericInterleavedBlocks_flatten]
  exact ordinaryCompiledNumericWord_nodup tables code hwell
    (fun _ => 1)

/-- A selected vertex cell in the actual signed public compiler is
its exact local chart cell. The only remaining selector is the
literal decomposition of the printed vertex list around that vertex;
all endpoint validity and global uniqueness follow from the official
input itself. -/
theorem planeInputOrdinarySignedSparseData_localCell
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (before after : List (NumericPlacedBlock P.K))
    (selected : NumericPlacedBlock P.K)
    (hsplit : rawCodeOrdinaryNumericPlacedBlocks
      tables input.val = before ++ selected :: after)
    (i j : Fin selected.indices.length) :
    numericSkewCell
      (selected.indices[i.val], selected.indices[j.val])
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 =
      numericSkewCell (i.val, j.val) selected.records := by
  exact planeInputOrdinarySignedSparseData_localCell_of_nodup
    tables signing input before after selected hsplit
      (rawCodeOrdinaryNumericPlacedBlocks_indices_nodup
        tables input.val input.property.1) i j

/-- The same official cross-vertex zero law indexed by two distinct
source vertex positions, without an append decomposition premise. -/
theorem planeInputOrdinarySignedSparseData_crossBlock_zero_at
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (first second : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    (hne : first ≠ second)
    (row column : ℕ)
    (hrow : row ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        first).indices)
    (hcolumn : column ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        second).indices) :
    numericSkewCell (row, column)
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 = 0 := by
  rw [planeInputOrdinarySignedSparseData_localRecords]
  exact numericPlacedBlocksCell_zero_of_distinct_positions
    (rawCodeOrdinaryNumericPlacedBlocks tables input.val)
    (rawCodeOrdinaryNumericPlacedBlocks_valid
      tables input.val input.property.1)
    (rawCodeOrdinaryNumericPlacedBlocks_indices_nodup
      tables input.val input.property.1)
    first second hne row column hrow hcolumn

end SymPlGH.Bridge.Gaussian
