module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryBorderedPermutationPhase
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryAuxiliaryFramesProgram

/-!
# Concrete source rows and augmented mode words

This module builds the physical-first/auxiliary-suffix mode word from
the ordinary compiler's public left-then-right rows and its printed
auxiliary counts. It records exactly which finite order obligations
are needed to apply the bordered permutation phase theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Bridge.ClosedPortTableUniform

/-- The physical occupied-mode words of public vertices, left rows
before right rows, preserving each row's port order. -/
def ordinaryCodePhysicalBlocks
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    List (List (EdgeModeLetter code.edgeCount ⊕ ℕ)) :=
  let width := ordinaryOccupiedWidth assignment
  (code.left.map fun row =>
      row.ports.flatMap fun edge =>
        (leftWireModeBlock width edge).map Sum.inl) ++
    (code.right.map fun row =>
      row.ports.flatMap fun edge =>
        (rightWireModeBlock width edge).map Sum.inl)

/-- A vertex's actual auxiliary block starts at its prior-count
prefix; this is the same left-then-right offset convention printed by
`rawCodeOrdinaryAuxiliaryPrefixProgram`. -/
def ordinaryAuxiliaryRows : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | count :: rest, offset =>
      ((List.range count).map fun mode => offset + mode) ::
        ordinaryAuxiliaryRows rest (offset + count)

/-- There is one auxiliary row per count. -/
theorem ordinaryAuxiliaryRows_length
    (counts : List ℕ) (offset : ℕ) :
    (ordinaryAuxiliaryRows counts offset).length =
      counts.length := by
  induction counts generalizing offset with
  | nil => rfl
  | cons count rest ih => simp [ordinaryAuxiliaryRows, ih]

/-- Flattening consecutive auxiliary rows recovers one increasing
global suffix, with no gap and no repeated mode. -/
theorem ordinaryAuxiliaryRows_flatten
    (counts : List ℕ) (offset : ℕ) :
    (ordinaryAuxiliaryRows counts offset).flatten =
      (List.range counts.sum).map (offset + ·) := by
  induction counts generalizing offset with
  | nil => rfl
  | cons count rest ih =>
      simp only [ordinaryAuxiliaryRows, List.flatten_cons,
        List.sum_cons, ih]
      rw [List.range_add, List.map_append]
      simp [List.map_map, Nat.add_assoc]

/-- The augmented block word instantiated with the actual printed
auxiliary-count row. Each physical port uses the program's `2e` or
`2e+1` global mode, and every auxiliary rank follows all `2e` modes. -/
noncomputable def ordinaryCompiledModeBlocks
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    List (List (EdgeModeLetter code.edgeCount ⊕ ℕ) ×
      List (EdgeModeLetter code.edgeCount ⊕ ℕ)) :=
  let counts :=
    (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code
  (ordinaryCodePhysicalBlocks code assignment).zip
    ((ordinaryAuxiliaryRows counts 0).map
      (fun row => row.map Sum.inr))

/-- The auxiliary counts list has one entry per row. -/
theorem rawCodeOrdinaryAuxiliaryCountsProgram_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
      code).length = code.left.length + code.right.length := by
  rw [rawCodeOrdinaryAuxiliaryCountsProgram_run,
    rawCodeOrdinaryLocalPacketsProgram_run]
  simp

/-- The physical blocks of the compiled code have one entry per row. -/
theorem ordinaryCodePhysicalBlocks_length
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    (ordinaryCodePhysicalBlocks code assignment).length =
      code.left.length + code.right.length := by
  simp [ordinaryCodePhysicalBlocks]

/-- The local row's exact chart auxiliary rank, selected through the
same fixed-palette packet table as the costed compiler. -/
noncomputable def ordinaryRowAuxiliaryCount
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool)
    {e : ℕ} (row : Row e) : ℕ :=
  ((flatRowOrdinaryLocalPacketProgram tables right).run
    (flattenRow row)).1

/-- The auxiliary count of a left row is the auxiliary count of the chart of its label. -/
theorem ordinaryRowAuxiliaryCount_left_chart
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.left.length) :
    ordinaryRowAuxiliaryCount tables false row =
      (tables.left ⟨row.label, hlabel⟩).auxiliaryCount := by
  have h := congrArg Prod.fst
    (fixedOrdinaryLocalPackets_left_get tables
      ⟨row.label, hlabel⟩)
  simpa only [ordinaryRowAuxiliaryCount,
    flatRowOrdinaryLocalPacketProgram_run,
    flattenRow, ordinaryLocalBorderedPacket] using h

/-- The auxiliary count of a right row is the auxiliary count of the chart of its label. -/
theorem ordinaryRowAuxiliaryCount_right_chart
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    {e : ℕ} (row : Row e)
    (hlabel : row.label < P.palette.right.length) :
    ordinaryRowAuxiliaryCount tables true row =
      (tables.right ⟨row.label, hlabel⟩).auxiliaryCount := by
  have h := congrArg Prod.fst
    (fixedOrdinaryLocalPackets_right_get tables
      ⟨row.label, hlabel⟩)
  simpa only [ordinaryRowAuxiliaryCount,
    flatRowOrdinaryLocalPacketProgram_run,
    flattenRow, ordinaryLocalBorderedPacket] using h

/-- The auxiliary counts of a code list the auxiliary count of each left row followed by that of
    each right row. -/
theorem ordinaryCompiledAuxiliaryCounts_rows
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryAuxiliaryCountsProgram tables).run code =
      (code.left.map
        (ordinaryRowAuxiliaryCount tables false)) ++
      (code.right.map
        (ordinaryRowAuxiliaryCount tables true)) := by
  rw [rawCodeOrdinaryAuxiliaryCountsProgram_run,
    rawCodeOrdinaryLocalPacketsProgram_run]
  simp only [List.map_append, List.map_map]
  congr 1

private theorem ordinaryPhysicalRow_length
    {e : ℕ} (assignment : Fin e → Fin 2)
    (right : Bool) (row : Row e) :
    (row.ports.flatMap fun edge =>
      (wireModeBlock (ordinaryOccupiedWidth assignment)
        edge right).map
          (Sum.inl : EdgeModeLetter e →
            EdgeModeLetter e ⊕ ℕ)).length =
      (row.ports.map (ordinaryOccupiedWidth assignment)).sum := by
  simp [List.length_flatMap, wireModeBlock]

private theorem ordinaryPhysicalRow_length_mod_two
    {e : ℕ} (assignment : Fin e → Fin 2)
    (right : Bool) (row : Row e) :
    (((row.ports.flatMap fun edge =>
      (wireModeBlock (ordinaryOccupiedWidth assignment)
        edge right).map
          (Sum.inl : EdgeModeLetter e →
            EdgeModeLetter e ⊕ ℕ)).length : ℕ) : ZMod 2) =
      rowParitySum row (ordinaryOccupationBits assignment) := by
  rw [ordinaryPhysicalRow_length,
    rowParitySum_eq_listSum]
  have hsum (ports : List (Fin e)) :
      (((ports.map (ordinaryOccupiedWidth assignment)).sum : ℕ) :
          ZMod 2) =
        (ports.map (ordinaryOccupationBits assignment)).sum := by
    induction ports with
    | nil => rfl
    | cons edge rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add,
          ih]
        by_cases h : assignment edge = 1 <;>
          simp [ordinaryOccupiedWidth, ordinaryOccupationBits, h]
  exact hsum row.ports

private theorem ordinarySupportedLeftRow_even
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (row : Row code.edgeCount)
    (hrow : row ∈ code.left) :
    ((row.ports.flatMap fun edge =>
        (leftWireModeBlock (ordinaryOccupiedWidth assignment)
          edge).map
            (Sum.inl : EdgeModeLetter code.edgeCount →
              EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
      ordinaryRowAuxiliaryCount tables false row) % 2 = 0 := by
  obtain ⟨i, hi, hpar⟩ :=
    ordinaryPaletteRow_nonzero_parity P.palette.left
      tables.left row (hcode.1 row hrow)
      assignment (hsupported.1 row hrow)
  have hcount :
      ordinaryRowAuxiliaryCount tables false row =
        (tables.left i).auxiliaryCount := by
    have heq : i = ⟨row.label, (hcode.1 row hrow).choose⟩ :=
      Fin.ext hi
    subst i
    exact ordinaryRowAuxiliaryCount_left_chart
      tables row _
  have hlength := ordinaryPhysicalRow_length_mod_two
    assignment false row
  have hzero :
      (((row.ports.flatMap fun edge =>
          (leftWireModeBlock (ordinaryOccupiedWidth assignment)
            edge).map
              (Sum.inl : EdgeModeLetter code.edgeCount →
                EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
        ordinaryRowAuxiliaryCount tables false row : ℕ) :
          ZMod 2) = 0 := by
    change (((row.ports.flatMap fun edge =>
      (wireModeBlock (ordinaryOccupiedWidth assignment)
        edge false).map
          (Sum.inl : EdgeModeLetter code.edgeCount →
            EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
      ordinaryRowAuxiliaryCount tables false row : ℕ) :
        ZMod 2) = 0
    rw [Nat.cast_add, hlength, hcount, hpar]
    exact CharTwo.add_self_eq_zero _
  exact Nat.even_iff.mp
    (ZMod.natCast_eq_zero_iff_even.mp hzero)

private theorem ordinarySupportedRightRow_even
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (row : Row code.edgeCount)
    (hrow : row ∈ code.right) :
    ((row.ports.flatMap fun edge =>
        (rightWireModeBlock (ordinaryOccupiedWidth assignment)
          edge).map
            (Sum.inl : EdgeModeLetter code.edgeCount →
              EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
      ordinaryRowAuxiliaryCount tables true row) % 2 = 0 := by
  obtain ⟨i, hi, hpar⟩ :=
    ordinaryPaletteRow_nonzero_parity P.palette.right
      tables.right row (hcode.2.1 row hrow)
      assignment (hsupported.2 row hrow)
  have hcount :
      ordinaryRowAuxiliaryCount tables true row =
        (tables.right i).auxiliaryCount := by
    have heq : i = ⟨row.label, (hcode.2.1 row hrow).choose⟩ :=
      Fin.ext hi
    subst i
    exact ordinaryRowAuxiliaryCount_right_chart
      tables row _
  have hlength := ordinaryPhysicalRow_length_mod_two
    assignment true row
  have hzero :
      (((row.ports.flatMap fun edge =>
          (rightWireModeBlock (ordinaryOccupiedWidth assignment)
            edge).map
              (Sum.inl : EdgeModeLetter code.edgeCount →
                EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
        ordinaryRowAuxiliaryCount tables true row : ℕ) :
          ZMod 2) = 0 := by
    change (((row.ports.flatMap fun edge =>
      (wireModeBlock (ordinaryOccupiedWidth assignment)
        edge true).map
          (Sum.inl : EdgeModeLetter code.edgeCount →
            EdgeModeLetter code.edgeCount ⊕ ℕ)).length +
      ordinaryRowAuxiliaryCount tables true row : ℕ) :
        ZMod 2) = 0
    rw [Nat.cast_add, hlength, hcount, hpar]
    exact CharTwo.add_self_eq_zero _
  exact Nat.even_iff.mp
    (ZMod.natCast_eq_zero_iff_even.mp hzero)

private theorem ordinaryCodePhysicalCounts_forall₂
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment) :
    List.Forall₂
      (fun physical count =>
        (physical.length + count) % 2 = 0)
      (ordinaryCodePhysicalBlocks code assignment)
      ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
        code) := by
  rw [ordinaryCompiledAuxiliaryCounts_rows]
  change List.Forall₂
    (fun physical count => (physical.length + count) % 2 = 0)
    ((code.left.map fun row =>
        row.ports.flatMap fun edge =>
          (leftWireModeBlock (ordinaryOccupiedWidth assignment)
            edge).map Sum.inl) ++
      (code.right.map fun row =>
        row.ports.flatMap fun edge =>
          (rightWireModeBlock (ordinaryOccupiedWidth assignment)
            edge).map Sum.inl))
    ((code.left.map
        (ordinaryRowAuxiliaryCount tables false)) ++
      (code.right.map
        (ordinaryRowAuxiliaryCount tables true)))
  have hleft (rows : List (Row code.edgeCount))
      (hsubset : ∀ row ∈ rows, row ∈ code.left) :
      List.Forall₂
        (fun (physical : List
            (EdgeModeLetter code.edgeCount ⊕ ℕ)) count =>
          (physical.length + count) % 2 = 0)
        (rows.map fun row =>
          row.ports.flatMap fun edge =>
            (leftWireModeBlock (ordinaryOccupiedWidth assignment)
              edge).map
                (Sum.inl : EdgeModeLetter code.edgeCount →
                  EdgeModeLetter code.edgeCount ⊕ ℕ))
        (rows.map (ordinaryRowAuxiliaryCount tables false)) := by
    induction rows with
    | nil => exact .nil
    | cons row rest ih =>
        exact .cons
          (ordinarySupportedLeftRow_even tables code hcode
            assignment hsupported row
            (hsubset row (by simp)))
          (ih (by
            intro other hother
            exact hsubset other (by simp [hother])))
  have hright (rows : List (Row code.edgeCount))
      (hsubset : ∀ row ∈ rows, row ∈ code.right) :
      List.Forall₂
        (fun (physical : List
            (EdgeModeLetter code.edgeCount ⊕ ℕ)) count =>
          (physical.length + count) % 2 = 0)
        (rows.map fun row =>
          row.ports.flatMap fun edge =>
            (rightWireModeBlock (ordinaryOccupiedWidth assignment)
              edge).map
                (Sum.inl : EdgeModeLetter code.edgeCount →
                  EdgeModeLetter code.edgeCount ⊕ ℕ))
        (rows.map (ordinaryRowAuxiliaryCount tables true)) := by
    induction rows with
    | nil => exact .nil
    | cons row rest ih =>
        exact .cons
          (ordinarySupportedRightRow_even tables code hcode
            assignment hsupported row
            (hsubset row (by simp)))
          (ih (by
            intro other hother
            exact hsubset other (by simp [hother])))
  have happend
      {α β : Type} {R : α → β → Prop}
      {firstPhysical secondPhysical : List α}
      {firstCounts secondCounts : List β}
      (hfirst : List.Forall₂ R firstPhysical firstCounts)
      (hsecond : List.Forall₂ R secondPhysical secondCounts) :
      List.Forall₂ R
        (firstPhysical ++ secondPhysical)
        (firstCounts ++ secondCounts) := by
    induction hfirst with
    | nil => simpa using hsecond
    | cons _ htail ih => exact .cons ‹_› ih
  exact happend
    (hleft code.left (by intro row hrow; exact hrow))
    (hright code.right (by intro row hrow; exact hrow))

private theorem auxiliaryRows_zip_localEven
    {α : Type} (physical : List (List α))
    (counts : List ℕ) (offset : ℕ)
    (inject : ℕ → α)
    (hrel : List.Forall₂
      (fun row count => (row.length + count) % 2 = 0)
      physical counts) :
    ∀ block ∈ physical.zip
      ((ordinaryAuxiliaryRows counts offset).map
        (fun row => row.map inject)),
      (block.1.length + block.2.length) % 2 = 0 := by
  induction hrel generalizing offset with
  | nil => simp [ordinaryAuxiliaryRows]
  | @cons row count rows counts hpar htail ih =>
      intro block hblock
      simp only [ordinaryAuxiliaryRows, List.map_cons,
        List.zip_cons_cons, List.mem_cons] at hblock
      rcases hblock with hfirst | hrest
      · subst block
        simpa using hpar
      · exact ih (offset + count) block hrest

private theorem flatten_map_rowPorts
    {e : ℕ} {α : Type} (rows : List (Row e))
    (f : Fin e → List α) :
    (rows.map fun row => row.ports.flatMap f).flatten =
      (sidePorts rows).flatMap f := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp [sidePorts, ih]

private theorem flatten_map_map
    {α β : Type} (rows : List (List α)) (f : α → β) :
    (rows.map fun row => row.map f).flatten =
      rows.flatten.map f := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.map_append, ih]

/-- The concrete blocks use one row for each public vertex. -/
theorem ordinaryCompiledModeBlocks_length
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    (ordinaryCompiledModeBlocks tables code assignment).length =
      code.left.length + code.right.length := by
  simp [ordinaryCompiledModeBlocks,
    ordinaryCodePhysicalBlocks_length,
    ordinaryAuxiliaryRows_length]

/-- Flattening the concrete physical rows gives precisely the
raw-code port word used by the width-one sign theorem. -/
theorem ordinaryCompiledModeBlocks_physicalWord
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) =
      (leftWireModeWord (ordinaryOccupiedWidth assignment)
          (sidePorts code.left) ++
        rightWireModeWord (ordinaryOccupiedWidth assignment)
          (sidePorts code.right)).map Sum.inl := by
  have hlength :
      (ordinaryCodePhysicalBlocks code assignment).length =
      ((ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
        0).map (fun row => row.map
          (fun mode : ℕ =>
            (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ)))).length := by
    simp [ordinaryCodePhysicalBlocks_length,
      ordinaryAuxiliaryRows_length]
  change (((ordinaryCodePhysicalBlocks code assignment).zip
      ((ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
        0).map (fun row => row.map
          (fun mode : ℕ =>
            (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ))))).map
        Prod.fst).flatten = _
  rw [List.map_fst_zip (le_of_eq hlength)]
  simp only [ordinaryCodePhysicalBlocks,
    List.flatten_append, flatten_map_rowPorts,
    List.map_append, leftWireModeWord,
    rightWireModeWord,
    List.map_flatMap]

/-- Every auxiliary index is the program's monotone global suffix
based on the complete printed count row. -/
theorem ordinaryCompiledModeBlocks_auxiliaryWord
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) =
      (List.range
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
          code).sum).map (Sum.inr : ℕ →
            EdgeModeLetter code.edgeCount ⊕ ℕ) := by
  have hlength :
      (ordinaryCodePhysicalBlocks code assignment).length =
      ((ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
        0).map (fun row => row.map
          (fun mode : ℕ =>
            (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ)))).length := by
    simp [ordinaryCodePhysicalBlocks_length,
      ordinaryAuxiliaryRows_length]
  change (((ordinaryCodePhysicalBlocks code assignment).zip
      ((ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
        0).map (fun row => row.map
          (fun mode : ℕ =>
            (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ))))).map
        Prod.snd).flatten = _
  rw [List.map_snd_zip (le_of_eq hlength.symm)]
  rw [flatten_map_map, ordinaryAuxiliaryRows_flatten]
  simp

/-- The compiler's actual suffix is strictly increasing, even when
some supplied local charts have zero auxiliary modes. -/
theorem ordinaryCompiledModeBlocks_auxiliaryOrder
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    AuxiliaryModeBlocksOrdered
      (ordinaryAugmentedModeRank
        (ordinaryOccupiedWidth assignment))
      (ordinaryCompiledModeBlocks tables code assignment) := by
  apply AuxiliaryModeBlocksOrdered.of_pairwise
  rw [ordinaryCompiledModeBlocks_auxiliaryWord]
  apply List.Pairwise.map
    (R := (· < ·))
    (S := fun first second =>
      ordinaryAugmentedModeRank
          (ordinaryOccupiedWidth assignment) first <
        ordinaryAugmentedModeRank
          (ordinaryOccupiedWidth assignment) second)
    (Sum.inr : ℕ → EdgeModeLetter code.edgeCount ⊕ ℕ)
  · intro first second hlt
    change 2 * code.edgeCount + first <
      2 * code.edgeCount + second
    omega
  · exact List.pairwise_lt_range

private theorem ordinaryEdgeModePhysicalRank_lt
    {e : ℕ} (assignment : Fin e → Fin 2)
    (letter : EdgeModeLetter e)
    (hmode : letter.2.1 <
      ordinaryOccupiedWidth assignment letter.1) :
    edgeModePhysicalRank
        (ordinaryOccupiedWidth assignment) letter < 2 * e := by
  let width := ordinaryOccupiedWidth assignment
  have hoff : edgeBlockPrefixOffset width letter.1 ≤
      letter.1.val := by
    rw [edgeBlockPrefixOffset_eq_finPrefix]
    calc
      (∑ i : Fin letter.1.val,
        width (Fin.castLE letter.1.isLt.le i)) ≤
          ∑ _ : Fin letter.1.val, 1 := by
            apply Finset.sum_le_sum
            intro i _
            simp only [width, ordinaryOccupiedWidth]
            split_ifs <;> omega
      _ = letter.1.val := by simp
  have hwidth : width letter.1 ≤ 1 := by
    simp only [width, ordinaryOccupiedWidth]
    split_ifs <;> omega
  have hindex := letter.1.isLt
  change letter.2.1 < width letter.1 at hmode
  change edgeMajorPhysicalRank
    (edgeBlockPrefixOffset width) letter.1
      letter.2.1 letter.2.2 < 2 * e
  cases letter.2.2 <;>
    simp only [edgeMajorPhysicalRank,
      Bool.false_eq_true, ↓reduceIte] <;>
    omega

/-- No occupied physical mode reaches the compiler's auxiliary
suffix. This bound uses the Boolean width-one fact, including on
malformed codes; the port-order theorem separately needs incidence. -/
theorem ordinaryCompiledModeBlocks_physicalBeforeAuxiliary
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    ∀ physical ∈ physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment),
      ∀ auxiliary ∈ auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment),
        ordinaryAugmentedModeRank
            (ordinaryOccupiedWidth assignment) physical <
          ordinaryAugmentedModeRank
            (ordinaryOccupiedWidth assignment) auxiliary := by
  intro physical hphysical auxiliary hauxiliary
  rw [ordinaryCompiledModeBlocks_physicalWord] at hphysical
  rw [ordinaryCompiledModeBlocks_auxiliaryWord] at hauxiliary
  obtain ⟨letter, hletter, rfl⟩ := List.mem_map.mp hphysical
  obtain ⟨number, _, rfl⟩ := List.mem_map.mp hauxiliary
  have hmode : letter.2.1 <
      ordinaryOccupiedWidth assignment letter.1 := by
    rcases List.mem_append.mp hletter with hleft | hright
    · unfold leftWireModeWord at hleft
      obtain ⟨edge, _, hblock⟩ := List.mem_flatMap.mp hleft
      obtain ⟨hedge, _, hbound⟩ := mem_wireModeBlock
        (ordinaryOccupiedWidth assignment) edge false
        letter hblock
      simpa [hedge] using hbound
    · unfold rightWireModeWord at hright
      obtain ⟨edge, _, hblock⟩ := List.mem_flatMap.mp hright
      obtain ⟨hedge, _, hbound⟩ := mem_wireModeBlock
        (ordinaryOccupiedWidth assignment) edge true
        letter hblock
      simpa [hedge] using hbound
  change edgeModePhysicalRank
      (ordinaryOccupiedWidth assignment) letter <
    2 * code.edgeCount + number
  have hbound := ordinaryEdgeModePhysicalRank_lt
    assignment letter hmode
  omega

/-- Every supported assignment has even occupied-plus-auxiliary
size at each actual printed vertex block. This follows from the
supplied chart's support parity and the compiler's exact count row. -/
theorem ordinaryCompiledModeBlocks_localEven
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment) :
    ∀ block ∈ ordinaryCompiledModeBlocks
        tables code assignment,
      (block.1.length + block.2.length) % 2 = 0 := by
  unfold ordinaryCompiledModeBlocks
  exact auxiliaryRows_zip_localEven
    (ordinaryCodePhysicalBlocks code assignment)
    ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
    0 (Sum.inr : ℕ →
      EdgeModeLetter code.edgeCount ⊕ ℕ)
    (ordinaryCodePhysicalCounts_forall₂ tables code
      hcode assignment hsupported)

end SymPlGH.Bridge.Gaussian
