module

public import SymPlGH.Problem.CSPMalTsevPaletteAdapterCorrect
public import SymPlGH.Core.MalTsevFrameNormalize
public import Mathlib.Tactic
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeStructuralCertificate
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.CSPMalTsevSupport
public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic
public import SymPlGH.Complexity.Structured.MalTsevZeroVariableConstraintProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Public fixed-language CSP support frames

For a fixed language with supplied exact, preserved support tables,
the standard TM2 program reads the public complexity code, groups its
physical constraint frames, and prints a pairwise frame for the
original CSP support. The positive-variable case uses the fixed-arity
palette fold. The zero-variable branch is handled separately.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core

variable {d : ℕ} {K : Type*} [Field K]

/-- Fixed-language frame constructor with no supplied frame input.
The arities and finite support tables are fixed program constants. -/
noncomputable def RawInstance.malTsevPublicFrameProgram
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    Program RawInstance (List (List (Fin d)))
      RawInstance.complexityBitEncoding
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  (malTsevCSPPaletteFrameProgram d
      (List.ofFn L.arity) default operation).comp
    (RawInstance.malTsevPaletteInputProgram d
      (List.ofFn tables.table))

/-- The public frame program computes the Mal'tsev frame of an instance. -/
@[simp] theorem RawInstance.malTsevPublicFrameProgram_run
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (RawInstance.malTsevPublicFrameProgram L
      operation tables default).run code =
      (malTsevCSPPaletteFrameProgram d
        (List.ofFn L.arity) default operation).run
          (List.replicate code.variableCount (),
            rawConstraintSupportBlocks 0
              (List.ofFn tables.table)
              code.constraints) := by
  simp [RawInstance.malTsevPublicFrameProgram]

/-- A checked public instance with at least one variable receives
a frame for its exact nonzero assignment support. -/
theorem RawInstance.malTsevPublicFrameProgram_isFrame
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (hn : 0 < code.variableCount) :
    MalTsevFrame
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0)
      (fun assignment => List.ofFn assignment ∈
        (RawInstance.malTsevPublicFrameProgram L operation
          tables default).run code) := by
  have hspec := rawConstraintSupportBlocks_spec
    L operation tables code hwell default
  have hframe :=
    malTsevCSPPaletteFrameProgram_isFrame
      default operation hmalTsev
      (List.replicate code.variableCount ())
      (by simp) hn (List.ofFn L.arity)
      (rawConstraintSupportBlocks 0
        (List.ofFn tables.table) code.constraints)
      hspec
  have hrelation :
      MalTsevPaletteConjunction default
        (fun _ : Fin code.variableCount → Fin d => True)
        (rawConstraintSupportBlocks 0
          (List.ofFn tables.table) code.constraints) =
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0) := by
    funext assignment
    exact propext
      (code.paletteConjunction_iff_support L
        operation tables hwell default assignment)
  rw [hrelation] at hframe
  simpa only [RawInstance.malTsevPublicFrameProgram_run]
    using hframe

/-- Every printed row has the exact declared variable length. -/
theorem RawInstance.malTsevPublicFrameProgram_row_length
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance)
    (row : List (Fin d))
    (hrow : row ∈
      (RawInstance.malTsevPublicFrameProgram L operation
        tables default).run code) :
    row.length = code.variableCount := by
  rw [RawInstance.malTsevPublicFrameProgram_run]
    at hrow
  exact malTsevCSPPaletteFrameProgram_row_length
    default operation
    (List.replicate code.variableCount ())
    (by simp) (List.ofFn L.arity)
    (rawConstraintSupportBlocks 0
      (List.ofFn tables.table) code.constraints)
    row hrow

/-- Grouping affects traversal order only; the conjunction is the
same as the conjunction of the flattened physical entry list. -/
theorem paletteConjunction_iff_flatten {n : ℕ}
    (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (assignment : Fin n → Fin d) :
    MalTsevPaletteConjunction default relation
        blocks assignment ↔
      MalTsevConstraintConjunction default relation
        blocks.flatten assignment := by
  change (relation assignment ∧
    ∀ block ∈ blocks, ∀ entry ∈ block,
      MalTsevConstraintSatisfied default entry assignment) ↔
    (relation assignment ∧
      ∀ entry ∈ blocks.flatten,
        MalTsevConstraintSatisfied default entry assignment)
  constructor
  · rintro ⟨hr, hblocks⟩
    refine ⟨hr, ?_⟩
    intro entry hentry
    obtain ⟨block, hblock, hmember⟩ :=
      List.mem_flatten.mp hentry
    exact hblocks block hblock entry hmember
  · rintro ⟨hr, hentries⟩
    refine ⟨hr, ?_⟩
    intro block hblock entry hentry
    exact hentries entry
      (List.mem_flatten.mpr
        ⟨block, hblock, hentry⟩)

/-- For zero variables, scan every fixed-palette block and print the
singleton empty frame precisely when all nullary constraints accept. -/
noncomputable def RawInstance.malTsevPublicZeroFrameProgram
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    Program RawInstance (List (List (Fin d)))
      RawInstance.complexityBitEncoding
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) := by
  let R := listBitEncoding (finBitEncoding d)
  let Rs := listBitEncoding R
  let M := listBitEncoding unitBitEncoding
  let C := prodBitEncoding
      (listBitEncoding natBitEncoding) Rs
  let B := listBitEncoding C
  let source := RawInstance.complexityBitEncoding
  let blocks : Program RawInstance _ source
      (listBitEncoding B) :=
    (rawConstraintSupportBlocksProgram d 0
      (List.ofFn tables.table)).comp
        RawInstance.constraintListProgram
  let entries : Program RawInstance _ source B :=
    (flattenFramedList C).comp blocks
  let initial : Program RawInstance _ source
      (prodBitEncoding M Rs) :=
    (constant source M []).fanout
      (constant source Rs [[]])
  exact (malTsevZeroVariableConstraintProgram d
    default).comp (initial.fanout entries)

/-- The public zero frame program computes the frame of an instance with no variables. -/
@[simp] theorem RawInstance.malTsevPublicZeroFrameProgram_run
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (RawInstance.malTsevPublicZeroFrameProgram L
      operation tables default).run code =
    (malTsevZeroVariableConstraintProgram d
      default).run
        (([], [[]]),
          (rawConstraintSupportBlocks 0
            (List.ofFn tables.table)
            code.constraints).flatten) := by
  simp [RawInstance.malTsevPublicZeroFrameProgram]

/-- At zero variables the singleton empty row frames the full
unconstrained relation. -/
theorem emptyTupleSingleton_isFrame
    (d : ℕ) :
    MalTsevFrame (fun _ : Fin 0 → Fin d => True)
      (fun tuple => List.ofFn tuple ∈
        ([[]] : List (List (Fin d)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _; trivial
  · intro tuple _
    exact ⟨tuple, by simp⟩
  · intro i
    exact i.elim0

/-- The zero-variable public branch retains and tests every nullary
constraint, so it frames the exact original support even when a
nullary signature vanishes. -/
theorem RawInstance.malTsevPublicZeroFrameProgram_isFrame
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (hzero : code.variableCount = 0) :
    MalTsevFrame
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0)
      (fun assignment => List.ofFn assignment ∈
        (RawInstance.malTsevPublicZeroFrameProgram L
          operation tables default).run code) := by
  cases code with
  | mk count constraints =>
    cases count with
    | succ count => simp at hzero
    | zero =>
        let code : RawInstance := ⟨0, constraints⟩
        let blocks := rawConstraintSupportBlocks 0
          (List.ofFn tables.table) constraints
        have hindices :
            ∀ entry ∈ blocks.flatten,
              entry.1 = [] := by
          intro entry hentry
          obtain ⟨block, hblock, hmember⟩ :=
            List.mem_flatten.mp hentry
          dsimp [blocks] at hblock
          rw [rawConstraintSupportBlocks_ofFn]
            at hblock
          obtain ⟨label, rfl⟩ :=
            List.mem_ofFn.mp hblock
          obtain ⟨item, hfiltered, heq⟩ :=
            List.mem_map.mp hmember
          have hmem : item ∈ constraints :=
            (List.mem_filter.mp hfiltered).1
          have hlocal :=
            hwell.constraintWellFormed item hmem
          have hempty : item.scope = [] := by
            cases hscope : item.scope with
            | nil => rfl
            | cons index rest =>
                have hlt := hlocal.variables_lt index
                  (by simp [hscope])
                omega
          simpa only [← heq] using hempty
        have hframe :=
          malTsevZeroVariableConstraintProgram_isFrame
            default
            (fun _ : Fin 0 → Fin d => True)
            ([[]] : List (List (Fin d)))
            (emptyTupleSingleton_isFrame d)
            blocks.flatten hindices
        have hrelation :
            MalTsevConstraintConjunction default
              (fun _ : Fin 0 → Fin d => True)
              blocks.flatten =
            (fun assignment : Fin 0 → Fin d =>
              (code.denoteWeighted L hwell).assignmentWeight
                assignment ≠ 0) := by
          funext assignment
          exact propext
            ((paletteConjunction_iff_flatten
              default (fun _ : Fin 0 → Fin d => True)
              blocks assignment).symm.trans
                (code.paletteConjunction_iff_support
                  L operation tables hwell default
                  assignment))
        rw [hrelation] at hframe
        simpa only [RawInstance.malTsevPublicZeroFrameProgram_run]
          using hframe

/-- One total standard TM2 program dispatches on the physically
encoded variable count and prints a public CSP support frame. -/
noncomputable def RawInstance.malTsevCompleteFrameProgram
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) :
    Program RawInstance (List (List (Fin d)))
      RawInstance.complexityBitEncoding
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) := by
  let source := RawInstance.complexityBitEncoding
  let rows := listBitEncoding
    (listBitEncoding (finBitEncoding d))
  let count : Program RawInstance ℕ source
      natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp
      RawInstance.variableMarkersProgram
  let isZero : Program RawInstance Bool source
      boolBitEncoding :=
    equal.comp
      (count.fanout
        (constant source natBitEncoding 0))
  let zero := RawInstance.malTsevPublicZeroFrameProgram
    L operation tables default
  let positive := RawInstance.malTsevPublicFrameProgram
    L operation tables default
  exact (selectByBool rows).comp
    (isZero.fanout (zero.fanout positive))

/-- The complete frame program computes the complete Mal'tsev frame. -/
@[simp] theorem RawInstance.malTsevCompleteFrameProgram_run
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d) (code : RawInstance) :
    (RawInstance.malTsevCompleteFrameProgram L
      operation tables default).run code =
      if code.variableCount = 0 then
        (RawInstance.malTsevPublicZeroFrameProgram L
          operation tables default).run code
      else
        (RawInstance.malTsevPublicFrameProgram L
          operation tables default).run code := by
  simp [RawInstance.malTsevCompleteFrameProgram,
    RawInstance.variableMarkersProgram]

/-- The total source-paid constructor frames the official support of
every checked public fixed-language CSP instance, with nullary
constraints and repeated variables included. -/
theorem RawInstance.malTsevCompleteFrameProgram_isFrame
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    MalTsevFrame
      (fun assignment : Fin code.variableCount → Fin d =>
        (code.denoteWeighted L hwell).assignmentWeight
          assignment ≠ 0)
      (fun assignment => List.ofFn assignment ∈
        (RawInstance.malTsevCompleteFrameProgram L
          operation tables default).run code) := by
  by_cases hzero : code.variableCount = 0
  · simpa only [RawInstance.malTsevCompleteFrameProgram_run,
      hzero, ↓reduceIte] using
      (code.malTsevPublicZeroFrameProgram_isFrame
        L operation tables default hwell hzero)
  · simpa only [RawInstance.malTsevCompleteFrameProgram_run,
      hzero, ↓reduceIte] using
      (code.malTsevPublicFrameProgram_isFrame
      L operation hmalTsev tables default hwell
        (Nat.pos_of_ne_zero hzero))

end SymPlGH.Problem.CSP
