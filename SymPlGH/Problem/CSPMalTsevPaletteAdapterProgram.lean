module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.MalTsevCSPPaletteFrameProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid public CSP to fixed-palette block adapter

The public code stores a physical constraint list. A fixed support table
is attached to every occurrence of its label, retaining the original ordered
scope, including repeated variable indices and empty scopes. The finite
palette and its support tables are compile-time parameters. No search over
the assignment space is performed by this adapter.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CSPMalTsevPaletteAdapterProgram.N := natBitEncoding
open CSPMalTsevPaletteAdapterProgram
abbrev F_cSPMalTsevPaletteAdapterProgram (d : ℕ) := finBitEncoding d
abbrev Row_cSPMalTsevPaletteAdapterProgram (d : ℕ) := listBitEncoding (F_cSPMalTsevPaletteAdapterProgram d)
abbrev Rows_cSPMalTsevPaletteAdapterProgram (d : ℕ) := listBitEncoding (Row_cSPMalTsevPaletteAdapterProgram d)
abbrev Indices_cSPMalTsevPaletteAdapterProgram := listBitEncoding N
abbrev Entry_cSPMalTsevPaletteAdapterProgram (d : ℕ) := prodBitEncoding Indices_cSPMalTsevPaletteAdapterProgram (Rows_cSPMalTsevPaletteAdapterProgram d)
abbrev Block_cSPMalTsevPaletteAdapterProgram (d : ℕ) := listBitEncoding (Entry_cSPMalTsevPaletteAdapterProgram d)
abbrev Blocks_cSPMalTsevPaletteAdapterProgram (d : ℕ) := listBitEncoding (Block_cSPMalTsevPaletteAdapterProgram d)
abbrev RawConstraints := listBitEncoding RawConstraint.bitEncoding
abbrev Markers_cSPMalTsevPaletteAdapterProgram := listBitEncoding unitBitEncoding

/-- Extract the literal numeric label of one public constraint. -/
noncomputable def RawConstraint.labelProgram :
    Program RawConstraint ℕ RawConstraint.bitEncoding N where
  run item := item.label
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.label)
      (raw := (projectFirst N Indices_cSPMalTsevPaletteAdapterProgram).outputSize)
    · intro item; rfl
    · intro item; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.label)
      (raw := (projectFirst N Indices_cSPMalTsevPaletteAdapterProgram).polytime)
    · intro item; rfl
    · intro item; rfl

/-- The label program reads the label of a raw constraint. -/
@[simp] theorem RawConstraint.labelProgram_run
    (item : RawConstraint) :
    RawConstraint.labelProgram.run item = item.label := rfl

/-- Keep precisely the occurrences carrying one fixed language label. -/
noncomputable def rawConstraintLabelBlockProgram
    (label : ℕ) :
    Program (List RawConstraint) (List RawConstraint)
      RawConstraints RawConstraints :=
  filterFramedList
    (equal.comp
      (RawConstraint.labelProgram.fanout
        (constant RawConstraint.bitEncoding N label)))

/-- The label block program lists the constraints with a given label. -/
@[simp] theorem rawConstraintLabelBlockProgram_run
    (label : ℕ) (constraints : List RawConstraint) :
    (rawConstraintLabelBlockProgram label).run constraints =
      constraints.filter (fun item => decide (item.label = label)) := by
  simp only [rawConstraintLabelBlockProgram,
    filterFramedList_run]
  apply List.filter_congr
  intro item _
  rfl

/-- Attach one fixed support table while preserving every stored scope. -/
noncomputable def rawConstraintSupportEntryProgram
    (d : ℕ) (support : List (List (Fin d))) :
    Program RawConstraint
      (List ℕ × List (List (Fin d)))
      RawConstraint.bitEncoding (Entry_cSPMalTsevPaletteAdapterProgram d) :=
  RawConstraint.scopeProgram.fanout
    (constant RawConstraint.bitEncoding (Rows_cSPMalTsevPaletteAdapterProgram d) support)

/-- The support entry program pairs the scope with the support. -/
@[simp] theorem rawConstraintSupportEntryProgram_run
    (d : ℕ) (support : List (List (Fin d)))
    (item : RawConstraint) :
    (rawConstraintSupportEntryProgram d support).run item =
      (item.scope, support) := rfl

/-- One physical block of all occurrences with a fixed label. -/
noncomputable def rawConstraintSupportBlockProgram
    (d label : ℕ) (support : List (List (Fin d))) :
    Program (List RawConstraint)
      (List (List ℕ × List (List (Fin d))))
      RawConstraints (Block_cSPMalTsevPaletteAdapterProgram d) :=
  (mapFramedList
    (rawConstraintSupportEntryProgram d support)).comp
      (rawConstraintLabelBlockProgram label)

/-- The support block program lists, for each constraint with the given label, its scope paired
    with `support`. -/
@[simp] theorem rawConstraintSupportBlockProgram_run
    (d label : ℕ) (support : List (List (Fin d)))
    (constraints : List RawConstraint) :
    (rawConstraintSupportBlockProgram d label support).run
        constraints =
      (constraints.filter (fun item => decide (item.label = label))).map
        (fun item => (item.scope, support)) := by
  simp [rawConstraintSupportBlockProgram]

/-- The fixed sequence of support tables determines the grouped blocks.
The first label is normally zero; the recursive index keeps every later
label aligned with its table. -/
def rawConstraintSupportBlocks
    {d : ℕ} (firstLabel : ℕ)
    (supports : List (List (List (Fin d))))
    (constraints : List RawConstraint) :
    List (List (List ℕ × List (List (Fin d)))) :=
  match supports with
  | [] => []
  | support :: rest =>
      (constraints.filter (fun item => decide (item.label = firstLabel))).map
          (fun item => (item.scope, support)) ::
        rawConstraintSupportBlocks (firstLabel + 1) rest constraints

/-- There is one support block per entry of `supports`. -/
theorem rawConstraintSupportBlocks_length
    {d : ℕ} (firstLabel : ℕ)
    (supports : List (List (List (Fin d))))
    (constraints : List RawConstraint) :
    (rawConstraintSupportBlocks firstLabel supports
      constraints).length = supports.length := by
  induction supports generalizing firstLabel with
  | nil => rfl
  | cons support rest ih =>
      simp [rawConstraintSupportBlocks, ih]

/-- Each position of the output is the block of the corresponding
numeric language label, with its exact fixed support table. -/
theorem rawConstraintSupportBlocks_ofFn
    {d k : ℕ} (firstLabel : ℕ)
    (supports : Fin k → List (List (Fin d)))
    (constraints : List RawConstraint) :
    rawConstraintSupportBlocks firstLabel
        (List.ofFn supports) constraints =
      List.ofFn (fun label : Fin k =>
        (constraints.filter (fun item =>
          decide (item.label = firstLabel + label.val))).map
          (fun item => (item.scope, supports label))) := by
  induction k generalizing firstLabel with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ]
      simp only [rawConstraintSupportBlocks]
      rw [ih]
      rw [List.ofFn_succ]
      congr 1
      congr 1
      funext label
      simp only [Fin.val_succ]
      congr 1
      simp [Nat.add_comm, Nat.add_left_comm]

/-- Zipping the lists of two tuples gives the list of the paired tuple. -/
theorem zip_ofFn_pair
    {k : ℕ} {A B : Type}
    (first : Fin k → A) (second : Fin k → B) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn (fun i => (first i, second i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.ofFn_succ, List.zip_cons_cons]
      congr 1
      exact ih (fun i => first i.succ)
        (fun i => second i.succ)

/-- A source-paid traversal of a fixed palette. The only variable-size
input is the public list of framed constraint occurrences. -/
noncomputable def rawConstraintSupportBlocksProgram
    (d : ℕ) (firstLabel : ℕ) :
    (supports : List (List (List (Fin d)))) →
    Program (List RawConstraint)
      (List (List (List ℕ × List (List (Fin d)))))
      RawConstraints (Blocks_cSPMalTsevPaletteAdapterProgram d)
  | [] => constant RawConstraints (Blocks_cSPMalTsevPaletteAdapterProgram d) []
  | support :: rest => by
      let head : Program _ _ RawConstraints (Block_cSPMalTsevPaletteAdapterProgram d) :=
        rawConstraintSupportBlockProgram d firstLabel support
      let singleton : Program _ _ RawConstraints (Blocks_cSPMalTsevPaletteAdapterProgram d) :=
        (singletonFramedList (Block_cSPMalTsevPaletteAdapterProgram d)).comp head
      let tail : Program _ _ RawConstraints (Blocks_cSPMalTsevPaletteAdapterProgram d) :=
        rawConstraintSupportBlocksProgram d (firstLabel + 1) rest
      exact (appendFramedList (Block_cSPMalTsevPaletteAdapterProgram d)).comp
        (singleton.fanout tail)

/-- The support blocks program lists the support blocks of all labels. -/
@[simp] theorem rawConstraintSupportBlocksProgram_run
    (d firstLabel : ℕ)
    (supports : List (List (List (Fin d))))
    (constraints : List RawConstraint) :
    (rawConstraintSupportBlocksProgram d firstLabel supports).run
        constraints =
      rawConstraintSupportBlocks firstLabel supports constraints := by
  induction supports generalizing firstLabel with
  | nil => rfl
  | cons support rest ih =>
      simp [rawConstraintSupportBlocksProgram,
        rawConstraintSupportBlocks, ih]

/-- The declared variable count is already written in unary in the public
complexity encoding, so the marker list is a byte-for-byte view of it. -/
noncomputable def RawInstance.variableMarkersProgram :
    Program RawInstance (List Unit)
      RawInstance.complexityBitEncoding Markers_cSPMalTsevPaletteAdapterProgram := by
  let raw : Program (ℕ × List RawConstraint) (List Unit)
      (prodBitEncoding unaryNatBitEncoding RawConstraints)
      Markers_cSPMalTsevPaletteAdapterProgram :=
    unaryMarkers.comp (projectFirst unaryNatBitEncoding RawConstraints)
  exact {
    run := fun code => List.replicate code.variableCount ()
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := fun code : RawInstance =>
          List.replicate code.variableCount ())
        (raw := raw.outputSize)
      · intro code; rfl
      · intro code; rfl
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := fun code : RawInstance =>
          List.replicate code.variableCount ())
        (raw := raw.polytime)
      · intro code; rfl
      · intro code; rfl }

/-- The variable markers program lists one marker per variable. -/
@[simp] theorem RawInstance.variableMarkersProgram_run
    (code : RawInstance) :
    RawInstance.variableMarkersProgram.run code =
      List.replicate code.variableCount () := rfl

/-- Direct source-paid adapter from a public CSP code to the physical
input of the fixed-palette frame constructor. -/
noncomputable def RawInstance.malTsevPaletteInputProgram
    (d : ℕ) (supports : List (List (List (Fin d)))) :
    Program RawInstance
      (List Unit ×
        List (List (List ℕ × List (List (Fin d)))))
      RawInstance.complexityBitEncoding
      (prodBitEncoding Markers_cSPMalTsevPaletteAdapterProgram (Blocks_cSPMalTsevPaletteAdapterProgram d)) :=
  RawInstance.variableMarkersProgram.fanout
    ((rawConstraintSupportBlocksProgram d 0 supports).comp
      RawInstance.constraintListProgram)

/-- The palette input program pairs the variable markers with the support blocks. -/
@[simp] theorem RawInstance.malTsevPaletteInputProgram_run
    (d : ℕ) (supports : List (List (List (Fin d))))
    (code : RawInstance) :
    (RawInstance.malTsevPaletteInputProgram d supports).run code =
      (List.replicate code.variableCount (),
        rawConstraintSupportBlocks 0 supports
          code.constraints) := by
  simp [RawInstance.malTsevPaletteInputProgram]

end SymPlGH.Problem.CSP
