module

public import SymPlGH.Problem.InvariantGramRaw
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableSideProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Reduction.ExactProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Costed numeric writer for two-constraint Gram queries

Each physical binary edge gets two table constraints and one private
tuple of fixed width. The source edge list pays for the occurrence
count; the target variable count is written in unary.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

abbrev N_invariantGramQueryProgram := natBitEncoding
abbrev InvariantGramQueryProgram.U := unaryNatBitEncoding
open InvariantGramQueryProgram
abbrev L_invariantGramQueryProgram := listBitEncoding N_invariantGramQueryProgram
abbrev InvariantGramQueryProgram.C := RawConstraint.bitEncoding
abbrev InvariantGramQueryProgram.CList := listBitEncoding C
abbrev InvariantGramQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev RawFields_invariantGramQueryProgram := prodBitEncoding U CList
abbrev InvariantGramQueryProgram.EntryInput := prodBitEncoding U (prodBitEncoding N_invariantGramQueryProgram C)

/-- Numeric IDs of the private tuple belonging to one raw occurrence. -/
def rawGramPrivateScope (m oldCount position : ℕ) : List ℕ :=
  List.ofFn fun port : Fin m =>
    oldCount + (port.val + m * position)

/-- Costed private-scope writer from the unary source count and the
binary physical list position. -/
noncomputable def rawGramPrivateScopeProgram (m : ℕ) :
    Program (ℕ × ℕ) (List ℕ)
      (prodBitEncoding U N_invariantGramQueryProgram) L_invariantGramQueryProgram := by
  let oldCountProgram := projectFirst U N_invariantGramQueryProgram
  let positionProgram := projectSecond U N_invariantGramQueryProgram
  let side := (cableSideProgram m).comp positionProgram
  let offset := unaryToBinary.comp oldCountProgram
  exact ((retainedWordRow add).comp (offset.fanout side)).transport
    (fun input => rawGramPrivateScope m input.1 input.2)
    (by
      rintro ⟨oldCount, position⟩
      simp [rawGramPrivateScope, side, offset,
        oldCountProgram, positionProgram, Function.comp_def])

/-- `rawGramPrivateScopeProgram` computes `rawGramPrivateScope`. -/
@[simp] theorem rawGramPrivateScopeProgram_run
    (m oldCount position : ℕ) :
    (rawGramPrivateScopeProgram m).run (oldCount, position) =
      rawGramPrivateScope m oldCount position := rfl

/-- Total raw row at a selected binary endpoint; a missing endpoint
defaults to zero before checked-source alignment is applied. -/
def rawGramLocalRow (m side oldCount position : ℕ)
    (item : RawConstraint) : RawConstraint :=
  { label := 0
    scope := item.scope[side]?.getD 0 ::
      rawGramPrivateScope m oldCount position }

/-- Costed printer for one selected endpoint and shared private tuple. -/
noncomputable def rawGramLocalRowProgram (m side : ℕ) :
    Program (ℕ × (ℕ × RawConstraint)) RawConstraint
      EntryInput C := by
  let oldCountProgram := projectFirst U (prodBitEncoding N_invariantGramQueryProgram C)
  let entry := projectSecond U (prodBitEncoding N_invariantGramQueryProgram C)
  let positionProgram := (projectFirst N_invariantGramQueryProgram C).comp entry
  let itemProgram := (projectSecond N_invariantGramQueryProgram C).comp entry
  let endpoint := (rawEndpointProgram side).comp itemProgram
  let privateScope := (rawGramPrivateScopeProgram m).comp
    (oldCountProgram.fanout positionProgram)
  let newScope := (appendFramedList N_invariantGramQueryProgram).comp
    (((singletonFramedList N_invariantGramQueryProgram).comp endpoint).fanout privateScope)
  let fields := (constant EntryInput N_invariantGramQueryProgram 0).fanout newScope
  have hpoly : PolytimeComputable EntryInput C
      (fun input : ℕ × (ℕ × RawConstraint) =>
        rawGramLocalRow m side input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : ℕ × (ℕ × RawConstraint) =>
        rawGramLocalRow m side input.1 input.2.1 input.2.2)
      (raw := fields.polytime)
    · intro _; rfl
    · rintro ⟨oldCount, position, item⟩
      change (prodBitEncoding N_invariantGramQueryProgram L_invariantGramQueryProgram).encode
          (fields.run (oldCount, (position, item))) =
        C.encode (rawGramLocalRow m side oldCount position item)
      simp [fields, newScope, endpoint, privateScope,
        oldCountProgram, entry, positionProgram, itemProgram,
        rawGramLocalRow]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- `rawGramLocalRowProgram` computes `rawGramLocalRow`. -/
@[simp] theorem rawGramLocalRowProgram_run
    (m side oldCount position : ℕ) (item : RawConstraint) :
    (rawGramLocalRowProgram m side).run
        (oldCount, (position, item)) =
      rawGramLocalRow m side oldCount position item := rfl

/-- Two raw table constraints emitted for one numbered source edge. -/
def rawGramPair (m oldCount position : ℕ)
    (item : RawConstraint) : List RawConstraint :=
  [rawGramLocalRow m 0 oldCount position item,
   rawGramLocalRow m 1 oldCount position item]

/-- Costed pair writer for one physical edge occurrence. -/
noncomputable def rawGramPairProgram (m : ℕ) :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput CList :=
  (listFixedPrograms EntryInput C
    [rawGramLocalRowProgram m 0,
      rawGramLocalRowProgram m 1]).transport
    (fun input => rawGramPair m input.1 input.2.1 input.2.2)
    (by rintro ⟨oldCount, position, item⟩; rfl)

/-- `rawGramPairProgram` computes `rawGramPair`. -/
@[simp] theorem rawGramPairProgram_run
    (m oldCount position : ℕ) (item : RawConstraint) :
    (rawGramPairProgram m).run
        (oldCount, (position, item)) =
      rawGramPair m oldCount position item := rfl

/-- The raw output occurrence row in edge-major, side-minor order. -/
def rawGramConstraints (m oldCount : ℕ)
    (items : List RawConstraint) : List RawConstraint :=
  (items.mapIdx fun position item =>
    rawGramPair m oldCount position item).flatten

/-- Costed indexed map followed by physical framed-list flattening. -/
noncomputable def rawGramConstraintsProgram (m : ℕ) :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U CList) CList :=
  (flattenFramedList C).comp
    (indexedRetainedWordRow (rawGramPairProgram m))

/-- `rawGramConstraintsProgram` computes `rawGramConstraints`. -/
@[simp] theorem rawGramConstraintsProgram_run
    (m oldCount : ℕ) (items : List RawConstraint) :
    (rawGramConstraintsProgram m).run (oldCount, items) =
      rawGramConstraints m oldCount items := by
  simp [rawGramConstraintsProgram, rawGramConstraints]

/-- Erase the raw source wrapper to its unary count and framed edge row. -/
noncomputable def rawGramSourceFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields_invariantGramQueryProgram := by
  have hpoly : PolytimeComputable RawSource RawFields_invariantGramQueryProgram
      RawInstance.serialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := RawInstance.serialise)
      (raw := (Program.identity RawFields_invariantGramQueryProgram).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The program returns the variable count and the constraints of the raw source. -/
@[simp] theorem rawGramSourceFieldsProgram_run (raw : RawInstance) :
    rawGramSourceFieldsProgram.run raw =
      (raw.variableCount, raw.constraints) := rfl

/-- Total raw fields of the two-constraint Gram query. -/
noncomputable def rawGramFieldsProgram (m : ℕ) :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields_invariantGramQueryProgram := by
  let fields := rawGramSourceFieldsProgram
  let oldCount := (projectFirst U CList).comp fields
  let items := (projectSecond U CList).comp fields
  let edgeCount := (framedListLengthUnary C).comp items
  let fixedM : Program RawInstance ℕ RawSource U :=
    constant RawSource U m
  let privateCount := mulUnary.comp (edgeCount.fanout fixedM)
  let total := addUnary.comp (oldCount.fanout privateCount)
  let rows := (rawGramConstraintsProgram m).comp
    (oldCount.fanout items)
  exact total.fanout rows

/-- The fields program adds `m` private ports per constraint. -/
@[simp] theorem rawGramFieldsProgram_run
    (m : ℕ) (raw : RawInstance) :
    (rawGramFieldsProgram m).run raw =
      (raw.variableCount + raw.constraints.length * m,
        rawGramConstraints m raw.variableCount raw.constraints) := by
  simp [rawGramFieldsProgram]

/-- The physical private indices agree with the checked target's
product-indexed private tuple. -/
theorem rawGramPrivateScope_eq_checked
    (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length) :
    rawGramPrivateScope m source.val.variableCount occurrence.val =
      gramPrivateScope m source occurrence := by
  unfold rawGramPrivateScope gramPrivateScope
  congr 1

/-- The total raw endpoint reader agrees with a checked binary scope. -/
theorem rawGram_endpoint_eq_checked
    (source : Code)
    (occurrence : Fin source.val.constraints.length)
    (side : Fin 2) :
    (source.val.constraintAt occurrence).scope[side.val]?.getD 0 =
      (gramSourceEndpoint source occurrence side).val := by
  have hscope := source.val.constraintAt_scope_eq_ofFn_variableAt
    source.prop occurrence
  rw [hscope]
  fin_cases side <;>
    simp [gramSourceEndpoint, binaryFamily]

/-- The two raw rows printed at a checked edge are exactly the two
checked table rows. -/
theorem rawGramPair_eq_checked
    (m : ℕ) (source : Code)
    (occurrence : Fin source.val.constraints.length) :
    rawGramPair m source.val.variableCount occurrence.val
        (source.val.constraintAt occurrence) =
      gramRawPair m source occurrence := by
  have hfirst := rawGram_endpoint_eq_checked source occurrence 0
  have hsecond := rawGram_endpoint_eq_checked source occurrence 1
  have hprivate := rawGramPrivateScope_eq_checked m source occurrence
  have hzero :
      (source.val.constraintAt occurrence).scope[0]?.getD 0 =
        (gramSourceEndpoint source occurrence 0).val := by
    simpa using hfirst
  have hone :
      (source.val.constraintAt occurrence).scope[1]?.getD 0 =
        (gramSourceEndpoint source occurrence 1).val := by
    simpa using hsecond
  simp [rawGramPair, gramRawPair, rawGramLocalRow,
    gramRawConstraint, hzero, hone, hprivate]

/-- Flattening the physical edge-major pair row yields the checked
numeric target's canonical constraint list. -/
theorem rawGramConstraints_eq_checked
    (m : ℕ) (source : Code) :
    rawGramConstraints m source.val.variableCount
        source.val.constraints =
      (gramExpandedRawCode m source).constraints := by
  rw [rawGramConstraints, List.mapIdx_eq_ofFn]
  simp only [show (gramExpandedRawCode m source).constraints =
      List.ofFn (fun slot : Fin
        (source.val.constraints.length * 2) =>
          gramRawConstraint m source
            (finProdFinEquiv.symm slot).1
            (gramSourceEndpoint source
              (finProdFinEquiv.symm slot).1
              (finProdFinEquiv.symm slot).2)) from rfl]
  rw [List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext occurrence
  have hslot (side : Fin 2) :
      (finProdFinEquiv.symm
        (⟨occurrence.val * 2 + side.val,
          by omega⟩ : Fin
            (source.val.constraints.length * 2))) =
        (occurrence, side) := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    simp [finProdFinEquiv_apply_val]
    omega
  simp only [hslot]
  change rawGramPair m source.val.variableCount occurrence.val
      (source.val.constraintAt occurrence) =
    List.ofFn (fun side : Fin 2 =>
      gramRawConstraint m source occurrence
        (gramSourceEndpoint source occurrence side))
  rw [rawGramPair_eq_checked]
  simp [gramRawPair, List.ofFn_succ]

/-- The source-paid raw writer emits the exact checked Gram query code. -/
theorem rawGramFieldsProgram_eq_checked
    (m : ℕ) (source : Code) :
    (rawGramFieldsProgram m).run source.val =
      (gramExpandedCode m source).val.serialise := by
  rw [rawGramFieldsProgram_run]
  simp [RawInstance.serialise, gramExpandedCode,
    gramExpandedRawCode, rawGramConstraints_eq_checked]

/-- Checked standard-TM2 writer for the complete Gram query. -/
noncomputable def gramExpandedQueryProgram (m : ℕ) :
    Program Code
      (RawInstance.CheckedInstance (gramTableFamily m))
      bitEncoding
      (RawInstance.checkedComplexityBitEncoding
        (gramTableFamily m)) := by
  have hpoly : PolytimeComputable bitEncoding
      (RawInstance.checkedComplexityBitEncoding
        (gramTableFamily m))
      (gramExpandedCode m) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val)
      (function := gramExpandedCode m)
      (raw := (rawGramFieldsProgram m).polytime)
    · intro _; rfl
    · intro source
      change RawFields_invariantGramQueryProgram.encode
          ((rawGramFieldsProgram m).run source.val) =
        RawFields_invariantGramQueryProgram.encode (gramExpandedCode m source).val.serialise
      rw [rawGramFieldsProgram_eq_checked]
  exact Program.ofPolytime _ _ _ hpoly

/-- `gramExpandedQueryProgram` computes `gramExpandedCode`. -/
@[simp] theorem gramExpandedQueryProgram_run
    (m : ℕ) (source : Code) :
    (gramExpandedQueryProgram m).run source =
      gramExpandedCode m source := rfl

end SymPlGH.Problem.GraphMatrix
