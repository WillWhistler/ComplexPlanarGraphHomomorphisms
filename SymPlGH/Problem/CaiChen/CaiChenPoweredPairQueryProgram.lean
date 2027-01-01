module

public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairRaw
public import SymPlGH.Problem.InvariantGramQueryProgram

/-!
# Costed numeric writer for powered-pair queries

For fixed tuple width and power, each binary source edge emits one
first-endpoint table row and the specified number of second-endpoint
rows. The writer uses the source's physical edge list and unary vertex
count to pay for all output fields.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

abbrev N_caiChenPoweredPairQueryProgram := natBitEncoding
abbrev U_caiChenPoweredPairQueryProgram := unaryNatBitEncoding
abbrev L_caiChenPoweredPairQueryProgram := listBitEncoding N_caiChenPoweredPairQueryProgram
abbrev C_caiChenPoweredPairQueryProgram := RawConstraint.bitEncoding
abbrev CList_caiChenPoweredPairQueryProgram := listBitEncoding C_caiChenPoweredPairQueryProgram
abbrev RawSource_caiChenPoweredPairQueryProgram := RawInstance.complexityBitEncoding
abbrev RawFields_caiChenPoweredPairQueryProgram := prodBitEncoding U_caiChenPoweredPairQueryProgram CList_caiChenPoweredPairQueryProgram
abbrev EntryInput_caiChenPoweredPairQueryProgram := prodBitEncoding U_caiChenPoweredPairQueryProgram (prodBitEncoding N_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram)

/-- A total raw table row at a selected source endpoint. -/
def rawPoweredPairLocalRow (n : ℕ) (side : Fin 2)
    (oldCount position : ℕ) (item : RawConstraint) : RawConstraint :=
  { label := 0
    scope := List.ofFn (fun port : Fin n =>
        port.val + n * (item.scope[side.val]?.getD 0)) ++
      [oldCount * n + position] }

/-- Standard-TM2 row printer for a fixed source endpoint. -/
noncomputable def rawPoweredPairLocalRowProgram (n : ℕ)
    (side : Fin 2) :
    Program (ℕ × (ℕ × RawConstraint)) RawConstraint
      EntryInput_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram := by
  let oldCount := projectFirst U_caiChenPoweredPairQueryProgram (prodBitEncoding N_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram)
  let entry := projectSecond U_caiChenPoweredPairQueryProgram (prodBitEncoding N_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram)
  let position := (projectFirst N_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram).comp entry
  let item := (projectSecond N_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram).comp entry
  let endpoint := (rawEndpointProgram side.val).comp item
  let vertexTuple := (cableSideProgram n).comp endpoint
  let fixedN : Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_caiChenPoweredPairQueryProgram U_caiChenPoweredPairQueryProgram :=
    constant EntryInput_caiChenPoweredPairQueryProgram U_caiChenPoweredPairQueryProgram n
  let oldBlock := unaryToBinary.comp
    (mulUnary.comp (oldCount.fanout fixedN))
  let privateIndex := add.comp (oldBlock.fanout position)
  let scope := (appendFramedList N_caiChenPoweredPairQueryProgram).comp
    (vertexTuple.fanout
      ((singletonFramedList N_caiChenPoweredPairQueryProgram).comp privateIndex))
  let fields := (constant EntryInput_caiChenPoweredPairQueryProgram N_caiChenPoweredPairQueryProgram 0).fanout scope
  have hpoly : PolytimeComputable EntryInput_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram
      (fun input : ℕ × (ℕ × RawConstraint) =>
        rawPoweredPairLocalRow n side
          input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : ℕ × (ℕ × RawConstraint) =>
        rawPoweredPairLocalRow n side
          input.1 input.2.1 input.2.2)
      (raw := fields.polytime)
    · intro _; rfl
    · rintro ⟨vertexCount, edge, constraint⟩
      change (prodBitEncoding N_caiChenPoweredPairQueryProgram L_caiChenPoweredPairQueryProgram).encode
          (fields.run (vertexCount, (edge, constraint))) =
        C_caiChenPoweredPairQueryProgram.encode
          (rawPoweredPairLocalRow n side
            vertexCount edge constraint)
      simp [fields, scope, vertexTuple, endpoint,
        privateIndex, oldBlock, oldCount, fixedN, entry,
        position, item, rawPoweredPairLocalRow,
        Nat.mul_comm]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- `rawPoweredPairLocalRowProgram` computes `rawPoweredPairLocalRow`. -/
@[simp] theorem rawPoweredPairLocalRowProgram_run
    (n : ℕ) (side : Fin 2) (oldCount position : ℕ)
    (item : RawConstraint) :
    (rawPoweredPairLocalRowProgram n side).run
        (oldCount, (position, item)) =
      rawPoweredPairLocalRow n side oldCount position item := rfl

/-- The fixed list of table rows emitted for one source edge. -/
def rawPoweredPairRows (n power oldCount position : ℕ)
    (item : RawConstraint) : List RawConstraint :=
  List.ofFn fun copy : Fin (power + 1) =>
    rawPoweredPairLocalRow n
      (if copy = 0 then 0 else 1)
      oldCount position item

/-- Costed fixed-width row list for one source edge. -/
noncomputable def rawPoweredPairRowsProgram (n power : ℕ) :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput_caiChenPoweredPairQueryProgram CList_caiChenPoweredPairQueryProgram :=
  (listFixedPrograms EntryInput_caiChenPoweredPairQueryProgram C_caiChenPoweredPairQueryProgram
    (List.ofFn fun copy : Fin (power + 1) =>
      rawPoweredPairLocalRowProgram n
        (if copy = 0 then 0 else 1))).transport
    (fun input => rawPoweredPairRows n power
      input.1 input.2.1 input.2.2)
    (by
      rintro ⟨oldCount, position, item⟩
      simp [rawPoweredPairRows])

/-- `rawPoweredPairRowsProgram` computes `rawPoweredPairRows`. -/
@[simp] theorem rawPoweredPairRowsProgram_run
    (n power oldCount position : ℕ)
    (item : RawConstraint) :
    (rawPoweredPairRowsProgram n power).run
        (oldCount, (position, item)) =
      rawPoweredPairRows n power oldCount position item := rfl

/-- Edge-major list of all output table rows. -/
def rawPoweredPairConstraints (n power oldCount : ℕ)
    (items : List RawConstraint) : List RawConstraint :=
  (items.mapIdx fun position item =>
    rawPoweredPairRows n power oldCount position item).flatten

/-- Indexed physical row map and framed-list flattening. -/
noncomputable def rawPoweredPairConstraintsProgram (n power : ℕ) :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U_caiChenPoweredPairQueryProgram CList_caiChenPoweredPairQueryProgram) CList_caiChenPoweredPairQueryProgram :=
  (flattenFramedList C_caiChenPoweredPairQueryProgram).comp
    (indexedRetainedWordRow (rawPoweredPairRowsProgram n power))

/-- `rawPoweredPairConstraintsProgram` computes `rawPoweredPairConstraints`. -/
@[simp] theorem rawPoweredPairConstraintsProgram_run
    (n power oldCount : ℕ) (items : List RawConstraint) :
    (rawPoweredPairConstraintsProgram n power).run
        (oldCount, items) =
      rawPoweredPairConstraints n power oldCount items := by
  simp [rawPoweredPairConstraintsProgram,
    rawPoweredPairConstraints]

/-- Raw output fields computed from the source word. -/
noncomputable def rawPoweredPairFieldsProgram (n power : ℕ) :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource_caiChenPoweredPairQueryProgram RawFields_caiChenPoweredPairQueryProgram := by
  let fields := rawGramSourceFieldsProgram
  let oldCount := (projectFirst U_caiChenPoweredPairQueryProgram CList_caiChenPoweredPairQueryProgram).comp fields
  let items := (projectSecond U_caiChenPoweredPairQueryProgram CList_caiChenPoweredPairQueryProgram).comp fields
  let edgeCount := (framedListLengthUnary C_caiChenPoweredPairQueryProgram).comp items
  let fixedN : Program RawInstance ℕ RawSource_caiChenPoweredPairQueryProgram U_caiChenPoweredPairQueryProgram :=
    constant RawSource_caiChenPoweredPairQueryProgram U_caiChenPoweredPairQueryProgram n
  let vertexBlock := mulUnary.comp (oldCount.fanout fixedN)
  let total := addUnary.comp (vertexBlock.fanout edgeCount)
  let rows := (rawPoweredPairConstraintsProgram n power).comp
    (oldCount.fanout items)
  exact total.fanout rows

/-- The powered pair fields program computes the fields of the powered pair instance. -/
@[simp] theorem rawPoweredPairFieldsProgram_run
    (n power : ℕ) (raw : RawInstance) :
    (rawPoweredPairFieldsProgram n power).run raw =
      (raw.variableCount * n + raw.constraints.length,
        rawPoweredPairConstraints n power
          raw.variableCount raw.constraints) := by
  simp [rawPoweredPairFieldsProgram]

/-- A source-paid row agrees with its checked numeric table row. -/
theorem rawPoweredPairLocalRow_eq_checked
    (n : ℕ) (source : Code)
    (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin (power + 1)) :
    rawPoweredPairLocalRow n
        (if copy = 0 then 0 else 1)
        source.val.variableCount edge.val
        (source.val.constraintAt edge) =
      poweredPairRawConstraint n source edge copy := by
  let side : Fin 2 := if copy = 0 then 0 else 1
  have hendpoint := rawGram_endpoint_eq_checked source edge side
  have hmatch : gramSourceEndpoint source edge side =
      poweredPairSourceEndpoint source edge copy := by
    dsimp [side, gramSourceEndpoint,
      poweredPairSourceEndpoint]
    split_ifs <;> rfl
  have hindex (port : Fin n) :
      port.val + n *
        (source.val.constraintAt edge).scope[side.val]?.getD 0 =
      (Fin.castAdd source.val.constraints.length
        (finProdFinEquiv
          (poweredPairSourceEndpoint source edge copy,
            port))).val := by
    rw [hendpoint, hmatch]
    simp [finProdFinEquiv_apply_val]
  have hscope :
      poweredPairRawScope n source edge copy =
        List.ofFn (fun port : Fin n =>
          (Fin.castAdd source.val.constraints.length
            (finProdFinEquiv
              (poweredPairSourceEndpoint source edge copy,
                port))).val) ++
          [(Fin.natAdd
            (source.val.variableCount * n) edge).val] := by
    unfold poweredPairRawScope
    rw [List.ofFn_succ']
    simp
  simp only [rawPoweredPairLocalRow,
    poweredPairRawConstraint, hscope]
  congr 1
  congr 1
  apply List.ofFn_inj.mpr
  funext port
  exact hindex port

/-- Edge-major physical rows are the canonical checked constraint list. -/
theorem rawPoweredPairConstraints_eq_checked
    (n power : ℕ) (source : Code) :
    rawPoweredPairConstraints n power
        source.val.variableCount source.val.constraints =
      (poweredPairRawCode n power source).constraints := by
  rw [rawPoweredPairConstraints, List.mapIdx_eq_ofFn]
  simp only [show (poweredPairRawCode n power source).constraints =
      List.ofFn (fun slot : Fin
        (source.val.constraints.length * (power + 1)) =>
          poweredPairRawConstraint n source
            (finProdFinEquiv.symm slot).1
            (finProdFinEquiv.symm slot).2) from rfl]
  rw [List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext edge
  have hslot (copy : Fin (power + 1)) :
      (finProdFinEquiv.symm
        (⟨edge.val * (power + 1) + copy.val,
          by
            calc
              edge.val * (power + 1) + copy.val <
                  edge.val * (power + 1) + (power + 1) :=
                Nat.add_lt_add_left copy.isLt _
              _ = (edge.val + 1) * (power + 1) := by ring
              _ ≤ source.val.constraints.length * (power + 1) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt edge.isLt)⟩ : Fin
            (source.val.constraints.length * (power + 1)))) =
        (edge, copy) := by
    have hcode :
        (⟨edge.val * (power + 1) + copy.val, by
            calc
              edge.val * (power + 1) + copy.val <
                  edge.val * (power + 1) + (power + 1) :=
                Nat.add_lt_add_left copy.isLt _
              _ = (edge.val + 1) * (power + 1) := by ring
              _ ≤ source.val.constraints.length * (power + 1) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt edge.isLt)⟩ :
          Fin (source.val.constraints.length * (power + 1))) =
            finProdFinEquiv (edge, copy) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val, Nat.add_comm,
        Nat.mul_comm]
    rw [hcode]
    exact Equiv.symm_apply_apply _ _
  simp only [hslot]
  change rawPoweredPairRows n power
      source.val.variableCount edge.val
      (source.val.constraintAt edge) =
    List.ofFn (fun copy : Fin (power + 1) =>
      poweredPairRawConstraint n source edge copy)
  simp only [rawPoweredPairRows]
  apply List.ofFn_inj.mpr
  funext copy
  exact rawPoweredPairLocalRow_eq_checked n source edge copy

/-- The source-paid raw writer emits precisely the checked output
fields, including the variable count. -/
theorem rawPoweredPairFieldsProgram_eq_checked
    (n power : ℕ) (source : Code) :
    (rawPoweredPairFieldsProgram n power).run source.val =
      (poweredPairCheckedCode n power source).val.serialise := by
  rw [rawPoweredPairFieldsProgram_run]
  simp [RawInstance.serialise, poweredPairCheckedCode,
    poweredPairRawCode, rawPoweredPairConstraints_eq_checked]

/-- Checked standard-TM2 printer for the powered-pair table query. -/
noncomputable def poweredPairQueryProgram (n power : ℕ) :
    Program Code
      (RawInstance.CheckedInstance (poweredPairTableFamily n))
      bitEncoding
      (RawInstance.checkedComplexityBitEncoding
        (poweredPairTableFamily n)) := by
  have hpoly : PolytimeComputable bitEncoding
      (RawInstance.checkedComplexityBitEncoding
        (poweredPairTableFamily n))
      (poweredPairCheckedCode n power) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val)
      (function := poweredPairCheckedCode n power)
      (raw := (rawPoweredPairFieldsProgram n power).polytime)
    · intro _; rfl
    · intro source
      change RawFields_caiChenPoweredPairQueryProgram.encode
          ((rawPoweredPairFieldsProgram n power).run source.val) =
        RawFields_caiChenPoweredPairQueryProgram.encode
          (poweredPairCheckedCode n power source).val.serialise
      rw [rawPoweredPairFieldsProgram_eq_checked]
  exact Program.ofPolytime _ _ _ hpoly

/-- `poweredPairQueryProgram` computes `poweredPairCheckedCode`. -/
@[simp] theorem poweredPairQueryProgram_run
    (n power : ℕ) (source : Code) :
    (poweredPairQueryProgram n power).run source =
      poweredPairCheckedCode n power source := rfl

end SymPlGH.Problem.CaiChen
