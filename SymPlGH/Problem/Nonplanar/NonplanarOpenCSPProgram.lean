module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPRaw
public import SymPlGH.Problem.InvariantGramQueryProgram

/-!
# Physical writer for fixed open-CSP witness substitutions

A fixed open witness is compiled into a finite list of fixed port
programs. Every source occurrence prints one copy of the witness.
The source variable count is unary in the public complexity encoding.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open CSP
open SymPlGH.Problem.GraphMatrix
open scoped Classical

abbrev N_nonplanarOpenCSPProgram := natBitEncoding
abbrev U_nonplanarOpenCSPProgram := unaryNatBitEncoding
abbrev NonplanarOpenCSPProgram.NList := listBitEncoding N_nonplanarOpenCSPProgram
open NonplanarOpenCSPProgram
abbrev C_nonplanarOpenCSPProgram := RawConstraint.bitEncoding
abbrev CList_nonplanarOpenCSPProgram := listBitEncoding C_nonplanarOpenCSPProgram
abbrev RawSource_nonplanarOpenCSPProgram := RawInstance.complexityBitEncoding
abbrev RawFields_nonplanarOpenCSPProgram := prodBitEncoding U_nonplanarOpenCSPProgram CList_nonplanarOpenCSPProgram
abbrev EntryInput_nonplanarOpenCSPProgram := prodBitEncoding U_nonplanarOpenCSPProgram (prodBitEncoding N_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram)

/-- Total source-word index printed at one fixed witness port. -/
noncomputable def rawOpenCSPPort
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint)
    (port : Fin (L.arity (W.label wc)))
    (oldCount position : ℕ)
    (item : RawConstraint) : ℕ :=
  match W.variableAt wc port with
  | .inl boundary => item.scope[boundary.val]?.getD 0
  | .inr internal =>
      oldCount + position * Fintype.card W.Internal +
        ((Fintype.equivFin W.Internal) internal).val

/-- A standard-TM2 port printer for a fixed witness position. -/
noncomputable def rawOpenCSPPortProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint)
    (port : Fin (L.arity (W.label wc))) :
    Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram :=
  let oldCount := projectFirst U_nonplanarOpenCSPProgram (prodBitEncoding N_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram)
  let entry := projectSecond U_nonplanarOpenCSPProgram (prodBitEncoding N_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram)
  let position := (projectFirst N_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram).comp entry
  let item := (projectSecond N_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram).comp entry
  match W.variableAt wc port with
  | .inl boundary => (rawEndpointProgram boundary.val).comp item
  | .inr internal =>
      let oldBinary := unaryToBinary.comp oldCount
      let count : Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram :=
        constant EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram (Fintype.card W.Internal)
      let index : Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram :=
        constant EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram
          ((Fintype.equivFin W.Internal) internal).val
      let block := multiplication.comp (position.fanout count)
      add.comp (oldBinary.fanout
        (add.comp (block.fanout index)))

/-- Running `rawOpenCSPPortProgram` on `(oldCount, (position, item))` returns `rawOpenCSPPort W wc
    port oldCount position item`. -/
@[simp] theorem rawOpenCSPPortProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint)
    (port : Fin (L.arity (W.label wc)))
    (oldCount position : ℕ)
    (item : RawConstraint) :
    (rawOpenCSPPortProgram W wc port).run
        (oldCount, (position, item)) =
      rawOpenCSPPort W wc port oldCount position item := by
  unfold rawOpenCSPPortProgram rawOpenCSPPort
  split <;> simp [*, Nat.add_assoc]

/-- One total raw row printed for a fixed witness constraint. -/
noncomputable def rawOpenCSPRow
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint)
    (oldCount position : ℕ)
    (item : RawConstraint) : RawConstraint where
  label := (W.label wc).val
  scope := List.ofFn fun port =>
    rawOpenCSPPort W wc port oldCount position item

/-- Physical standard-TM2 row printer for one fixed witness
constraint. -/
noncomputable def rawOpenCSPRowProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint) :
    Program (ℕ × (ℕ × RawConstraint)) RawConstraint
      EntryInput_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram := by
  let scope := listFixedPrograms EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram
    (List.ofFn fun port : Fin (L.arity (W.label wc)) =>
      rawOpenCSPPortProgram W wc port)
  let label : Program (ℕ × (ℕ × RawConstraint)) ℕ
      EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram :=
    constant EntryInput_nonplanarOpenCSPProgram N_nonplanarOpenCSPProgram (W.label wc).val
  let fields := label.fanout scope
  have hpoly : PolytimeComputable EntryInput_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram
      (fun input : ℕ × (ℕ × RawConstraint) =>
        rawOpenCSPRow W wc input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : ℕ × (ℕ × RawConstraint) =>
        rawOpenCSPRow W wc input.1 input.2.1 input.2.2)
      (raw := fields.polytime)
    · intro _
      rfl
    · rintro ⟨oldCount, position, item⟩
      change (prodBitEncoding N_nonplanarOpenCSPProgram NList).encode
          (fields.run (oldCount, (position, item))) =
        C_nonplanarOpenCSPProgram.encode (rawOpenCSPRow W wc oldCount position item)
      simp [fields, scope, label, rawOpenCSPRow,
        listFixedPrograms_run, List.map_ofFn,
        Function.comp_def]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- Running `rawOpenCSPRowProgram` on `(oldCount, (position, item))` returns `rawOpenCSPRow W wc
    oldCount position item`. -/
@[simp] theorem rawOpenCSPRowProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (wc : W.Constraint)
    (oldCount position : ℕ)
    (item : RawConstraint) :
    (rawOpenCSPRowProgram W wc).run
        (oldCount, (position, item)) =
      rawOpenCSPRow W wc oldCount position item := rfl

/-- Fixed witness-constraint list emitted for one source occurrence. -/
noncomputable def rawOpenCSPRows
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (oldCount position : ℕ)
    (item : RawConstraint) : List RawConstraint :=
  List.ofFn fun index : Fin (Fintype.card W.Constraint) =>
    rawOpenCSPRow W
      ((Fintype.equivFin W.Constraint).symm index)
      oldCount position item

/-- Physical writer for all witness rows attached to one source
occurrence. -/
noncomputable def rawOpenCSPRowsProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity) :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput_nonplanarOpenCSPProgram CList_nonplanarOpenCSPProgram :=
  (listFixedPrograms EntryInput_nonplanarOpenCSPProgram C_nonplanarOpenCSPProgram
    (List.ofFn fun index : Fin (Fintype.card W.Constraint) =>
      rawOpenCSPRowProgram W
        ((Fintype.equivFin W.Constraint).symm index))).transport
    (fun input => rawOpenCSPRows W
      input.1 input.2.1 input.2.2)
    (by
      rintro ⟨oldCount, position, item⟩
      simp [rawOpenCSPRows]
      funext index
      rfl)

/-- Running `rawOpenCSPRowsProgram` on `(oldCount, (position, item))` returns `rawOpenCSPRows W
    oldCount position item`. -/
@[simp] theorem rawOpenCSPRowsProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (oldCount position : ℕ)
    (item : RawConstraint) :
    (rawOpenCSPRowsProgram W).run
        (oldCount, (position, item)) =
      rawOpenCSPRows W oldCount position item := rfl

/-- All source occurrences in input order, with one fixed block of
witness rows per occurrence. -/
noncomputable def rawOpenCSPConstraints
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (oldCount : ℕ)
    (items : List RawConstraint) : List RawConstraint :=
  (items.mapIdx fun position item =>
    rawOpenCSPRows W oldCount position item).flatten

/-- Indexed framed-list map followed by the physical flattening
program. -/
noncomputable def rawOpenCSPConstraintsProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity) :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U_nonplanarOpenCSPProgram CList_nonplanarOpenCSPProgram) CList_nonplanarOpenCSPProgram :=
  (flattenFramedList C_nonplanarOpenCSPProgram).comp
    (indexedRetainedWordRow (rawOpenCSPRowsProgram W))

/-- Running `rawOpenCSPConstraintsProgram` on `(oldCount, items)` returns `rawOpenCSPConstraints W
    oldCount items`. -/
@[simp] theorem rawOpenCSPConstraintsProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (oldCount : ℕ)
    (items : List RawConstraint) :
    (rawOpenCSPConstraintsProgram W).run (oldCount, items) =
      rawOpenCSPConstraints W oldCount items := by
  simp [rawOpenCSPConstraintsProgram, rawOpenCSPConstraints]

/-- The physical source-word transformation returns the new unary
variable count and framed list of original-language constraints. -/
noncomputable def rawOpenCSPFieldsProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity) :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource_nonplanarOpenCSPProgram RawFields_nonplanarOpenCSPProgram := by
  let fields := rawGramSourceFieldsProgram
  let oldCount := (projectFirst U_nonplanarOpenCSPProgram CList_nonplanarOpenCSPProgram).comp fields
  let items := (projectSecond U_nonplanarOpenCSPProgram CList_nonplanarOpenCSPProgram).comp fields
  let occurrenceCount := (framedListLengthUnary C_nonplanarOpenCSPProgram).comp items
  let fixedInternal : Program RawInstance ℕ RawSource_nonplanarOpenCSPProgram U_nonplanarOpenCSPProgram :=
    constant RawSource_nonplanarOpenCSPProgram U_nonplanarOpenCSPProgram (Fintype.card W.Internal)
  let extra := mulUnary.comp
    (occurrenceCount.fanout fixedInternal)
  let total := addUnary.comp (oldCount.fanout extra)
  let rows := (rawOpenCSPConstraintsProgram W).comp
    (oldCount.fanout items)
  exact total.fanout rows

/-- Running `rawOpenCSPFieldsProgram` on `raw` returns `(openCSPSubstitutionVariableCount raw W,
    rawOpenCSPConstraints W raw.variableCount raw.constraints)`. -/
@[simp] theorem rawOpenCSPFieldsProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (raw : RawInstance) :
    (rawOpenCSPFieldsProgram W).run raw =
      (openCSPSubstitutionVariableCount raw W,
        rawOpenCSPConstraints W raw.variableCount
          raw.constraints) := by
  simp [rawOpenCSPFieldsProgram,
    openCSPSubstitutionVariableCount]

/-- A raw checked-source scope entry agrees with its validated
numeric selector. -/
theorem rawOpenCSPSourceScope_eq_checked
    {arity : ℕ}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (occ : Fin source.val.constraints.length)
    (port : Fin arity) :
    (source.val.constraintAt occ).scope[port.val]?.getD 0 =
      (source.val.variableAt source.property occ port).val := by
  rw [source.val.constraintAt_scope_eq_ofFn_variableAt
    source.property occ]
  simp [fixedTableFamily]

/-- Each total raw port agrees with the checked output variable index
on a checked one-table source. -/
theorem rawOpenCSPPort_eq_checked
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (wc : W.Constraint)
    (port : Fin (L.arity (W.label wc))) :
    rawOpenCSPPort W wc port source.val.variableCount occ.val
        (source.val.constraintAt occ) =
      (openCSPSubstitutionVariable source W occ
        (W.variableAt wc port)).val := by
  cases h : W.variableAt wc port with
  | inl boundary =>
      simp [rawOpenCSPPort, openCSPSubstitutionVariable, h,
        rawOpenCSPSourceScope_eq_checked source occ boundary]
  | inr internal =>
      simp [rawOpenCSPPort, openCSPSubstitutionVariable, h,
        finProdFinEquiv_apply_val, Nat.add_assoc,
        Nat.add_comm, Nat.mul_comm]

/-- The physical row is exactly one checked witness occurrence. -/
theorem rawOpenCSPRow_eq_checked
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (wc : W.Constraint) :
    rawOpenCSPRow W wc source.val.variableCount occ.val
        (source.val.constraintAt occ) =
      openCSPSubstitutionConstraint source W occ wc := by
  apply RawConstraint.ext
  · rfl
  · apply List.ofFn_inj.mpr
    funext port
    exact rawOpenCSPPort_eq_checked source W occ wc port

/-- The physical edge-major row list is the canonical checked output
constraint list. -/
theorem rawOpenCSPConstraints_eq_checked
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    rawOpenCSPConstraints W source.val.variableCount
        source.val.constraints =
      (openCSPSubstitutionRawCode source W).constraints := by
  rw [rawOpenCSPConstraints, List.mapIdx_eq_ofFn]
  simp only [show
    (openCSPSubstitutionRawCode source W).constraints =
      List.ofFn
        (fun slot : Fin
          (openCSPSubstitutionConstraintCount source.val W) =>
          let pair := finProdFinEquiv.symm slot
          openCSPSubstitutionConstraint source W pair.1
            ((Fintype.equivFin W.Constraint).symm pair.2)) from rfl]
  simp only [openCSPSubstitutionConstraintCount]
  rw [List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext occ
  have hslot (index : Fin (Fintype.card W.Constraint)) :
      (finProdFinEquiv.symm
        (⟨occ.val * Fintype.card W.Constraint + index.val,
          by
            calc
              occ.val * Fintype.card W.Constraint + index.val <
                  occ.val * Fintype.card W.Constraint +
                    Fintype.card W.Constraint :=
                Nat.add_lt_add_left index.isLt _
              _ = (occ.val + 1) * Fintype.card W.Constraint := by ring
              _ ≤ source.val.constraints.length *
                    Fintype.card W.Constraint :=
                Nat.mul_le_mul_right _
                  (Nat.succ_le_of_lt occ.isLt)⟩ :
          Fin (source.val.constraints.length *
            Fintype.card W.Constraint))) = (occ, index) := by
    have hcode :
        (⟨occ.val * Fintype.card W.Constraint + index.val,
          by
            calc
              occ.val * Fintype.card W.Constraint + index.val <
                  occ.val * Fintype.card W.Constraint +
                    Fintype.card W.Constraint :=
                Nat.add_lt_add_left index.isLt _
              _ = (occ.val + 1) * Fintype.card W.Constraint := by ring
              _ ≤ source.val.constraints.length *
                    Fintype.card W.Constraint :=
                Nat.mul_le_mul_right _
                  (Nat.succ_le_of_lt occ.isLt)⟩ :
          Fin (source.val.constraints.length *
            Fintype.card W.Constraint)) =
          finProdFinEquiv (occ, index) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val, Nat.add_comm,
        Nat.mul_comm]
    rw [hcode]
    exact Equiv.symm_apply_apply _ _
  simp only [hslot]
  change rawOpenCSPRows W source.val.variableCount occ.val
      (source.val.constraintAt occ) =
    List.ofFn (fun index : Fin (Fintype.card W.Constraint) =>
      openCSPSubstitutionConstraint source W occ
        ((Fintype.equivFin W.Constraint).symm index))
  apply List.ofFn_inj.mpr
  funext index
  exact rawOpenCSPRow_eq_checked source W occ
    ((Fintype.equivFin W.Constraint).symm index)

/-- The physical raw writer emits the checked output's exact fields. -/
theorem rawOpenCSPFieldsProgram_eq_checked
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    (rawOpenCSPFieldsProgram W).run source.val =
      (openCSPSubstitutionCheckedCode source W).val.serialise := by
  rw [rawOpenCSPFieldsProgram_run]
  simp [RawInstance.serialise,
    openCSPSubstitutionCheckedCode,
    openCSPSubstitutionRawCode,
    rawOpenCSPConstraints_eq_checked,
    openCSPSubstitutionVariableCount]

/-- Polynomial-time checked code writer for a fixed open witness. -/
noncomputable def openCSPSubstitutionQueryProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity) :
    Program
      (RawInstance.CheckedInstance (fixedTableFamily arity))
      (RawInstance.CheckedInstance L.toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily) := by
  have hpoly : PolytimeComputable
      (RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      (fun source => openCSPSubstitutionCheckedCode source W) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : RawInstance.CheckedInstance
        (fixedTableFamily arity) => source.val)
      (function := fun source =>
        openCSPSubstitutionCheckedCode source W)
      (raw := (rawOpenCSPFieldsProgram W).polytime)
    · intro _
      rfl
    · intro source
      change RawFields_nonplanarOpenCSPProgram.encode
          ((rawOpenCSPFieldsProgram W).run source.val) =
        RawFields_nonplanarOpenCSPProgram.encode
          (openCSPSubstitutionCheckedCode source W).val.serialise
      rw [rawOpenCSPFieldsProgram_eq_checked]
  exact Program.ofPolytime _ _ _ hpoly

/-- The substitution query program writes the substituted instance. -/
@[simp] theorem openCSPSubstitutionQueryProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity)) :
    (openCSPSubstitutionQueryProgram W).run source =
      openCSPSubstitutionCheckedCode source W := rfl

end SymPlGH.Problem
