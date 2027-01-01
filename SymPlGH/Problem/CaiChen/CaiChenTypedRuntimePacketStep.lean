module

public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketAppend

/-!
# Total step on certified packet states

The step prints the root on an empty state with room, appends a
certified successor packet on a nonempty state with room, and keeps
the state otherwise. A fixed certified source totalizes the printer
input; all certificates are erased from the encoded state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Costed test for a next nonterminal packet. -/
noncomputable def certifiedRuntimePacketRoomProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program (CertifiedRuntimePacketState P L fallback operation
      defaultRecord) Bool
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord) boolBitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let state : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) _ Pair :=
    Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsCertifiedSourcePaidPacketStack P L fallback operation
          defaultRecord pair.1 pair.2)
  let checked := (projectFirst C Stack).comp state
  let stack := (projectSecond C Stack).comp state
  let raw := (Program.eraseSubtype
    RawInstance.complexityBitEncoding
      (fun code => code.WellFormed L.toIndexedArityFamily)).comp
        checked
  let count := (lengthFramedList unitBitEncoding).comp
    (RawInstance.variableMarkersProgram.comp raw)
  let length := (lengthFramedList
    (originalMarginalPacketRecordEncoding P L)).comp stack
  exact lessThan.comp ((successor.comp length).fanout count)

/-- The room test checks that the state has room for another record. -/
theorem certifiedRuntimePacketRoomProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) :
    (certifiedRuntimePacketRoomProgram P L fallback operation
      defaultRecord).run state =
        decide (state.val.2.length + 2 ≤
          state.val.1.val.variableCount) := by
  have hroom : state.val.2.length + 1 <
      state.val.1.val.variableCount ↔
      state.val.2.length + 2 ≤
        state.val.1.val.variableCount := by omega
  have hlen :
      ((lengthFramedList
        (originalMarginalPacketRecordEncoding P L)).comp
          ((projectSecond (checkedRawCSPBitEncoding L)
            (originalMarginalPacketStackEncoding P L)).comp
              (Program.eraseSubtype
                (prodBitEncoding (checkedRawCSPBitEncoding L)
                  (originalMarginalPacketStackEncoding P L))
                (fun pair : CheckedRawCSP L ×
                  OriginalMarginalPacketStack P L =>
                  IsCertifiedSourcePaidPacketStack P L fallback
                    operation defaultRecord pair.1 pair.2)))).run
                      state = state.val.2.length := rfl
  have hcount :
      (((Program.eraseSubtype RawInstance.complexityBitEncoding
          (fun code => code.WellFormed
            L.toIndexedArityFamily)).comp
            ((projectFirst (checkedRawCSPBitEncoding L)
              (originalMarginalPacketStackEncoding P L)).comp
                (Program.eraseSubtype
                  (prodBitEncoding (checkedRawCSPBitEncoding L)
                    (originalMarginalPacketStackEncoding P L))
                  (fun pair : CheckedRawCSP L ×
                    OriginalMarginalPacketStack P L =>
                    IsCertifiedSourcePaidPacketStack P L fallback
                      operation defaultRecord pair.1 pair.2)))).run
                        state).variableCount =
          state.val.1.val.variableCount := rfl
  simp [certifiedRuntimePacketRoomProgram, hlen, hcount, hroom]

/-- Costed empty-stack test. -/
noncomputable def certifiedRuntimePacketEmptyProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program (CertifiedRuntimePacketState P L fallback operation
      defaultRecord) Bool
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord) boolBitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let state : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) _ Pair :=
    Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsCertifiedSourcePaidPacketStack P L fallback operation
          defaultRecord pair.1 pair.2)
  let stack := (projectSecond C Stack).comp state
  let length := (lengthFramedList
    (originalMarginalPacketRecordEncoding P L)).comp stack
  let one : Program _ ℕ _ natBitEncoding :=
    constant (certifiedRuntimePacketStateEncoding P L fallback
      operation defaultRecord) natBitEncoding 1
  exact lessThan.comp (length.fanout one)

/-- The empty test checks that the state is empty. -/
theorem certifiedRuntimePacketEmptyProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) :
    (certifiedRuntimePacketEmptyProgram P L fallback operation
      defaultRecord).run state =
        decide (state.val.2.length = 0) := by
  have hlen :
      ((lengthFramedList
        (originalMarginalPacketRecordEncoding P L)).comp
          ((projectSecond (checkedRawCSPBitEncoding L)
            (originalMarginalPacketStackEncoding P L)).comp
              (Program.eraseSubtype
                (prodBitEncoding (checkedRawCSPBitEncoding L)
                  (originalMarginalPacketStackEncoding P L))
                (fun pair : CheckedRawCSP L ×
                  OriginalMarginalPacketStack P L =>
                  IsCertifiedSourcePaidPacketStack P L fallback
                    operation defaultRecord pair.1 pair.2)))).run
                      state = state.val.2.length := rfl
  simp [certifiedRuntimePacketEmptyProgram, hlen]

/-- A fixed certified root, append and fallback source. -/
structure TypedRuntimePacketGrammar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) where
  root : Program (CheckedRawCSP L)
    (OriginalMarginalPacketStack P L)
    (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)
  root_certified : ∀ input : CheckedRawCSP L,
    2 ≤ input.val.variableCount →
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input (root.run input) ∧
    (root.run input).length = 1
  append : TypedRuntimePacketAppendClient P L fallback
    operation defaultRecord
  fixedSource : CertifiedSourcePaidSuccessorSource P L fallback
    operation defaultRecord

/-- Total costed step on the proof-erased certified state. -/
noncomputable def TypedRuntimePacketGrammar.stepProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program (CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
      (CertifiedRuntimePacketState P L fallback operation
        defaultRecord)
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord)
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord) := by
  let State := certifiedRuntimePacketStateEncoding P L fallback
    operation defaultRecord
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let source : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) State Pair :=
    Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsCertifiedSourcePaidPacketStack P L fallback operation
          defaultRecord pair.1 pair.2)
  let checked := (projectFirst C Stack).comp source
  let oldStack := (projectSecond C Stack).comp source
  let root := grammar.root.comp checked
  let selectedSource := certifiedRuntimePacketSourceSelector P L
    fallback operation defaultRecord grammar.fixedSource
  let appended := grammar.append.appendProgram.comp selectedSource
  let candidate := (selectByBool Stack).comp
    ((certifiedRuntimePacketEmptyProgram P L fallback operation
      defaultRecord).fanout (root.fanout appended))
  let selected := (selectByBool Stack).comp
    ((certifiedRuntimePacketRoomProgram P L fallback operation
      defaultRecord).fanout (candidate.fanout oldStack))
  let pair := checked.fanout selected
  have hpair (state : CertifiedRuntimePacketState P L fallback
      operation defaultRecord) :
      pair.run state =
        (state.val.1,
          if (certifiedRuntimePacketRoomProgram P L fallback
              operation defaultRecord).run state then
            if (certifiedRuntimePacketEmptyProgram P L fallback
                operation defaultRecord).run state then
              grammar.root.run state.val.1
            else grammar.append.appendProgram.run
              ((certifiedRuntimePacketSourceSelector P L fallback
                operation defaultRecord grammar.fixedSource).run
                  state)
          else state.val.2) := by
    rfl
  exact pair.certifyOutput (by
    intro state
    rw [hpair]
    rw [certifiedRuntimePacketRoomProgram_run,
      certifiedRuntimePacketEmptyProgram_run]
    by_cases hroom : state.val.2.length + 2 ≤
        state.val.1.val.variableCount
    · simp only [hroom, decide_true, ↓reduceIte]
      by_cases hempty : state.val.2.length = 0
      · simp only [hempty, decide_true, ↓reduceIte]
        exact (grammar.root_certified state.val.1 (by omega)).1
      · have hpositive : 0 < state.val.2.length := by omega
        simp only [hempty, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        have hsource := certifiedRuntimePacketSourceSelector_current
          P L fallback operation defaultRecord grammar.fixedSource
          state hpositive hroom
        rw [hsource]
        exact (grammar.append.append_certified
          ⟨⟨state.val, state.property.sourcePaid⟩,
            state.property.lowerFrame hpositive hroom⟩
          hroom).1
    · simp [hroom, state.property])

/-- A grammar step appends a record when there is room. -/
@[simp] theorem TypedRuntimePacketGrammar.stepProgram_run_val
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) :
    (grammar.stepProgram.run state).val =
      (state.val.1,
        if (certifiedRuntimePacketRoomProgram P L fallback
            operation defaultRecord).run state then
          if (certifiedRuntimePacketEmptyProgram P L fallback
              operation defaultRecord).run state then
            grammar.root.run state.val.1
          else grammar.append.appendProgram.run
            ((certifiedRuntimePacketSourceSelector P L fallback
              operation defaultRecord grammar.fixedSource).run
                state)
        else state.val.2) := by
  rfl

/-- With room left, a grammar step keeps the input and lengthens the stack by one record. -/
theorem TypedRuntimePacketGrammar.stepProgram_of_room
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
    (hroom : state.val.2.length + 2 ≤
      state.val.1.val.variableCount) :
    (grammar.stepProgram.run state).val.1 = state.val.1 ∧
    (grammar.stepProgram.run state).val.2.length =
      state.val.2.length + 1 := by
  rw [grammar.stepProgram_run_val]
  rw [certifiedRuntimePacketRoomProgram_run]
  simp only [hroom, decide_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  by_cases hempty : state.val.2.length = 0
  · rw [certifiedRuntimePacketEmptyProgram_run]
    simp only [hempty, decide_true, ↓reduceIte]
    have hroot := (grammar.root_certified state.val.1
      (by omega)).2
    omega
  · have hpositive : 0 < state.val.2.length := by omega
    rw [certifiedRuntimePacketEmptyProgram_run]
    simp only [hempty, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    rw [certifiedRuntimePacketSourceSelector_current
      P L fallback operation defaultRecord grammar.fixedSource
        state hpositive hroom]
    exact (grammar.append.append_certified
      ⟨⟨state.val, state.property.sourcePaid⟩,
        state.property.lowerFrame hpositive hroom⟩
      hroom).2

end SymPlGH.Problem.CaiChen
