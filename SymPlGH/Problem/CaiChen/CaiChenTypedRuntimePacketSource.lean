module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRuntimePacketGrammar
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorPacketPrinter
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Certified packet states and a total successor-source selector

The runtime fold carries its exactness and lower-frame invariant in a
proof-erased state. At a step with no nonterminal successor, a fixed
certified source supplies a harmless printer input. The selected source
is the actual state whenever a successor step is available.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Certified runtime packet states. -/
abbrev CertifiedRuntimePacketState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :=
  {pair : CheckedRawCSP L × OriginalMarginalPacketStack P L //
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord pair.1 pair.2}

/-- The bit encoding of certified runtime packet states. -/
noncomputable abbrev certifiedRuntimePacketStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :=
  BitEncoding.restrict
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L))
    (fun pair : CheckedRawCSP L ×
      OriginalMarginalPacketStack P L =>
      IsCertifiedSourcePaidPacketStack P L fallback operation
        defaultRecord pair.1 pair.2)

/-- The empty packet stack is a certified initial state for every
checked CSP input. -/
noncomputable def certifiedRuntimePacketInitialProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program (CheckedRawCSP L)
      (CertifiedRuntimePacketState P L fallback operation
        defaultRecord)
      (checkedRawCSPBitEncoding L)
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let pair := (Program.identity C).fanout
    (constant C Stack [])
  exact pair.certifyOutput (by
    intro input
    exact certifiedSourcePaidPacketStack_nil P L fallback
      operation defaultRecord input)

/-- The initial program builds the initial runtime state. -/
@[simp] theorem certifiedRuntimePacketInitialProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L) :
    ((certifiedRuntimePacketInitialProgram P L fallback operation
      defaultRecord).run input).val = (input, []) := rfl

/-- A physical test that the current nonempty stack has one more
nonterminal successor packet to print. -/
noncomputable def certifiedRuntimePacketReadyProgram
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
  let State := certifiedRuntimePacketStateEncoding P L fallback
    operation defaultRecord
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
  let zero : Program _ ℕ State natBitEncoding :=
    constant State natBitEncoding 0
  let positive := lessThan.comp (zero.fanout length)
  let room := lessThan.comp
    ((successor.comp length).fanout count)
  exact andBoolProgram.comp (positive.fanout room)

/-- The ready test checks that the stack of the state is nonempty and has room for another record,
    that is, its length plus two is at most the number of variables. -/
theorem certifiedRuntimePacketReadyProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) :
    (certifiedRuntimePacketReadyProgram P L fallback operation
      defaultRecord).run state =
        decide (0 < state.val.2.length ∧
          state.val.2.length + 2 ≤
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
  simp [certifiedRuntimePacketReadyProgram, hlen, hcount,
    hroom]

/-- A fixed certified source makes the typed printer callable on
every state. When the current state has room, its source is selected
byte for byte. -/
noncomputable def certifiedRuntimePacketSourceSelector
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (fixed : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    Program (CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let State := certifiedRuntimePacketStateEncoding P L fallback
    operation defaultRecord
  let state : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) _ Pair :=
    Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsCertifiedSourcePaidPacketStack P L fallback operation
          defaultRecord pair.1 pair.2)
  let fixedProgram : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) State Pair :=
    constant State Pair fixed.val.val
  let selected := (selectByBool Pair).comp
    ((certifiedRuntimePacketReadyProgram P L fallback operation
      defaultRecord).fanout (state.fanout fixedProgram))
  have hselected (source : CertifiedRuntimePacketState P L
      fallback operation defaultRecord) :
      selected.run source =
        if (certifiedRuntimePacketReadyProgram P L fallback
          operation defaultRecord).run source then source.val
        else fixed.val.val := by
    rfl
  let paid := selected.certifyOutput
    (predicate := fun pair : CheckedRawCSP L ×
      OriginalMarginalPacketStack P L =>
        IsSourcePaidOriginalMarginalPacketStack P L fallback
          operation pair.1 pair.2) (by
      intro source
      rw [hselected]
      by_cases hready :
          (certifiedRuntimePacketReadyProgram P L fallback
            operation defaultRecord).run source = true
      · simpa [hready] using source.property.sourcePaid
      · have hfalse :
          (certifiedRuntimePacketReadyProgram P L fallback
            operation defaultRecord).run source = false :=
          Bool.eq_false_iff.mpr hready
        simpa [hfalse] using fixed.val.property)
  exact paid.certifyOutput (by
    intro source
    by_cases hready :
        (certifiedRuntimePacketReadyProgram P L fallback
          operation defaultRecord).run source = true
    · have hprops :=
        (certifiedRuntimePacketReadyProgram_run P L fallback
          operation defaultRecord source)
      rw [hready] at hprops
      have hgood : 0 < source.val.2.length ∧
          source.val.2.length + 2 ≤
            source.val.1.val.variableCount := by
        exact of_decide_eq_true hprops.symm
      have heq : paid.run source = source.property.toSource := by
        apply Subtype.ext
        change selected.run source = source.val
        rw [hselected, hready]
        rfl
      rw [heq]
      exact source.property.lowerFrame hgood.1 hgood.2
    · have hfalse :
        (certifiedRuntimePacketReadyProgram P L fallback
          operation defaultRecord).run source = false :=
        Bool.eq_false_iff.mpr hready
      have heq : paid.run source = fixed.val := by
        apply Subtype.ext
        change selected.run source = fixed.val.val
        rw [hselected, hfalse]
        rfl
      rw [heq]
      exact fixed.property)

/-- The source selector returns the current packet. -/
theorem certifiedRuntimePacketSourceSelector_current
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (fixed : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
    (hpositive : 0 < state.val.2.length)
    (hroom : state.val.2.length + 2 ≤
      state.val.1.val.variableCount) :
    (certifiedRuntimePacketSourceSelector P L fallback operation
      defaultRecord fixed).run state =
      ⟨⟨state.val, state.property.sourcePaid⟩,
        state.property.lowerFrame hpositive hroom⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [certifiedRuntimePacketSourceSelector,
    certifiedRuntimePacketReadyProgram_run, hpositive, hroom]

end SymPlGH.Problem.CaiChen
