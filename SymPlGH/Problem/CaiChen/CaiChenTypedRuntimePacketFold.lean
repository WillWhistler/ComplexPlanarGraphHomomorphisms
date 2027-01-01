module

public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketStep
public import SymPlGH.Problem.CaiChen.CaiChenSelfGeneratingPacketStackSource
public import SymPlGH.Problem.CaiChen.CaiChenConditionalFinalStack

/-!
# Certified runtime packet fold

The ordinary fold carries an exact, source-paid packet certificate in
its proof-erased state. The capped physical host then has a fixed
source-relative size allowance for every useful prefix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Feed a unit marker to the fixed certified packet step. -/
noncomputable def TypedRuntimePacketGrammar.unitStepProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program
      (CertifiedRuntimePacketState P L fallback operation
        defaultRecord × Unit)
      (CertifiedRuntimePacketState P L fallback operation
        defaultRecord)
      (prodBitEncoding
        (certifiedRuntimePacketStateEncoding P L fallback
          operation defaultRecord) unitBitEncoding)
      (certifiedRuntimePacketStateEncoding P L fallback operation
        defaultRecord) :=
  grammar.stepProgram.comp
    (projectFirst (certifiedRuntimePacketStateEncoding P L
      fallback operation defaultRecord) unitBitEncoding)

/-- A marker step performs one grammar step. -/
@[simp] theorem TypedRuntimePacketGrammar.unitStepProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) (marker : Unit) :
    grammar.unitStepProgram.run (state, marker) =
      grammar.stepProgram.run state := rfl

/-- Every useful ordinary prefix retains the input and grows by
exactly its number of markers. -/
theorem TypedRuntimePacketGrammar.fold_invariant
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L)
    (initial : CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
    (hinput : initial.val.1 = input)
    (markers : List Unit)
    (hroom : initial.val.2.length + markers.length + 1 ≤
      input.val.variableCount) :
    let output :=
      (foldWords grammar.unitStepProgram.run
        (initial, markers))
    output.val.1 = input ∧
    output.val.2.length =
      initial.val.2.length + markers.length := by
  induction markers generalizing initial with
  | nil =>
      exact ⟨hinput, by simp⟩
  | cons marker rest ih =>
      cases marker
      have hstepRoom : initial.val.2.length + 2 ≤
          initial.val.1.val.variableCount := by
        rw [hinput]
        simp only [List.length_cons] at hroom
        omega
      have hstep := grammar.stepProgram_of_room initial hstepRoom
      have hnextInput :
          (grammar.stepProgram.run initial).val.1 = input :=
        hstep.1.trans hinput
      have htailRoom :
          (grammar.stepProgram.run initial).val.2.length +
            rest.length + 1 ≤ input.val.variableCount := by
        rw [hstep.2]
        simp only [List.length_cons] at hroom
        omega
      have htail := ih (grammar.stepProgram.run initial)
        hnextInput htailRoom
      simpa only [foldWords, List.foldl_cons,
        grammar.unitStepProgram_run, List.length_cons,
        hstep.2, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using htail

/-- Every certified state fits a budget paid by its original
checked CSP. The proof component contributes no encoded bits. -/
theorem certifiedRuntimePacketState_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (state : CertifiedRuntimePacketState P L fallback operation
      defaultRecord) :
    (certifiedRuntimePacketStateEncoding P L fallback operation
      defaultRecord).size state ≤
      selfGeneratingPacketStackStateBudget P L
        ((checkedRawCSPBitEncoding L).size state.val.1) := by
  have hstack := originalMarginalPacketStack_size_le_source
    P L state.val.1 state.val.2
    state.property.sourcePaid.2.1
    state.property.sourcePaid.2.2
  change (prodBitEncoding (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)).size state.val ≤
      selfGeneratingPacketStackStateBudget P L
        ((checkedRawCSPBitEncoding L).size state.val.1)
  rw [prodBitEncoding_size]
  exact Nat.add_le_add_left hstack _

/-- Source size controls every certified ordinary fold prefix. -/
theorem TypedRuntimePacketGrammar.fold_prefix_size
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L)
    (initial : CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
    (hinput : initial.val.1 = input)
    (markers : List Unit)
    (hroom : initial.val.2.length + markers.length + 1 ≤
      input.val.variableCount) :
    ∀ consumed remaining,
      markers = consumed ++ remaining →
      (certifiedRuntimePacketStateEncoding P L fallback
        operation defaultRecord).size
        (stateAfter grammar.unitStepProgram.run initial
          consumed) ≤
        selfGeneratingPacketStackStateBudget P L
          ((checkedRawCSPBitEncoding L).size input) := by
  intro consumed remaining hsplit
  have hconsumed : initial.val.2.length + consumed.length + 1 ≤
      input.val.variableCount := by
    rw [hsplit] at hroom
    simp only [List.length_append] at hroom
    omega
  have hfold := grammar.fold_invariant input initial hinput
    consumed hconsumed
  have hsize := certifiedRuntimePacketState_size_le_source
    P L fallback operation defaultRecord
    (stateAfter grammar.unitStepProgram.run initial consumed)
  rw [← foldWords_eq_stateAfter] at hsize
  rw [hfold.1] at hsize
  exact hsize

/-- A fixed physical host for certified packet steps. The cap
resets oversized intermediate states on arbitrary inputs. -/
noncomputable def TypedRuntimePacketGrammar.resetState
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    CertifiedRuntimePacketState P L fallback operation
      defaultRecord :=
  ⟨grammar.fixedSource.val.val,
    ⟨grammar.fixedSource.val.property,
      fun _ _ => grammar.fixedSource.property⟩⟩

/-- The capped fold of the packet append client. -/
noncomputable def TypedRuntimePacketGrammar.cappedFoldProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program
      ((ℕ × CertifiedRuntimePacketState P L fallback operation
        defaultRecord) × List Unit)
      (ℕ × CertifiedRuntimePacketState P L fallback operation
        defaultRecord)
      (inputEncoding
        (cappedThreadStateEncoding
          (certifiedRuntimePacketStateEncoding P L fallback
            operation defaultRecord)) unitBitEncoding)
      (cappedThreadStateEncoding
        (certifiedRuntimePacketStateEncoding P L fallback
          operation defaultRecord)) :=
  cappedThreadFold
    (certifiedRuntimePacketStateEncoding P L fallback operation
      defaultRecord) unitBitEncoding grammar.unitStepProgram
    grammar.resetState

/-- Source paid prefixes never trigger the cap's reset branch. -/
theorem TypedRuntimePacketGrammar.cappedFold_exact
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L)
    (initial : CertifiedRuntimePacketState P L fallback operation
      defaultRecord)
    (hinput : initial.val.1 = input)
    (markers : List Unit)
    (hroom : initial.val.2.length + markers.length + 1 ≤
      input.val.variableCount)
    (cap : ℕ)
    (hcap : selfGeneratingPacketStackStateBudget P L
      ((checkedRawCSPBitEncoding L).size input) ≤ cap) :
    grammar.cappedFoldProgram.run ((cap, initial), markers) =
      (cap, foldWords grammar.unitStepProgram.run
        (initial, markers)) := by
  apply cappedThreadFold_run_of_prefixBound
  intro consumed remaining hsplit
  exact (grammar.fold_prefix_size input initial hinput markers
    hroom consumed remaining hsplit).trans hcap

/-- Public source-capped construction of a certified packet state
at a requested nonterminal level. The input carries no packet
stack or certificate. -/
noncomputable def TypedRuntimePacketGrammar.sourceProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program (CheckedRawCSP L × ℕ)
      (CertifiedRuntimePacketState P L fallback operation
        defaultRecord)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (certifiedRuntimePacketStateEncoding P L fallback
        operation defaultRecord) := by
  let CSP := checkedRawCSPBitEncoding L
  let Level := natBitEncoding
  let State := certifiedRuntimePacketStateEncoding P L fallback
    operation defaultRecord
  let In := prodBitEncoding CSP Level
  let input : Program _ (CheckedRawCSP L) In CSP :=
    projectFirst CSP Level
  let level : Program _ ℕ In Level :=
    projectSecond CSP Level
  let initial :=
    (certifiedRuntimePacketInitialProgram P L fallback
      operation defaultRecord).comp input
  let cap : Program _ ℕ In unaryNatBitEncoding :=
    (physicalMonomialBudget CSP
      (finalPacketCapConstant P L)
      (finalPacketCapExponent P L)).comp input
  let unit : Program _ Unit In unitBitEncoding :=
    constant In unitBitEncoding ()
  let markers :=
    (boundedReplicateValue unitBitEncoding).comp
      (unit.fanout (level.fanout cap))
  let capped := grammar.cappedFoldProgram.comp
    ((cap.fanout initial).fanout markers)
  exact (projectSecond unaryNatBitEncoding State).comp capped

/-- The source program runs the capped fold. -/
@[simp] theorem TypedRuntimePacketGrammar.sourceProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L) (level : ℕ) :
    grammar.sourceProgram.run (input, level) =
      (grammar.cappedFoldProgram.run
        ((finalPacketCapConstant P L *
          ((checkedRawCSPBitEncoding L).size input + 1) ^
            finalPacketCapExponent P L,
          (certifiedRuntimePacketInitialProgram P L fallback
            operation defaultRecord).run input),
          List.replicate
            (min level (finalPacketCapConstant P L *
              ((checkedRawCSPBitEncoding L).size input + 1) ^
                finalPacketCapExponent P L)) ())).2 := by
  change (grammar.cappedFoldProgram.run
    (((physicalMonomialBudget (checkedRawCSPBitEncoding L)
      (finalPacketCapConstant P L)
      (finalPacketCapExponent P L)).run input,
        (certifiedRuntimePacketInitialProgram P L fallback
          operation defaultRecord).run input),
      (boundedReplicateValue unitBitEncoding).run
        ((), (level,
          (physicalMonomialBudget (checkedRawCSPBitEncoding L)
            (finalPacketCapConstant P L)
            (finalPacketCapExponent P L)).run input)))).2 = _
  rw [physicalMonomialBudget_run,
    boundedReplicateValue_run]

/-- The public program constructs precisely the requested useful
prefix, including its proof-erased certification. -/
theorem TypedRuntimePacketGrammar.sourceProgram_invariant
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L) (level : ℕ)
    (hlevel : level + 1 ≤ input.val.variableCount) :
    (grammar.sourceProgram.run (input, level)).val.1 = input ∧
    (grammar.sourceProgram.run (input, level)).val.2.length =
      level := by
  let sourceBits := (checkedRawCSPBitEncoding L).size input
  let cap := finalPacketCapConstant P L *
    (sourceBits + 1) ^ finalPacketCapExponent P L
  have hvars : input.val.variableCount ≤ sourceBits := by
    exact input.val.variableCount_le_complexityBitEncoding_size
  have hcap : selfGeneratingPacketStackStateBudget P L
      sourceBits ≤ cap := finalPacketCap_majorant P L sourceBits
  have hmarker : level ≤ cap := by
    have hsize : sourceBits ≤
        selfGeneratingPacketStackStateBudget P L
          sourceBits := by
      unfold selfGeneratingPacketStackStateBudget
      omega
    omega
  have hmarkerEq : min level cap = level :=
    Nat.min_eq_left hmarker
  rw [grammar.sourceProgram_run]
  rw [hmarkerEq]
  rw [grammar.cappedFold_exact input
    ((certifiedRuntimePacketInitialProgram P L fallback
      operation defaultRecord).run input)
    (by simp)
    (List.replicate level ())
    (by simpa using hlevel)
    cap hcap]
  have hfold := grammar.fold_invariant input
    ((certifiedRuntimePacketInitialProgram P L fallback
      operation defaultRecord).run input)
    (by simp) (List.replicate level ())
    (by simpa using hlevel)
  simpa using hfold

end SymPlGH.Problem.CaiChen
