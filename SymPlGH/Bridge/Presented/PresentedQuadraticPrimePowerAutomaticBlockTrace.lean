module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockValue
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Paid trace of automatic homogeneous block values

Each nonempty automatic pivot emits one exact presented-field cyclic
or pair block value before updating the Gram and phase rows. A
physical trace step appends that value to a framed list; an empty
Gram leaves both state and trace fixed. The trace is ready for the
field-list product, while its global factorization proof
remains a semantic adapter.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_presentedQuadraticPrimePowerAutomaticBlockTrace := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerAutomaticBlockTrace := listBitEncoding N_presentedQuadraticPrimePowerAutomaticBlockTrace
abbrev NLL_presentedQuadraticPrimePowerAutomaticBlockTrace := listBitEncoding NL_presentedQuadraticPrimePowerAutomaticBlockTrace
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTrace.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerAutomaticBlockTrace
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTrace.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTrace.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerAutomaticBlockTrace (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTrace.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticBlockTrace.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- Compute the updated physical state and the value of the removed
block from the same selected pivot. -/
noncomputable def Presentation.quadraticAutomaticValuedStepProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program (List (List ℕ) × List P.K)
      ((List (List ℕ) × List P.K) × P.K)
      (State P) (prodBitEncoding (State P) (E P)) :=
  (P.quadraticAutomaticStepProgram
    p a hp ha root).fanout
      (P.quadraticAutomaticBlockValueProgram
        p a hp ha root)

/-- The valued step program performs one automatic step and records its value. -/
@[simp] theorem Presentation.quadraticAutomaticValuedStepProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K) :
    (P.quadraticAutomaticValuedStepProgram
      p a hp ha root).run state =
      ((P.quadraticAutomaticStepProgram
        p a hp ha root).run state,
       (P.quadraticAutomaticBlockValueProgram
        p a hp ha root).run state) :=
  rfl

/-- One standard-TM2 tick over a physical state plus its ordered
block-value trace. -/
noncomputable def Presentation.quadraticAutomaticBlockTraceTickProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (((List (List ℕ) × List P.K) × List P.K) × Unit)
      ((List (List ℕ) × List P.K) × List P.K)
      (prodBitEncoding (Trace P) unitBitEncoding)
      (Trace P) := by
  let input := prodBitEncoding (Trace P) unitBitEncoding
  let prior : Program _ _ input (Trace P) :=
    projectFirst (Trace P) unitBitEncoding
  let state : Program _
      (List (List ℕ) × List P.K) input (State P) :=
    (projectFirst (State P) (EL P)).comp prior
  let values : Program _ (List P.K) input (EL P) :=
    (projectSecond (State P) (EL P)).comp prior
  let gram : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerAutomaticBlockTrace :=
    (projectFirst NLL_presentedQuadraticPrimePowerAutomaticBlockTrace (EL P)).comp state
  let empty : Program _ Bool input boolBitEncoding :=
    equal.comp
      (((lengthFramedList NL_presentedQuadraticPrimePowerAutomaticBlockTrace).comp gram).fanout
        (constant input N_presentedQuadraticPrimePowerAutomaticBlockTrace 0))
  let valued : Program _
      ((List (List ℕ) × List P.K) × P.K)
      input (prodBitEncoding (State P) (E P)) :=
    (P.quadraticAutomaticValuedStepProgram
      p a hp ha root).comp state
  let nextState : Program _
      (List (List ℕ) × List P.K) input (State P) :=
    (projectFirst (State P) (E P)).comp valued
  let blockValue : Program _ P.K input (E P) :=
    (projectSecond (State P) (E P)).comp valued
  let blockSingleton : Program _ (List P.K)
      input (EL P) :=
    (singletonFramedList (E P)).comp blockValue
  let nextValues : Program _ (List P.K)
      input (EL P) :=
    (appendFramedList (E P)).comp
      (values.fanout blockSingleton)
  let next : Program _
      ((List (List ℕ) × List P.K) × List P.K)
      input (Trace P) :=
    nextState.fanout nextValues
  exact (selectByBool (Trace P)).comp
    (empty.fanout (prior.fanout next))

/-- One tick of the block trace program performs an automatic step and records the block value. -/
@[simp] theorem Presentation.quadraticAutomaticBlockTraceTickProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases values : List P.K)
    (tick : Unit) :
    (P.quadraticAutomaticBlockTraceTickProgram
      p a hp ha root).run
        (((gram, phases), values), tick) =
      if decide (gram.length = 0) then
        ((gram, phases), values)
      else
        ((P.quadraticAutomaticStepProgram
            p a hp ha root).run (gram, phases),
          values ++
            [(P.quadraticAutomaticBlockValueProgram
              p a hp ha root).run (gram, phases)]) := by
  simp only [Presentation.quadraticAutomaticBlockTraceTickProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    lengthFramedList_run, constant_run,
    equal_run, selectByBool_run,
    singletonFramedList_run, appendFramedList_run,
    P.quadraticAutomaticValuedStepProgram_run]

/-- One source row supplies one clock marker for the capped trace
fold. The unary cap bounds the complete physical state and all
printed block values, giving unconditional standard-TM2 cost. -/
noncomputable def Presentation.quadraticAutomaticBlockTraceCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (CappedTrace P) (CappedTrace P) := by
  let input : Program _ _ (CappedTrace P)
      (CappedTrace P) := Program.identity (CappedTrace P)
  let trace : Program _ _ (CappedTrace P)
      (Trace P) :=
    projectSecond unaryNatBitEncoding (Trace P)
  let state : Program _ _ (CappedTrace P)
      (State P) :=
    (projectFirst (State P) (EL P)).comp trace
  let gram : Program _ (List (List ℕ))
      (CappedTrace P) NLL_presentedQuadraticPrimePowerAutomaticBlockTrace :=
    (projectFirst NLL_presentedQuadraticPrimePowerAutomaticBlockTrace (EL P)).comp state
  let markers : Program _ (List Unit)
      (CappedTrace P) (listBitEncoding unitBitEncoding) :=
    primePowerGramRowMarkersProgram.comp gram
  exact (cappedThreadFold (Trace P) unitBitEncoding
    (P.quadraticAutomaticBlockTraceTickProgram
      p a hp ha root)
    (([], []), [])).comp (input.fanout markers)

/-- The capped block trace fold iterates the valued steps within the cap. -/
@[simp] theorem Presentation.quadraticAutomaticBlockTraceCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (cap : ℕ) (gram : List (List ℕ))
    (phases values : List P.K) :
    (P.quadraticAutomaticBlockTraceCappedFoldProgram
      p a hp ha root).run
        (cap, ((gram, phases), values)) =
      (cappedThreadFold (Trace P) unitBitEncoding
        (P.quadraticAutomaticBlockTraceTickProgram
          p a hp ha root)
        (([], []), [])).run
        ((cap, ((gram, phases), values)),
          gram.map fun _ => ()) := by
  simp only [Presentation.quadraticAutomaticBlockTraceCappedFoldProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    primePowerGramRowMarkersProgram_run]
  rfl

/-- Each physical tick appends at most one block value. -/
theorem Presentation.quadraticAutomaticBlockTraceTickProgram_values_length_le
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) (tick : Unit) :
    ((P.quadraticAutomaticBlockTraceTickProgram
      p a hp ha root).run ((state, values), tick)).2.length ≤
      values.length + 1 := by
  rcases state with ⟨gram, phases⟩
  rw [P.quadraticAutomaticBlockTraceTickProgram_run]
  split_ifs <;> simp

end SymPlGH.Statement
