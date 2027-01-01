module

public import SymPlGH.Complexity.TM2.Composition
public import SymPlGH.Complexity.TM2.Run

/-!
# A tagged TM2 router with a halt-only unsupported continuation

An input starts with a constructor bit. The left tag enters a supplied
source machine on the unchanged payload. The right tag transfers its payload
to the output stack and halts. The latter route contains no instruction of
the source machine. A private Boolean stack handles the transfer when the
source machine's input and output stacks differ.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2TaggedSkipFalse

open Turing
open SymPlGH.Complexity.TM2Run

/-- The phases of the tagged router. -/
inductive Phase
  | entry
  | reverse
  | forward
  | pushPrivate (bit : Bool)
  | pushOutput (bit : Bool)
  deriving DecidableEq, Fintype

/-- The source stacks plus one private reversal stack. -/
abbrev Stack (base : Turing.FinTM2) := base.K ⊕ Unit

/-- The private stack stores public Boolean bits. -/
abbrev Alphabet (base : Turing.FinTM2) : Stack base → Type
  | .inl stack => base.Γ stack
  | .inr _ => Bool

/-- The optional bit is used only inside one router statement. -/
abbrev State (base : Turing.FinTM2) :=
  base.σ × Option Bool

/-- Original source labels remain disjoint from the finite router phases. -/
abbrev Label (base : Turing.FinTM2) :=
  base.Λ ⊕ Phase

/-- Lift a statement of the base machine to the router. -/
def liftStmt (base : Turing.FinTM2) :
    Turing.TM2.Stmt base.Γ base.Λ base.σ →
      Turing.TM2.Stmt (Alphabet base)
        (Label base) (State base)
  | .push stack value next =>
      .push (.inl stack) (fun state => value state.1)
        (liftStmt base next)
  | .peek stack update next =>
      .peek (.inl stack)
        (fun state value => (update state.1 value, state.2))
        (liftStmt base next)
  | .pop stack update next =>
      .pop (.inl stack)
        (fun state value => (update state.1 value, state.2))
        (liftStmt base next)
  | .load update next =>
      .load (fun state => (update state.1, state.2))
        (liftStmt base next)
  | .branch test yes no =>
      .branch (fun state => test state.1)
        (liftStmt base yes) (liftStmt base no)
  | .goto next =>
      .goto fun state => .inl (next state.1)
  | .halt => .halt

/-- The actual shared-layout router. An unsupported packet never enters
the `.inl` label namespace of the supported source machine. -/
abbrev machine
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool) :
    Turing.FinTM2 := by
  letI : DecidableEq base.K := base.kDecidableEq
  letI : Fintype base.K := base.kFin
  letI : Fintype base.Λ := base.ΛFin
  letI : Fintype base.σ := base.σFin
  exact
    { K := Stack base
      k₀ := .inl base.k₀
      k₁ := .inl base.k₁
      Γ := Alphabet base
      Λ := Label base
      main := .inr .entry
      σ := State base
      initialState := (base.initialState, none)
      m := fun
        | .inl label => liftStmt base (base.m label)
        | .inr .entry =>
            .pop (.inl base.k₀)
              (fun state value =>
                (state.1, value.map inputAlphabet))
              (.branch (fun state => state.2 == some false)
                (.load (fun state => (state.1, none))
                  (.goto fun _ => .inl base.main))
                (.load (fun state => (state.1, none))
                  (.goto fun _ => .inr .reverse)))
        | .inr .reverse =>
            .pop (.inl base.k₀)
              (fun state value =>
                (state.1, value.map inputAlphabet))
              (.goto fun state =>
                match state.2 with
                | none => .inr .forward
                | some bit => .inr (.pushPrivate bit))
        | .inr .forward =>
            .pop (.inr ())
              (fun state value => (state.1, value))
              (.branch (fun state => state.2.isSome)
                (.goto fun state =>
                  .inr (.pushOutput
                    (state.2.getD false)))
                (.load (fun _ =>
                  (base.initialState, none)) .halt))
        | .inr (.pushPrivate bit) =>
            .push (.inr ()) (fun _ => bit)
              (.load (fun state => (state.1, none))
                (.goto fun _ => .inr .reverse))
        | .inr (.pushOutput bit) =>
            .push (.inl base.k₁)
              (fun _ => outputAlphabet.invFun bit)
              (.load (fun state => (state.1, none))
                (.goto fun _ => .inr .forward))
      Γk₀Fin := base.Γk₀Fin }

/-- During the reverse scan only the source input and the private stack
contain bits. -/
def reverseStacks
    (base : Turing.FinTM2)
    (input : List (base.Γ base.k₀))
    (stored : List Bool) :
    ∀ stack : Stack base, List (Alphabet base stack)
  | .inl stack =>
      @dite (List (base.Γ stack))
        (stack = base.k₀)
        (base.kDecidableEq stack base.k₀)
        (fun h => by rw [h]; exact input)
        (fun _ => [])
  | .inr _ => stored

/-- During the forward scan only the private stack and source output
contain bits. -/
def forwardStacks
    (base : Turing.FinTM2)
    (stored : List Bool)
    (output : List (base.Γ base.k₁)) :
    ∀ stack : Stack base, List (Alphabet base stack)
  | .inl stack =>
      @dite (List (base.Γ stack))
        (stack = base.k₁)
        (base.kDecidableEq stack base.k₁)
        (fun h => by rw [h]; exact output)
        (fun _ => [])
  | .inr _ => stored

private theorem empty_slot
    (base : Turing.FinTM2)
    (key stack : base.K) :
    (@dite (List (base.Γ stack))
      (stack = key) (base.kDecidableEq stack key)
      (fun h => by rw [h]; exact ([] : List (base.Γ key)))
      (fun _ => [])) = [] := by
  by_cases h : stack = key
  · subst stack
    simp
  · simp [h]

/-- Initial source machine stacks embedded into the router layout. -/
def liftSourceStacks
    (base : Turing.FinTM2)
    (contents : ∀ stack, List (base.Γ stack)) :
    ∀ stack : Stack base, List (Alphabet base stack)
  | .inl stack => contents stack
  | .inr _ => []

/-- An ordinary source configuration at a router source label. -/
def liftSourceCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (cfg : base.Cfg) :
    (machine base inputAlphabet outputAlphabet).Cfg := by
  exact { l := cfg.l.map Sum.inl
          var := (cfg.var, none)
          stk := liftSourceStacks base cfg.stk }

private theorem liftSourceStacks_update
    (base : Turing.FinTM2)
    (contents : ∀ stack, List (base.Γ stack))
    (stack : base.K)
    (replacement : List (base.Γ stack)) :
    Function.update (liftSourceStacks base contents)
      (.inl stack) replacement =
    liftSourceStacks base
      (Function.update contents stack replacement) := by
  funext target
  cases target with
  | inl target =>
      by_cases h : target = stack
      · subst target
        simp [liftSourceStacks]
      · simp [liftSourceStacks, h]
  | inr _ =>
      simp [liftSourceStacks]

/-- Source statements commute with the shared-layout embedding. -/
theorem stepAux_liftStmt
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (stmt : Turing.TM2.Stmt base.Γ base.Λ base.σ)
    (state : base.σ)
    (contents : ∀ stack, List (base.Γ stack)) :
    Turing.TM2.stepAux (liftStmt base stmt)
      (state, none) (liftSourceStacks base contents) =
    liftSourceCfg base inputAlphabet outputAlphabet
      (Turing.TM2.stepAux stmt state contents) := by
  induction stmt generalizing state contents with
  | push stack value next ih =>
      simpa [liftStmt, Turing.TM2.stepAux,
        liftSourceStacks_update, liftSourceStacks]
        using ih state
          (Function.update contents stack
            (value state :: contents stack))
  | peek stack update next ih =>
      simpa [liftStmt, Turing.TM2.stepAux,
        liftSourceStacks]
        using ih (update state (contents stack).head?)
          contents
  | pop stack update next ih =>
      simpa [liftStmt, Turing.TM2.stepAux,
        liftSourceStacks_update,
        liftSourceStacks]
        using ih (update state (contents stack).head?)
          (Function.update contents stack
            (contents stack).tail)
  | load update next ih =>
      simpa [liftStmt, Turing.TM2.stepAux]
        using ih (update state) contents
  | branch test yes no ihYes ihNo =>
      cases h : test state <;>
        simp [liftStmt, Turing.TM2.stepAux,
          h, ihYes, ihNo] <;> rfl
  | goto next =>
      rfl
  | halt =>
      rfl

/-- A successful source step uses one router step and no private phase. -/
theorem step_liftSourceCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    {start finish : base.Cfg}
    (hstep : base.step start = some finish) :
    (machine base inputAlphabet outputAlphabet).step
      (liftSourceCfg base inputAlphabet outputAlphabet
        start) =
    some (liftSourceCfg base inputAlphabet
      outputAlphabet finish) := by
  cases start with
  | mk label state contents =>
      cases label with
      | none =>
          simp [Turing.FinTM2.step, Turing.TM2.step]
            at hstep
      | some label =>
          have hfinish :
              finish = Turing.TM2.stepAux
                (base.m label) state contents := by
            change some (Turing.TM2.stepAux
              (base.m label) state contents) =
                some finish at hstep
            exact (Option.some.inj hstep).symm
          subst finish
          change some (Turing.TM2.stepAux
              (liftStmt base (base.m label))
              (state, none)
              (liftSourceStacks base contents)) =
            some (liftSourceCfg base inputAlphabet
              outputAlphabet
              (Turing.TM2.stepAux
                (base.m label) state contents))
          exact congrArg some
            (stepAux_liftStmt base inputAlphabet
              outputAlphabet (base.m label)
              state contents)

/-- The lifted halting configuration of the source machine is the halting configuration of the
    router. -/
@[simp] theorem liftSourceCfg_haltList
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (output : List (base.Γ base.k₁)) :
    liftSourceCfg base inputAlphabet outputAlphabet
      (Turing.haltList base output) =
    Turing.haltList
      (machine base inputAlphabet outputAlphabet)
      output := by
  unfold liftSourceCfg Turing.haltList
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₁
      · subst stack
        simp [liftSourceStacks]
      · simp [liftSourceStacks, h]
  | inr _ =>
      simp [liftSourceStacks]

/-- The left constructor removes its tag and enters the source machine
without changing the payload. -/
theorem entry_left_step
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀)) :
    (machine base inputAlphabet outputAlphabet).step
      (Turing.initList
        (machine base inputAlphabet outputAlphabet)
        (inputAlphabet.invFun false :: input)) =
      some (liftSourceCfg base inputAlphabet
        outputAlphabet (Turing.initList base input)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, Turing.initList,
    liftSourceCfg]
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₀
      · subst stack
        simp [liftSourceStacks]
      · simp [liftSourceStacks, h]
  | inr _ =>
      simp [liftSourceStacks]

/-- A supported source run retains its source time bound after the one
tag-removal step. The false transfer phase is absent from this trace. -/
def left_evalsInTime
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀))
    (output : List (base.Γ base.k₁))
    (time : ℕ)
    (run : StateTransition.EvalsToInTime
      base.step (Turing.initList base input)
      (some (Turing.haltList base output)) time) :
    StateTransition.EvalsToInTime
      (machine base inputAlphabet outputAlphabet).step
      (Turing.initList
        (machine base inputAlphabet outputAlphabet)
        (inputAlphabet.invFun false :: input))
      (some (Turing.haltList
        (machine base inputAlphabet outputAlphabet)
        output))
      (time + 1) := by
  have entry := evalsToInTimeOne
    (machine base inputAlphabet outputAlphabet).step
    (entry_left_step base inputAlphabet
      outputAlphabet input)
  have source :=
    SymPlGH.Complexity.TM2Composition.transportEvalsToInTime
      base.step
      (machine base inputAlphabet outputAlphabet).step
      (liftSourceCfg base inputAlphabet outputAlphabet)
      (step_liftSourceCfg base inputAlphabet
        outputAlphabet) run
  simpa only [liftSourceCfg_haltList] using
    StateTransition.EvalsToInTime.trans
      (machine base inputAlphabet outputAlphabet).step
      1 time
      (Turing.initList
        (machine base inputAlphabet outputAlphabet)
        (inputAlphabet.invFun false :: input))
      (liftSourceCfg base inputAlphabet
        outputAlphabet (Turing.initList base input))
      (some (liftSourceCfg base inputAlphabet
        outputAlphabet
        (Turing.haltList base output)))
      entry source

/-- A reverse-scan configuration of the false path. -/
def reverseCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀))
    (stored : List Bool) :
    (machine base inputAlphabet outputAlphabet).Cfg :=
  { l := some (.inr .reverse)
    var := (base.initialState, none)
    stk := reverseStacks base input stored }

/-- A forward-scan configuration of the false path. -/
def forwardCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (stored : List Bool)
    (output : List (base.Γ base.k₁)) :
    (machine base inputAlphabet outputAlphabet).Cfg :=
  { l := some (.inr .forward)
    var := (base.initialState, none)
    stk := forwardStacks base stored output }

/-- The right constructor enters the private transfer phase. It does
not execute any source-machine label. -/
theorem entry_right_step
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀)) :
    (machine base inputAlphabet outputAlphabet).step
      (Turing.initList
        (machine base inputAlphabet outputAlphabet)
        (inputAlphabet.invFun true :: input)) =
      some (reverseCfg base inputAlphabet
        outputAlphabet input []) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, Turing.initList,
    reverseCfg]
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₀
      · subst stack
        simp [reverseStacks]
      · simp [reverseStacks, h]
  | inr _ =>
      simp [reverseStacks]

/-- The false path has popped one input symbol and is about to push its
public bit on the private stack. -/
def reversePushCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀))
    (stored : List Bool)
    (bit : Bool) :
    (machine base inputAlphabet outputAlphabet).Cfg :=
  { l := some (.inr (.pushPrivate bit))
    var := (base.initialState, some bit)
    stk := reverseStacks base input stored }

/-- The false path has popped one private symbol and is about to push
the corresponding source output symbol. -/
def forwardPushCfg
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (stored : List Bool)
    (output : List (base.Γ base.k₁))
    (bit : Bool) :
    (machine base inputAlphabet outputAlphabet).Cfg :=
  { l := some (.inr (.pushOutput bit))
    var := (base.initialState, some bit)
    stk := forwardStacks base stored output }

/-- The transfer moves one payload symbol, read as a bit, to the stored word. -/
theorem step_reverse_cons
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (head : base.Γ base.k₀)
    (remaining : List (base.Γ base.k₀))
    (stored : List Bool) :
    (machine base inputAlphabet outputAlphabet).step
      (reverseCfg base inputAlphabet outputAlphabet
        (head :: remaining) stored) =
      some (reversePushCfg base inputAlphabet
        outputAlphabet remaining stored
        (inputAlphabet head)) := by
  simp [machine, reverseCfg, reversePushCfg,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  simp [reverseStacks]
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₀
      · subst stack
        simp [reverseStacks]
      · simp [reverseStacks, h]
  | inr _ =>
      simp [reverseStacks]

/-- The transfer pushes one bit onto the stored word. -/
theorem step_reverse_push
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (remaining : List (base.Γ base.k₀))
    (stored : List Bool)
    (bit : Bool) :
    (machine base inputAlphabet outputAlphabet).step
      (reversePushCfg base inputAlphabet
        outputAlphabet remaining stored bit) =
      some (reverseCfg base inputAlphabet
        outputAlphabet remaining (bit :: stored)) := by
  simp [machine, reversePushCfg, reverseCfg,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  congr
  funext stack
  cases stack with
  | inl _ => rfl
  | inr _ => simp [reverseStacks]

/-- When the payload is stored, the transfer starts writing it forward. -/
theorem step_reverse_nil
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (stored : List Bool) :
    (machine base inputAlphabet outputAlphabet).step
      (reverseCfg base inputAlphabet
        outputAlphabet [] stored) =
      some (forwardCfg base inputAlphabet
        outputAlphabet stored []) := by
  simp [machine, reverseCfg, forwardCfg,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  simp [reverseStacks]
  congr
  funext stack
  cases stack with
  | inl stack =>
      have hup :
          Function.update
            (reverseStacks base [] stored)
            (.inl base.k₀) [] (.inl stack) = [] := by
        by_cases h : stack = base.k₀
        · subst stack
          simp
        · simp [Function.update, h,
            reverseStacks]
      rw [hup]
      exact (empty_slot base base.k₁ stack).symm
  | inr _ =>
      rfl

/-- The transfer writes one stored bit to the output. -/
theorem step_forward_cons
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (bit : Bool)
    (remaining : List Bool)
    (output : List (base.Γ base.k₁)) :
    (machine base inputAlphabet outputAlphabet).step
      (forwardCfg base inputAlphabet outputAlphabet
        (bit :: remaining) output) =
      some (forwardPushCfg base inputAlphabet
        outputAlphabet remaining output bit) := by
  simp [machine, forwardCfg, forwardPushCfg,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  simp [forwardStacks]
  congr
  funext stack
  cases stack with
  | inl _ => rfl
  | inr _ => simp [forwardStacks]

/-- The transfer pushes one bit onto the output. -/
theorem step_forward_push
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (remaining : List Bool)
    (output : List (base.Γ base.k₁))
    (bit : Bool) :
    (machine base inputAlphabet outputAlphabet).step
      (forwardPushCfg base inputAlphabet
        outputAlphabet remaining output bit) =
      some (forwardCfg base inputAlphabet
        outputAlphabet remaining
        (outputAlphabet.invFun bit :: output)) := by
  simp [machine, forwardCfg, forwardPushCfg,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₁
      · subst stack
        simp [forwardStacks]
      · simp [forwardStacks, h]
  | inr _ =>
      simp [forwardStacks]

/-- When the stored word is written, the machine halts with the output. -/
theorem step_forward_nil
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (output : List (base.Γ base.k₁)) :
    (machine base inputAlphabet outputAlphabet).step
      (forwardCfg base inputAlphabet outputAlphabet
        [] output) =
      some (Turing.haltList
        (machine base inputAlphabet outputAlphabet)
        output) := by
  simp [machine, forwardCfg, Turing.haltList,
    Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  simp [forwardStacks]
  congr
  funext stack
  cases stack with
  | inl stack =>
      by_cases h : stack = base.k₁
      · subst stack
        simp [forwardStacks]
      · simp [forwardStacks, h]
  | inr _ =>
      simp

/-- The reverse scan uses two steps per input bit and one empty-stack
transition. It stores the public Boolean payload in reverse order. -/
def reverse_evalsInTime
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀))
    (stored : List Bool) :
    StateTransition.EvalsToInTime
      (machine base inputAlphabet outputAlphabet).step
      (reverseCfg base inputAlphabet outputAlphabet
        input stored)
      (some (forwardCfg base inputAlphabet
        outputAlphabet
        ((input.map inputAlphabet).reverse ++ stored)
        []))
      (2 * input.length + 1) := by
  induction input generalizing stored with
  | nil =>
      simpa using evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_reverse_nil base inputAlphabet
          outputAlphabet stored)
  | cons head remaining ih =>
      have popRun := evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_reverse_cons base inputAlphabet
          outputAlphabet head remaining stored)
      have pushRun := evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_reverse_push base inputAlphabet
          outputAlphabet remaining stored
          (inputAlphabet head))
      have twoRuns :=
        StateTransition.EvalsToInTime.trans
          (machine base inputAlphabet outputAlphabet).step
          1 1
          (reverseCfg base inputAlphabet
            outputAlphabet (head :: remaining) stored)
          (reversePushCfg base inputAlphabet
            outputAlphabet remaining stored
            (inputAlphabet head))
          (some (reverseCfg base inputAlphabet
            outputAlphabet remaining
            (inputAlphabet head :: stored)))
          popRun pushRun
      have whole :=
        StateTransition.EvalsToInTime.trans
          (machine base inputAlphabet outputAlphabet).step
          (1 + 1) (2 * remaining.length + 1)
          (reverseCfg base inputAlphabet
            outputAlphabet (head :: remaining) stored)
          (reverseCfg base inputAlphabet
            outputAlphabet remaining
            (inputAlphabet head :: stored))
          (some (forwardCfg base inputAlphabet
            outputAlphabet
            ((remaining.map inputAlphabet).reverse ++
              (inputAlphabet head :: stored)) []))
          twoRuns (ih (inputAlphabet head :: stored))
      convert whole using 1
      all_goals simp [List.reverse_cons,
        List.append_assoc]
      all_goals omega

/-- The forward scan uses two steps per stored bit and one final halt
transition. It writes the payload in its original order. -/
def forward_evalsInTime
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (stored : List Bool)
    (output : List (base.Γ base.k₁)) :
    StateTransition.EvalsToInTime
      (machine base inputAlphabet outputAlphabet).step
      (forwardCfg base inputAlphabet outputAlphabet
        stored output)
      (some (Turing.haltList
        (machine base inputAlphabet outputAlphabet)
        (stored.reverse.map outputAlphabet.invFun ++
          output)))
      (2 * stored.length + 1) := by
  induction stored generalizing output with
  | nil =>
      simpa using evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_forward_nil base inputAlphabet
          outputAlphabet output)
  | cons bit remaining ih =>
      have popRun := evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_forward_cons base inputAlphabet
          outputAlphabet bit remaining output)
      have pushRun := evalsToInTimeOne
        (machine base inputAlphabet outputAlphabet).step
        (step_forward_push base inputAlphabet
          outputAlphabet remaining output bit)
      have twoRuns :=
        StateTransition.EvalsToInTime.trans
          (machine base inputAlphabet outputAlphabet).step
          1 1
          (forwardCfg base inputAlphabet
            outputAlphabet (bit :: remaining) output)
          (forwardPushCfg base inputAlphabet
            outputAlphabet remaining output bit)
          (some (forwardCfg base inputAlphabet
            outputAlphabet remaining
            (outputAlphabet.invFun bit :: output)))
          popRun pushRun
      have whole :=
        StateTransition.EvalsToInTime.trans
          (machine base inputAlphabet outputAlphabet).step
          (1 + 1) (2 * remaining.length + 1)
          (forwardCfg base inputAlphabet
            outputAlphabet (bit :: remaining) output)
          (forwardCfg base inputAlphabet
            outputAlphabet remaining
            (outputAlphabet.invFun bit :: output))
          (some (Turing.haltList
            (machine base inputAlphabet outputAlphabet)
            (remaining.reverse.map outputAlphabet.invFun ++
              (outputAlphabet.invFun bit :: output))))
          twoRuns (ih (outputAlphabet.invFun bit :: output))
      convert whole using 1
      all_goals simp [List.reverse_cons,
        List.map_append, List.append_assoc]
      all_goals omega

/-- An unsupported packet copies only its payload to the output stack.
The supplied source machine is absent from this exact selected trace. -/
def right_evalsInTime
    (base : Turing.FinTM2)
    (inputAlphabet : base.Γ base.k₀ ≃ Bool)
    (outputAlphabet : base.Γ base.k₁ ≃ Bool)
    (input : List (base.Γ base.k₀)) :
    StateTransition.EvalsToInTime
      (machine base inputAlphabet outputAlphabet).step
      (Turing.initList
        (machine base inputAlphabet outputAlphabet)
        (inputAlphabet.invFun true :: input))
      (some (Turing.haltList
        (machine base inputAlphabet outputAlphabet)
        (input.map
          (fun value => outputAlphabet.invFun
            (inputAlphabet value)))))
      (4 * input.length + 3) := by
  have entry := evalsToInTimeOne
    (machine base inputAlphabet outputAlphabet).step
    (entry_right_step base inputAlphabet
      outputAlphabet input)
  have reverse := reverse_evalsInTime base
    inputAlphabet outputAlphabet input []
  have forward := forward_evalsInTime base
    inputAlphabet outputAlphabet
    (input.map inputAlphabet).reverse []
  have first := StateTransition.EvalsToInTime.trans
    (machine base inputAlphabet outputAlphabet).step
    1 (2 * input.length + 1)
    (Turing.initList
      (machine base inputAlphabet outputAlphabet)
      (inputAlphabet.invFun true :: input))
    (reverseCfg base inputAlphabet
      outputAlphabet input [])
    (some (forwardCfg base inputAlphabet
      outputAlphabet
      (input.map inputAlphabet).reverse []))
    entry (by simpa only [List.append_nil] using reverse)
  have whole := StateTransition.EvalsToInTime.trans
    (machine base inputAlphabet outputAlphabet).step
    ((2 * input.length + 1) + 1)
    (2 * (input.map inputAlphabet).reverse.length + 1)
    (Turing.initList
      (machine base inputAlphabet outputAlphabet)
      (inputAlphabet.invFun true :: input))
    (forwardCfg base inputAlphabet
      outputAlphabet
      (input.map inputAlphabet).reverse [])
    (some (Turing.haltList
      (machine base inputAlphabet outputAlphabet)
      (((input.map inputAlphabet).reverse).reverse.map
        outputAlphabet.invFun ++ [])))
    first forward
  convert whole using 1
  · simp [List.map_map, Function.comp_def]
  · simp
    omega

end SymPlGH.Complexity.TM2TaggedSkipFalse
