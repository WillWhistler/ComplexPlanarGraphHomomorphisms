module

public import SymPlGH.Problem.Counting.CountingTM2FiniteAlphabet

/-!
# Uniform stack-growth budget for a fixed verifier machine

One Mathlib TM2 step executes an entire finite statement tree, so it can
push more than one symbol. The maximum number of pushes on any branch of
one statement bounds each stack's growth in that step. Taking the maximum
over the finite label set gives a machine-wide constant. This is the
length resource for a polynomial-size computation tableau.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2FiniteAlphabet

/-- Maximum number of `push` commands along any one branch of a
statement's finite control tree. -/
def stmtPushBudget {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ rest => 1 + stmtPushBudget rest
  | .peek _ _ rest => stmtPushBudget rest
  | .pop _ _ rest => stmtPushBudget rest
  | .load _ rest => stmtPushBudget rest
  | .branch _ first second =>
      max (stmtPushBudget first) (stmtPushBudget second)
  | .goto _ => 0
  | .halt => 0

private theorem update_length_le
    {K : Type} {Γ : K → Type} [DecidableEq K]
    (storage : ∀ k, List (Γ k))
    (target : K) (replacement : List (Γ target))
    (increment : ℕ)
    (hnew : replacement.length ≤
      (storage target).length + increment)
    (k : K) :
    (Function.update storage target replacement k).length ≤
      (storage k).length + increment := by
  by_cases htarget : k = target
  · subst k
    simpa using hnew
  · simp [htarget]

/-- The length of each stack after one complete statement is bounded
by its old length plus that statement's fixed push budget. -/
theorem stepAux_stack_length_le
    {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (storage : ∀ k, List (Γ k))
    (k : K) :
    ((Turing.TM2.stepAux stmt state storage).stk k).length ≤
      (storage k).length + stmtPushBudget stmt := by
  induction stmt generalizing state storage with
  | push target write rest ih =>
      have hstep := ih state
        (Function.update storage target
          (write state :: storage target))
      have hfirst := update_length_le storage target
        (write state :: storage target) 1 (by simp) k
      dsimp [Turing.TM2.stepAux, stmtPushBudget]
      omega
  | peek target read rest ih =>
      exact ih (read state (storage target).head?) storage
  | pop target read rest ih =>
      have hstep := ih (read state (storage target).head?)
        (Function.update storage target
          (storage target).tail)
      have hfirst := update_length_le storage target
        (storage target).tail 0
        (by simp) k
      dsimp [Turing.TM2.stepAux, stmtPushBudget]
      omega
  | load update rest ih =>
      exact ih (update state) storage
  | branch condition first second ihFirst ihSecond =>
      by_cases hcondition : condition state = true
      · have hstep := ihFirst state storage
        dsimp [Turing.TM2.stepAux, stmtPushBudget]
        simp only [hcondition, cond_true]
        omega
      · have hstep := ihSecond state storage
        dsimp [Turing.TM2.stepAux, stmtPushBudget]
        simp only [hcondition, cond_false]
        omega
  | goto _ => simp [Turing.TM2.stepAux, stmtPushBudget]
  | halt => simp [Turing.TM2.stepAux, stmtPushBudget]

/-- A fixed finite TM2 has one constant per-step stack-growth budget,
uniform in the public input and current configuration. -/
noncomputable def machinePushBudget
    (tm : Turing.FinTM2) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup
    (fun label : tm.Λ => stmtPushBudget (tm.m label))

/-- The push budget of a statement is at most the machine bound. -/
theorem stmtPushBudget_le_machine
    (tm : Turing.FinTM2) (label : tm.Λ) :
    stmtPushBudget (tm.m label) ≤ machinePushBudget tm := by
  letI := tm.ΛFin
  change stmtPushBudget (tm.m label) ≤
    (Finset.univ : Finset tm.Λ).sup
      (fun index => stmtPushBudget (tm.m index))
  exact Finset.le_sup
    (f := fun index : tm.Λ => stmtPushBudget (tm.m index))
    (Finset.mem_univ label)

/-- A single physical TM2 step grows each stack by at most the fixed
machine budget. -/
theorem step_stack_length_le
    (tm : Turing.FinTM2) (cfg next : tm.Cfg)
    (hstep : tm.step cfg = some next)
    (k : tm.K) :
    (next.stk k).length ≤
      (cfg.stk k).length + machinePushBudget tm := by
  letI := tm.kDecidableEq
  rcases cfg with ⟨current, state, storage⟩
  cases current with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some label =>
      have hs : some next = some
          (Turing.TM2.stepAux (tm.m label) state storage) := by
        simpa [Turing.FinTM2.step, Turing.TM2.step]
          using hstep.symm
      have hnext := Option.some.inj hs
      subst next
      have hlocal := stepAux_stack_length_le
        (tm.m label) state storage k
      have hbudget := stmtPushBudget_le_machine tm label
      change
        ((Turing.TM2.stepAux (tm.m label) state storage).stk k).length ≤
          (storage k).length + machinePushBudget tm
      omega

/-- Initially only the input stack can be nonempty, so every stack's
initial length is bounded by the input word length. -/
theorem initList_stack_length_le
    (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀))
    (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤
      input.length := by
  letI := tm.kDecidableEq
  by_cases h : k = tm.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, h]

end SymPlGH.Problem.TM2FiniteAlphabet
