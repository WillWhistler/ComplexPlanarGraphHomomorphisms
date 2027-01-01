module

public import SymPlGH.Reduction.OracleTM2ConfigurationEncoding

/-!
# Physical stack growth of finite oracle machines

A finite TM2 label executes a finite statement tree. Counting the push
instructions on its longest branch bounds the increase of any stack in one
ordinary transition. The bound depends only on the fixed machine program.
-/

@[expose] public section

namespace Turing.TM2

/-- Maximum number of push instructions on one branch of a TM2 statement. -/
def _root_.SymPlGH.Reduction.tm2PushBudget {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Stmt Γ Λ σ → ℕ
  | .push _ _ next => SymPlGH.Reduction.tm2PushBudget next + 1
  | .peek _ _ next => SymPlGH.Reduction.tm2PushBudget next
  | .pop _ _ next => SymPlGH.Reduction.tm2PushBudget next
  | .load _ next => SymPlGH.Reduction.tm2PushBudget next
  | .branch _ yes no => max (SymPlGH.Reduction.tm2PushBudget yes) (SymPlGH.Reduction.tm2PushBudget no)
  | .goto _ => 0
  | .halt => 0

/-- A TM2 statement can enlarge any one stack by at most its syntactic
push budget. Pops, peeks and control-state changes do not add letters. -/
theorem _root_.SymPlGH.Reduction.tm2_stepAux_stack_length_le
    {K : Type*} [DecidableEq K]
    {Γ : K → Type*} {Λ σ : Type*}
    (statement : Stmt Γ Λ σ) (state : σ)
    (stackTable : (k : K) → List (Γ k)) (target : K) :
    ((stepAux statement state stackTable).stk target).length ≤
      (stackTable target).length + SymPlGH.Reduction.tm2PushBudget statement := by
  induction statement generalizing state stackTable with
  | push k f next ih =>
      have hnext := ih state (Function.update stackTable k (f state :: stackTable k))
      have hupdate :
          (Function.update stackTable k (f state :: stackTable k) target).length ≤
            (stackTable target).length + 1 := by
        by_cases hk : target = k
        · subst target
          simp
        · simp [Function.update_of_ne hk]
      have htotal :
          ((stepAux next state
              (Function.update stackTable k
                (f state :: stackTable k))).stk target).length ≤
            (stackTable target).length + (SymPlGH.Reduction.tm2PushBudget next + 1) := by
        have h := hnext.trans (Nat.add_le_add_right hupdate _)
        omega
      simpa only [stepAux.eq_1, SymPlGH.Reduction.tm2PushBudget] using htotal
  | peek k f next ih =>
      simpa only [stepAux.eq_2, SymPlGH.Reduction.tm2PushBudget] using
        ih (f state (stackTable k).head?) stackTable
  | pop k f next ih =>
      have hnext := ih (f state (stackTable k).head?)
        (Function.update stackTable k (stackTable k).tail)
      have hupdate :
          (Function.update stackTable k (stackTable k).tail target).length ≤
            (stackTable target).length := by
        by_cases hk : target = k
        · subst target
          simp
        · simp [Function.update_of_ne hk]
      simpa only [stepAux.eq_3, SymPlGH.Reduction.tm2PushBudget] using
        hnext.trans (Nat.add_le_add_right hupdate _)
  | load f next ih =>
      simpa only [stepAux.eq_4, SymPlGH.Reduction.tm2PushBudget] using
        ih (f state) stackTable
  | branch f yes no ihYes ihNo =>
      by_cases hbranch : f state = true
      · simpa [stepAux, SymPlGH.Reduction.tm2PushBudget, hbranch] using
          (ihYes state stackTable).trans
            (Nat.add_le_add_left (Nat.le_max_left _ _) _)
      · simpa [stepAux, SymPlGH.Reduction.tm2PushBudget, hbranch] using
          (ihNo state stackTable).trans
            (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | goto f =>
      simp [stepAux, SymPlGH.Reduction.tm2PushBudget]
  | halt =>
      simp [stepAux, SymPlGH.Reduction.tm2PushBudget]

end Turing.TM2

namespace PlanarHom.Complexity.OracleTM2

/-- A fixed upper bound on pushes in any ordinary label of this oracle
machine. Summing over labels avoids choosing a maximum from an empty set. -/
noncomputable def ordinaryPushBudget (m : OracleTM2) : ℕ := by
  letI := m.core.tm.ΛFin
  exact ∑ label : m.core.tm.Λ,
    SymPlGH.Reduction.tm2PushBudget (m.core.tm.m label)

/-- One ordinary machine transition increases any chosen physical stack
by at most the fixed syntactic push budget. -/
theorem ordinary_step_stack_length_le (m : OracleTM2)
    (cfg next : m.Cfg)
    (hstep : m.core.tm.step cfg = some next)
    (target : m.core.tm.K) :
    (next.stk target).length ≤
      (cfg.stk target).length + m.ordinaryPushBudget := by
  classical
  letI := m.core.tm.kDecidableEq
  letI := m.core.tm.ΛFin
  rcases cfg with ⟨label, state, stackTable⟩
  cases label with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some label =>
      have hlocal := SymPlGH.Reduction.tm2_stepAux_stack_length_le
        (m.core.tm.m label) state stackTable target
      have hbudget :
          SymPlGH.Reduction.tm2PushBudget (m.core.tm.m label) ≤
            m.ordinaryPushBudget := by
        change SymPlGH.Reduction.tm2PushBudget (m.core.tm.m label) ≤
          ∑ l : m.core.tm.Λ, SymPlGH.Reduction.tm2PushBudget (m.core.tm.m l)
        exact Finset.single_le_sum
          (f := fun l : m.core.tm.Λ =>
            SymPlGH.Reduction.tm2PushBudget (m.core.tm.m l))
          (s := Finset.univ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)
      simp only [Turing.FinTM2.step, Turing.TM2.step] at hstep
      cases hstep
      exact hlocal.trans (Nat.add_le_add_left hbudget _)

/-- Installing an oracle answer replaces only its designated stack. Its
length increase is bounded by the exact answer length charged by `Run`. -/
theorem answerCfg_stack_length_le (m : OracleTM2)
    (oracle : PlanarHom.Complexity.Bits → PlanarHom.Complexity.Bits)
    (cfg : m.Cfg) (next : m.core.tm.Λ)
    (target : m.core.tm.K) :
    ((m.answerCfg oracle cfg next).stk target).length ≤
      (cfg.stk target).length + (oracle (m.queryWord cfg)).length := by
  classical
  by_cases htarget : target = m.answerStack
  · subst target
    simp [answerCfg]
  · simp [answerCfg, Function.update_of_ne htarget]

/-- The oracle-free scanning transition adds at most the ordinary push
budget to any stack. Query and halt configurations are fixed points. -/
theorem ordinaryTransition_stack_length_le (m : OracleTM2)
    (cfg : m.Cfg) (target : m.core.tm.K) :
    ((m.ordinaryTransition cfg).stk target).length ≤
      (cfg.stk target).length + m.ordinaryPushBudget := by
  cases hcontinuation : m.continuation cfg with
  | some next =>
      simp [ordinaryTransition, hcontinuation]
  | none =>
      unfold ordinaryTransition
      rw [hcontinuation]
      cases hstep : m.core.tm.step cfg with
      | none =>
          simp
      | some next =>
          simpa using
            m.ordinary_step_stack_length_le cfg next hstep target

/-- A bounded ordinary scan has at most linearly many additional letters
on each stack, with no oracle-answer charge. -/
theorem ordinaryAdvance_stack_length_le (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) (target : m.core.tm.K) :
    ((m.ordinaryAdvance fuel cfg).stk target).length ≤
      (cfg.stk target).length + fuel * m.ordinaryPushBudget := by
  induction fuel generalizing cfg with
  | zero =>
      simp [ordinaryAdvance]
  | succ fuel ih =>
      change ((m.ordinaryTransition^[fuel + 1] cfg).stk target).length ≤ _
      rw [Function.iterate_succ_apply]
      have hfirst := m.ordinaryTransition_stack_length_le cfg target
      have hrest := ih (m.ordinaryTransition cfg)
      calc
        ((m.ordinaryTransition^[fuel]
            (m.ordinaryTransition cfg)).stk target).length ≤
              ((m.ordinaryTransition cfg).stk target).length +
                fuel * m.ordinaryPushBudget := hrest
        _ ≤ (cfg.stk target).length + m.ordinaryPushBudget +
              fuel * m.ordinaryPushBudget := by omega
        _ = (cfg.stk target).length +
              (fuel + 1) * m.ordinaryPushBudget := by ring

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

variable {m : OracleTM2} {oracle : Bits → Bits}
variable {start finish : m.Cfg} {steps cost : ℕ}
variable {transcript : OracleTM2.Transcript}

/-- No physical stack can grow faster than a fixed machine constant times
the charged run cost. Oracle answers are included in that cost. -/
theorem stack_length_le_initial_add_cost
    (h : m.Run oracle start finish steps cost transcript)
    (target : m.core.tm.K) :
    (finish.stk target).length ≤
      (start.stk target).length +
        cost * (m.ordinaryPushBudget + 1) := by
  induction h with
  | refl cfg =>
      simp
  | @ordinary cfg middle finish restSteps restCost qs hn ht hr ih =>
      have hlocal := m.ordinary_step_stack_length_le
        cfg middle ht target
      calc
        (finish.stk target).length ≤
            (middle.stk target).length +
              restCost * (m.ordinaryPushBudget + 1) := ih
        _ ≤ (cfg.stk target).length + m.ordinaryPushBudget +
              restCost * (m.ordinaryPushBudget + 1) := by omega
        _ ≤ (cfg.stk target).length +
              (restCost + 1) * (m.ordinaryPushBudget + 1) := by
            rw [Nat.add_mul]
            omega
  | @query cfg finish restSteps restCost qs next hquery hr ih =>
      have hlocal := m.answerCfg_stack_length_le
        oracle cfg next target
      calc
        (finish.stk target).length ≤
            ((m.answerCfg oracle cfg next).stk target).length +
              restCost * (m.ordinaryPushBudget + 1) := ih
        _ ≤ (cfg.stk target).length +
              (oracle (m.queryWord cfg)).length +
              restCost * (m.ordinaryPushBudget + 1) := by omega
        _ ≤ (cfg.stk target).length +
              (restCost + 1 + (m.queryWord cfg).length +
                (oracle (m.queryWord cfg)).length) *
                  (m.ordinaryPushBudget + 1) := by
            nlinarith [Nat.zero_le m.ordinaryPushBudget,
              Nat.zero_le restCost,
              Nat.zero_le (m.queryWord cfg).length,
              Nat.zero_le (oracle (m.queryWord cfg)).length]

end PlanarHom.Complexity.OracleTM2.Run
