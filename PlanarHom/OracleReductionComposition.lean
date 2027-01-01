/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleReductionCompositionDrain

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

variable (m g : OracleTM2) (oracle : Bits → Bits)

/-- Replacing one caller query preserves the complete callee transcript and
charges every nested oracle communication, in addition to all transfer steps. -/
theorem query_protocol (callerOracle : Bits → Bits) (c : m.Cfg) (next : m.core.tm.Λ)
    (hq : m.continuation c = some next) {s t : ℕ} {qs : OracleTM2.Transcript}
    (hr : g.Run oracle (g.initial (m.queryWord c))
      (g.final (callerOracle (m.queryWord c))) s t qs) :
    (composeMachine m g).Run oracle (idle m.core.tm g.core.tm c)
      (idle m.core.tm g.core.tm (m.answerCfg callerOracle c next))
      (6+(c.stk m.answerStack).length+2*(m.queryWord c).length+
        2*(callerOracle (m.queryWord c)).length+s)
      (6+(c.stk m.answerStack).length+2*(m.queryWord c).length+
        2*(callerOracle (m.queryWord c)).length+t) qs := by
  have h₁ := (entry_run' m g oracle c next hq).trans (save_protocol m g oracle next c.var c.stk)
  have h₂ := h₁.trans (copy_protocol m g oracle next c.var c.stk)
  have h₃ := h₂.trans (clear_protocol m g oracle next c.var c.stk (m.queryWord c))
  have h₄ := h₃.trans (lift_callee_run m g oracle next c.var (Function.update c.stk m.answerStack []) hr)
  have h₅ := h₄.trans (drain_protocol m g oracle next c.var
    (Function.update c.stk m.answerStack []) (callerOracle (m.queryWord c)))
  have h₆ := h₅.trans (restore_protocol m g oracle next c.var c.stk (callerOracle (m.queryWord c)))
  simp only [List.nil_append, List.append_nil] at h₆
  have hsteps :
      1 + ((c.stk m.queryStack).length + 1) + ((c.stk m.queryStack).length + 1) +
        ((c.stk m.answerStack).length + 1) + s +
        ((callerOracle (m.queryWord c)).length + 1) +
        ((callerOracle (m.queryWord c)).length + 1) =
      6 + (c.stk m.answerStack).length + 2 * (m.queryWord c).length +
        2 * (callerOracle (m.queryWord c)).length + s := by
    simp only [OracleTM2.queryWord, List.length_map]
    omega
  have hcost :
      1 + ((c.stk m.queryStack).length + 1) + ((c.stk m.queryStack).length + 1) +
        ((c.stk m.answerStack).length + 1) + t +
        ((callerOracle (m.queryWord c)).length + 1) +
        ((callerOracle (m.queryWord c)).length + 1) =
      6 + (c.stk m.answerStack).length + 2 * (m.queryWord c).length +
        2 * (callerOracle (m.queryWord c)).length + t := by
    simp only [OracleTM2.queryWord, List.length_map]
    omega
  rw [hsteps, hcost] at h₆
  simpa only [OracleTM2.answerCfg] using h₆

/-- Repeated calls compile to genuine oracle runs. Only caller-valid inputs are
sent to the callee, and every nested query retains the callee's source promise. -/
theorem replace_run {callerOracle : Bits → Bits} (p : Polynomial ℕ)
    (V W : Bits → Prop)
    (outputs : ∀ q, V q → ∃ s t qs,
      g.Run oracle (g.initial q) (g.final (callerOracle q)) s t qs ∧
      t ≤ p.eval q.length ∧ ∀ q a, (q,a) ∈ qs → W q)
    {c d : m.Cfg} {steps cost : ℕ} {qs : OracleTM2.Transcript}
    (hr : m.Run callerOracle c d steps cost qs) (N : ℕ)
    (hN : ∀ k,(c.stk k).length ≤ N) (valid : ∀ q a,(q,a) ∈ qs → V q) :
    ∃ s t qs', (composeMachine m g).Run oracle
      (idle m.core.tm g.core.tm c) (idle m.core.tm g.core.tm d) s t qs' ∧
      t ≤ cost*(6+N+(machinePushBound m.core.tm+5)*cost+p.eval cost) ∧
      ∀ q a,(q,a) ∈ qs' → W q := by
  apply hr.replacement_run_bound p (composeMachine m g) oracle
    (idle m.core.tm g.core.tm) V W (ordinary_run m g oracle) _ N hN valid
  intro c next hq hvalid
  obtain ⟨s,t,qs,hout,ht,hvs⟩ := outputs (m.queryWord c) hvalid
  exact ⟨_,_,qs,query_protocol m g oracle callerOracle c next hq hout,
    Nat.add_le_add_left ht _,hvs⟩

theorem initial_eq (x : Bits) :
    idle m.core.tm g.core.tm (m.initial x) = (composeMachine m g).initial x :=
  OracleSubstitution.idle_initial m g.core x

theorem final_eq (x : Bits) :
    idle m.core.tm g.core.tm (m.final x) = (composeMachine m g).final x :=
  OracleSubstitution.idle_final m g.core x

theorem initial_length (x : Bits) : ∀ k, ((m.initial x).stk k).length ≤ x.length := by
  intro k
  simp only [OracleTM2.initial,initList]
  split
  · rename_i hk; subst k; simp
  · simp

theorem bound_polynomial (p q : Polynomial ℕ) (N C : ℕ) (hC : C ≤ p.eval N) :
    C*(6+N+(machinePushBound m.core.tm+5)*C+q.eval C) ≤
      (timePolynomial m p q).eval N := by
  have hi : 6+N+(machinePushBound m.core.tm+5)*C+q.eval C ≤
      6+N+(machinePushBound m.core.tm+5)*p.eval N+q.eval (p.eval N) :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hC) _)
      (natPolynomial_monotone q hC)
  simpa [timePolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp] using Nat.mul_le_mul hC hi

/-- Transitivity for total binary functions, witnessed by the actual composed
oracle machine, with every nested oracle interface charged at full length. -/
def composeReduction {f g h : Bits → Bits}
    (r : PolyTimeTuringReduction f g) (s : PolyTimeTuringReduction g h) :
    PolyTimeTuringReduction f h where
  machine := composeMachine r.machine s.machine
  time := timePolynomial r.machine r.time s.time
  computes x := by
    obtain ⟨steps,cost,qs,hr,hcost⟩ := r.computes x
    have outputs : ∀ q : Bits, True → ∃ ss tt qss,
        s.machine.Run h (s.machine.initial q) (s.machine.final (g q)) ss tt qss ∧
        tt ≤ s.time.eval q.length ∧ ∀ q a,(q,a) ∈ qss → True := by
      intro q _
      obtain ⟨ss,tt,qss,hh,ht⟩ := s.computes q
      exact ⟨ss,tt,qss,hh,ht,by simp⟩
    obtain ⟨ss,tt,qss,hh,ht,_⟩ := replace_run r.machine s.machine h s.time
      (fun _=>True) (fun _=>True) outputs hr x.length (initial_length r.machine x) (by simp)
    rw [initial_eq,final_eq] at hh
    exact ⟨ss,tt,qss,hh,ht.trans (bound_polynomial r.machine r.time s.time x.length cost hcost)⟩

/-- Transitivity for promised reductions. It works against every extension of
the final source oracle and preserves validity of every actual nested query.
The intermediate oracle is chosen as the problem's specified total value, so no
behavior on invalid inputs is used as advice. -/
def composePromiseReduction {P Q R : PromiseProblem}
    (r : PromisePolyTimeTuringReduction P Q) (s : PromisePolyTimeTuringReduction Q R) :
    PromisePolyTimeTuringReduction P R where
  machine := composeMachine r.machine s.machine
  time := timePolynomial r.machine r.time s.time
  computes oracle ho x hx := by
    obtain ⟨steps,cost,qs,hr,hcost,hvalid⟩ := r.computes Q.value (fun _ _=>rfl) x hx
    have outputs : ∀ q, Q.valid q → ∃ ss tt qss,
        s.machine.Run oracle (s.machine.initial q) (s.machine.final (Q.value q)) ss tt qss ∧
        tt ≤ s.time.eval q.length ∧ ∀ q a,(q,a) ∈ qss → R.valid q :=
      s.computes oracle ho
    obtain ⟨ss,tt,qss,hh,ht,hvs⟩ := replace_run r.machine s.machine oracle s.time
      Q.valid R.valid outputs hr x.length (initial_length r.machine x) hvalid
    rw [initial_eq,final_eq] at hh
    exact ⟨ss,tt,qss,hh,ht.trans (bound_polynomial r.machine r.time s.time x.length cost hcost),hvs⟩

end

end PlanarHom.OracleReductionComposition

namespace PlanarHom.Complexity

/-- Actual polynomial-time oracle reduction is transitive. -/
noncomputable def PolyTimeTuringReduction.trans {f g h : Bits → Bits}
    (r : PolyTimeTuringReduction f g) (s : PolyTimeTuringReduction g h) :
    PolyTimeTuringReduction f h := OracleReductionComposition.composeReduction r s

/-- The proposition-valued relation inherits the constructed transitivity. -/
theorem TuringReduces.trans {f g h : Bits → Bits}
    (r : TuringReduces f g) (s : TuringReduces g h) : TuringReduces f h := by
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  exact ⟨r.trans s⟩

/-- Promised oracle reductions compose without relying on invalid oracle values. -/
noncomputable def PromisePolyTimeTuringReduction.trans {P Q R : PromiseProblem}
    (r : PromisePolyTimeTuringReduction P Q) (s : PromisePolyTimeTuringReduction Q R) :
    PromisePolyTimeTuringReduction P R := OracleReductionComposition.composePromiseReduction r s

end PlanarHom.Complexity
