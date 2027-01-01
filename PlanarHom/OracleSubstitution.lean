/-
Extracted from `planar-homomorphisms-lean/PlanarHom/OracleSubstitution.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
The source compiler is split after its concrete machine and adapted to the
current typed-bank and raw-encoding APIs.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleSubstitutionMachine

@[expose] public section

namespace PlanarHom.OracleSubstitution
noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
variable (m : OracleTM2) (g : TM2ComputableAux Bool Bool)

def stage (p : Phase) (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k, List (m.core.tm.Γ k)) (B : ∀ k, List (g.tm.Γ k)) (T : Bits) :
    (machine m g).Cfg :=
  ⟨some (phase p next),((v,g.tm.initialState),none),store m.core.tm g.tm A B T⟩

abbrev iter (n : ℕ) (c : (machine m g).Cfg) : Option (machine m g).Cfg :=
  (fun x : Option (machine m g).Cfg => x.bind (machine m g).step)^[n] (some c)

theorem iter_trans {n k : ℕ} {c d e : (machine m g).Cfg}
    (h : iter m g n c = some d) (h' : iter m g k d = some e) :
    iter m g (k+n) c = some e := by
  unfold iter at *
  rw [Function.iterate_add_apply,h]
  exact h'

theorem entry_run (c : m.Cfg) (next : m.core.tm.Λ)
    (hq : m.continuation c = some next) :
    iter m g 1 (idle m.core.tm g.tm c) =
      some (stage m g .save next c.var c.stk (fun _=>[]) []) := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => simp [OracleTM2.continuation] at hq
  | some l =>
    change m.request l = some next at hq
    change step (program m g)
      ⟨some (caller l), ((v,g.tm.initialState),none),
        store m.core.tm g.tm S (fun _=>[]) []⟩ =
      some (stage m g .save next v S (fun _=>[]) [])
    simp [step, program, caller, hq, stage]
    rfl

theorem save_run (next : m.core.tm.Λ) (v : m.core.tm.σ) (A : ∀ k,List (m.core.tm.Γ k)) :
    iter m g ((A m.queryStack).length+1)
      (stage m g .save next v A (fun _=>[]) []) =
    some (stage m g .copy next v (Function.update A m.queryStack []) (fun _=>[])
      ((A m.queryStack).map m.queryAlphabet).reverse) := by
  have hstore : transferStore (.inl m.queryStack) temp (id ∘ m.queryAlphabet)
      (store m.core.tm g.tm A (fun _=>[]) []) =
        store m.core.tm g.tm (Function.update A m.queryStack []) (fun _=>[])
          ((A m.queryStack).map m.queryAlphabet).reverse := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.queryStack
      · subst j; simp [transferStore, store, temp, Function.update]
      · simp [transferStore, store, temp, Function.update, hj]
    | inr j =>
      cases j with
      | inl j => simp [transferStore, store, temp, Function.update]
      | inr u =>
        cases u
        simp [transferStore, store, temp, Function.update]
        exact List.append_nil _
  have h := transfer_run (program m g) (.inl m.queryStack) temp (by simp [temp])
    m.queryAlphabet id (phase .save next) (phase .copy next) rfl
    (v,g.tm.initialState) none (store m.core.tm g.tm A (fun _=>[]) [])
  have hlen : (store m.core.tm g.tm A (fun _=>[]) [] (.inl m.queryStack)).length =
      (A m.queryStack).length := rfl
  rw [hlen] at h
  have hcfg :
      (⟨some (phase .copy next), ((v,g.tm.initialState),none),
        transferStore (.inl m.queryStack) temp (id ∘ m.queryAlphabet)
          (store m.core.tm g.tm A (fun _=>[]) [])⟩ : (machine m g).Cfg) =
        stage m g .copy next v (Function.update A m.queryStack []) (fun _=>[])
          ((A m.queryStack).map m.queryAlphabet).reverse := by
    apply cfg_ext
    · rfl
    · rfl
    · exact hstore
  exact h.trans (congrArg some hcfg)

theorem copy_run (next : m.core.tm.Λ) (v : m.core.tm.σ) (A : ∀ k,List (m.core.tm.Γ k)) :
    iter m g ((A m.queryStack).length+1)
      (stage m g .copy next v (Function.update A m.queryStack []) (fun _=>[])
        ((A m.queryStack).map m.queryAlphabet).reverse) =
    some (stage m g .clear next v A
      (pointStack g.tm.k₀ (((A m.queryStack).map m.queryAlphabet).map g.inputAlphabet.symm)) []) := by
  have hstore : transfer₂Store temp (.inl m.queryStack) (.inr (.inl g.tm.k₀))
      (m.queryAlphabet.symm ∘ id) (g.inputAlphabet.symm ∘ id)
      (store m.core.tm g.tm (Function.update A m.queryStack []) (fun _=>[])
        ((A m.queryStack).map m.queryAlphabet).reverse) =
        store m.core.tm g.tm A
          (pointStack g.tm.k₀ (((A m.queryStack).map m.queryAlphabet).map g.inputAlphabet.symm)) [] := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.queryStack
      · subst j
        simp [transfer₂Store, transferStore, store, temp, Function.update,
          List.map_reverse, List.map_map, Function.comp_def]
        exact List.append_nil _
      · simp [transfer₂Store, transferStore, store, temp, Function.update, hj]
    | inr j =>
      cases j with
      | inl j =>
        by_cases hj : j = g.tm.k₀
        · subst j
          simp [transfer₂Store, store, temp, pointStack, Function.update,
            List.map_reverse, List.map_map, Function.comp_def]
          exact List.append_nil _
        · simp [transfer₂Store, transferStore, store, temp, pointStack, Function.update, hj]
      | inr u => cases u; simp [transfer₂Store, transferStore, store, temp, Function.update]
  have h := transfer₂_run (program m g) temp (.inl m.queryStack) (.inr (.inl g.tm.k₀))
    (by simp [temp]) (by simp [temp]) (by simp)
    id m.queryAlphabet.symm g.inputAlphabet.symm (phase .copy next) (phase .clear next) rfl
    (v,g.tm.initialState) none
    (store m.core.tm g.tm (Function.update A m.queryStack []) (fun _=>[])
      ((A m.queryStack).map m.queryAlphabet).reverse)
  have hlen : (store m.core.tm g.tm (Function.update A m.queryStack []) (fun _=>[])
      ((A m.queryStack).map m.queryAlphabet).reverse temp).length =
      (A m.queryStack).length := by simp
  rw [hlen] at h
  have hcfg :
      (⟨some (phase .clear next), ((v,g.tm.initialState),none),
        transfer₂Store temp (.inl m.queryStack) (.inr (.inl g.tm.k₀))
          (m.queryAlphabet.symm ∘ id) (g.inputAlphabet.symm ∘ id)
          (store m.core.tm g.tm (Function.update A m.queryStack []) (fun _=>[])
            ((A m.queryStack).map m.queryAlphabet).reverse)⟩ : (machine m g).Cfg) =
        stage m g .clear next v A
          (pointStack g.tm.k₀ (((A m.queryStack).map m.queryAlphabet).map g.inputAlphabet.symm)) [] := by
    apply cfg_ext
    · rfl
    · rfl
    · exact hstore
  exact h.trans (congrArg some hcfg)

theorem clear_run' (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (q : Bits) :
    iter m g ((A m.answerStack).length+1)
      (stage m g .clear next v A (pointStack g.tm.k₀ (q.map g.inputAlphabet.symm)) []) =
    some (active m.core.tm g.tm next v (Function.update A m.answerStack [])
      (initList g.tm (q.map g.inputAlphabet.symm))) := by
  have h := clear_run (program m g) (.inl m.answerStack)
    (phase .clear next) (callee next g.tm.main) rfl
    (v,g.tm.initialState) none
    (store m.core.tm g.tm A (pointStack g.tm.k₀ (q.map g.inputAlphabet.symm)) [])
  have hlen : (store m.core.tm g.tm A
      (pointStack g.tm.k₀ (q.map g.inputAlphabet.symm)) [] (.inl m.answerStack)).length =
      (A m.answerStack).length := rfl
  rw [hlen] at h
  have hcfg :
      (⟨some (callee next g.tm.main), ((v,g.tm.initialState),none),
        Function.update (store m.core.tm g.tm A
          (pointStack g.tm.k₀ (q.map g.inputAlphabet.symm)) [])
          (.inl m.answerStack) []⟩ : (machine m g).Cfg) =
        active m.core.tm g.tm next v (Function.update A m.answerStack [])
          (initList g.tm (q.map g.inputAlphabet.symm)) := by
    apply cfg_ext
    · rfl
    · rfl
    · simp only [active, initList_stk]
      exact store_update_left m.core.tm g.tm A
        (pointStack g.tm.k₀ (q.map g.inputAlphabet.symm)) [] m.answerStack []
  exact h.trans (congrArg some hcfg)

theorem drain_run (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (answer : Bits) :
    iter m g (answer.length+1)
      (active m.core.tm g.tm next v A (haltList g.tm (answer.map g.outputAlphabet.symm))) =
    some (stage m g .restore next v A (fun _=>[]) answer.reverse) := by
  have hstore : transferStore (.inr (.inl g.tm.k₁)) temp (id ∘ g.outputAlphabet)
      (store m.core.tm g.tm A
        (pointStack g.tm.k₁ (answer.map g.outputAlphabet.symm)) []) =
        store m.core.tm g.tm A (fun _=>[]) answer.reverse := by
    funext j
    cases j with
    | inl j => simp [transferStore, store, temp, Function.update]
    | inr j =>
      cases j with
      | inl j =>
        by_cases hj : j = g.tm.k₁
        · subst j; simp [transferStore, store, temp, Function.update]
        · simp [transferStore, store, temp, pointStack, Function.update, hj]
      | inr u =>
        cases u
        simp [transferStore, store, temp, pointStack, Function.update]
        exact List.append_nil _
  have h := transfer_run (program m g) (.inr (.inl g.tm.k₁)) temp (by simp [temp])
    g.outputAlphabet id (phase .drain next) (phase .restore next) rfl
    (v,g.tm.initialState) none
    (store m.core.tm g.tm A (pointStack g.tm.k₁ (answer.map g.outputAlphabet.symm)) [])
  have hlen : (store m.core.tm g.tm A
      (pointStack g.tm.k₁ (answer.map g.outputAlphabet.symm)) []
      (.inr (.inl g.tm.k₁))).length = answer.length := by simp [pointStack]
  rw [hlen] at h
  have hcfg :
      (⟨some (phase .restore next), ((v,g.tm.initialState),none),
        transferStore (.inr (.inl g.tm.k₁)) temp (id ∘ g.outputAlphabet)
          (store m.core.tm g.tm A
            (pointStack g.tm.k₁ (answer.map g.outputAlphabet.symm)) [])⟩ :
              (machine m g).Cfg) =
        stage m g .restore next v A (fun _=>[]) answer.reverse := by
    apply cfg_ext
    · rfl
    · rfl
    · exact hstore
  have hstart : active m.core.tm g.tm next v A
      (haltList g.tm (answer.map g.outputAlphabet.symm)) =
      stage m g .drain next v A
        (pointStack g.tm.k₁ (answer.map g.outputAlphabet.symm)) [] := by
    apply cfg_ext
    · rfl
    · rfl
    · simp only [active, stage, haltList_stk]
  rw [hstart]
  exact h.trans (congrArg some hcfg)

theorem restore_run (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (answer : Bits) :
    iter m g (answer.length+1)
      (stage m g .restore next v (Function.update A m.answerStack []) (fun _=>[]) answer.reverse) =
    some (idle m.core.tm g.tm ⟨some next,v,
      Function.update A m.answerStack (answer.map m.answerAlphabet.symm)⟩) := by
  have hstore : transferStore temp (.inl m.answerStack) (m.answerAlphabet.symm ∘ id)
      (store m.core.tm g.tm (Function.update A m.answerStack []) (fun _=>[])
        answer.reverse) =
        store m.core.tm g.tm
          (Function.update A m.answerStack (answer.map m.answerAlphabet.symm))
          (fun _=>[]) [] := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.answerStack
      · subst j
        simp [transferStore, store, temp, Function.update, List.map_reverse]
        exact List.append_nil _
      · simp [transferStore, store, temp, Function.update, hj]
    | inr j =>
      cases j with
      | inl j => simp [transferStore, store, temp, Function.update]
      | inr u => cases u; simp [transferStore, store, temp, Function.update]
  have h := transfer_run (program m g) temp (.inl m.answerStack) (by simp [temp])
    id m.answerAlphabet.symm (phase .restore next) (caller next) rfl
    (v,g.tm.initialState) none
    (store m.core.tm g.tm (Function.update A m.answerStack []) (fun _=>[]) answer.reverse)
  have hlen : (store m.core.tm g.tm (Function.update A m.answerStack [])
      (fun _=>[]) answer.reverse temp).length = answer.length := by simp
  rw [hlen] at h
  have hcfg :
      (⟨some (caller next), ((v,g.tm.initialState),none),
        transferStore temp (.inl m.answerStack) (m.answerAlphabet.symm ∘ id)
          (store m.core.tm g.tm (Function.update A m.answerStack [])
            (fun _=>[]) answer.reverse)⟩ : (machine m g).Cfg) =
        idle m.core.tm g.tm ⟨some next,v,
          Function.update A m.answerStack (answer.map m.answerAlphabet.symm)⟩ := by
    apply cfg_ext
    · rfl
    · rfl
    · exact hstore
  exact h.trans (congrArg some hcfg)

/-- A complete call protocol, with an exact actual-transition count. The caller
may query repeatedly, its query/answer stacks may coincide, and every other
caller stack is preserved verbatim. -/
theorem query_run_exact (oracle : Bits → Bits) (c : m.Cfg) (next : m.core.tm.Λ)
    (hq : m.continuation c = some next) (t : ℕ)
    (out : TM2OutputsInTime g.tm ((m.queryWord c).map g.inputAlphabet.symm)
      (some ((oracle (m.queryWord c)).map g.outputAlphabet.symm)) t) :
    iter m g (6 + (c.stk m.answerStack).length + 2*(m.queryWord c).length +
      2*(oracle (m.queryWord c)).length + out.steps) (idle m.core.tm g.tm c) =
    some (idle m.core.tm g.tm (m.answerCfg oracle c next)) := by
  have h₁ := iter_trans m g (entry_run m g c next hq) (save_run m g next c.var c.stk)
  have h₂ := iter_trans m g h₁ (copy_run m g next c.var c.stk)
  have h₃ := iter_trans m g h₂ (clear_run' m g next c.var c.stk (m.queryWord c))
  have h₄ := iter_trans m g h₃ (callee_run m g next c.var (Function.update c.stk m.answerStack [])
    _ _ out.steps out.evals_in_steps)
  have h₅ := iter_trans m g h₄ (drain_run m g next c.var
    (Function.update c.stk m.answerStack []) (oracle (m.queryWord c)))
  have h₆ := iter_trans m g h₅ (restore_run m g next c.var c.stk (oracle (m.queryWord c)))
  have hcost : 6 + (c.stk m.answerStack).length + 2*(m.queryWord c).length +
      2*(oracle (m.queryWord c)).length + out.steps =
      (oracle (m.queryWord c)).length + 1 +
        ((oracle (m.queryWord c)).length + 1 +
          (out.steps + ((c.stk m.answerStack).length + 1 +
            ((c.stk m.queryStack).length + 1 +
              ((c.stk m.queryStack).length + 1 + 1))))) := by
    simp only [OracleTM2.queryWord, List.length_map]
    omega
  rw [hcost]
  exact h₆

/-- The concrete compiled call has the transfer overhead plus the callee's
proved running time, rather than a unit-cost application of a Lean function. -/
theorem query_run (oracle : Bits → Bits) (p : Polynomial ℕ)
    (outputs : ∀ q : Bits, TM2OutputsInTime g.tm (q.map g.inputAlphabet.symm)
      (some ((oracle q).map g.outputAlphabet.symm)) (p.eval q.length))
    (c : m.Cfg) (next : m.core.tm.Λ) (hq : m.continuation c = some next) :
    ∃ n, n ≤ 6 + (c.stk m.answerStack).length + 2*(m.queryWord c).length +
      2*(oracle (m.queryWord c)).length + p.eval (m.queryWord c).length ∧
      iter m g n (idle m.core.tm g.tm c) =
        some (idle m.core.tm g.tm (m.answerCfg oracle c next)) := by
  let out := outputs (m.queryWord c)
  refine ⟨_,Nat.add_le_add_left out.steps_le_m _,query_run_exact m g oracle c next hq _ out⟩

theorem idle_initial (x : Bits) :
    idle m.core.tm g.tm (m.initial x) =
      initList (machine m g) (x.map m.core.inputAlphabet.symm) := by
  apply cfg_ext
  · rfl
  · rfl
  · change store m.core.tm g.tm (initList m.core.tm _).stk (fun _=>[]) [] = _
    rw [initList_stk,initList_stk]
    change store m.core.tm g.tm (pointStack m.core.tm.k₀ _) (fun _=>[]) [] =
      pointStack (.inl m.core.tm.k₀) _
    simp only [pointStack,←store_update_left,store_empty]
    rfl

theorem idle_final (x : Bits) :
    idle m.core.tm g.tm (m.final x) =
      haltList (machine m g) (x.map m.core.outputAlphabet.symm) := by
  apply cfg_ext
  · rfl
  · rfl
  · change store m.core.tm g.tm (haltList m.core.tm _).stk (fun _=>[]) [] = _
    rw [haltList_stk,haltList_stk]
    change store m.core.tm g.tm (pointStack m.core.tm.k₁ _) (fun _=>[]) [] =
      pointStack (.inl m.core.tm.k₁) _
    simp only [pointStack,←store_update_left,store_empty]
    rfl

/-- The compiler introduces no infinite stack alphabets: it retains each source
alphabet and adds only the Boolean transfer stack. -/
@[instance_reducible] def alphabetFintype [∀ k, Fintype (g.tm.Γ k)] :
    ∀ k, Fintype ((machine m g).Γ k)
  | .inl k => m.finiteAlphabet k
  | .inr (.inl k) => inferInstanceAs (Fintype (g.tm.Γ k))
  | .inr (.inr _) => inferInstanceAs (Fintype Bool)

/-- Every finite oracle run is simulated by the constructed ordinary machine.
The bound is cumulative over all calls, including copying and clearing costs. -/
theorem compiled_run {oracle : Bits → Bits} (p : Polynomial ℕ)
    (outputs : ∀ q : Bits, TM2OutputsInTime g.tm (q.map g.inputAlphabet.symm)
      (some ((oracle q).map g.outputAlphabet.symm)) (p.eval q.length))
    {c d : m.Cfg} {steps cost : ℕ} {qs : OracleTM2.Transcript}
    (hr : m.Run oracle c d steps cost qs) (N : ℕ)
    (hN : ∀ k, (c.stk k).length ≤ N) :
    ∃ n, n ≤ cost * (6 + N + (machinePushBound m.core.tm + 5) * cost + p.eval cost) ∧
      iter m g n (idle m.core.tm g.tm c) = some (idle m.core.tm g.tm d) :=
  hr.replacement_bound p (machine m g).step (idle m.core.tm g.tm)
    (ordinary_step m g) (query_run m g oracle p outputs) N hN

/-- The caller's polynomial is multiplied by a polynomial upper bound on each
complete replaced transition, evaluated at the caller's charged-time bound. -/
def timePolynomial (m : OracleTM2) (callerTime calleeTime : Polynomial ℕ) : Polynomial ℕ :=
  callerTime * (Polynomial.C 6 + Polynomial.X +
    Polynomial.C (machinePushBound m.core.tm + 5) * callerTime + calleeTime.comp callerTime)

/-- The actual oracle-subroutine substitution compiler. No semantic compiler
hypothesis, infinite control state, or unfinished mathlib composition result is
used. Its output is mathlib's original exact-output polynomial-time TM2 witness. -/
def substituteComputer {target oracle : Bits → Bits}
    (r : PolyTimeTuringReduction target oracle)
    (h : TM2ComputableInPolyTime BitEncoding.bits.encode
      BitEncoding.bits.encode oracle) :
    TM2ComputableInPolyTime BitEncoding.bits.encode
      BitEncoding.bits.encode target := by
  let g : TM2ComputableAux Bool Bool := h.toTM2ComputableAux
  refine {
    tm := machine r.machine g
    inputAlphabet := r.machine.core.inputAlphabet
    outputAlphabet := r.machine.core.outputAlphabet
    time := timePolynomial r.machine r.time h.time
    outputsFun := ?_ }
  intro x
  apply Classical.choice
  obtain ⟨steps,cost,qs,hr,hcost⟩ := r.computes x
  have hN : ∀ k, ((r.machine.initial x).stk k).length ≤ x.length := by
    intro k
    simp only [OracleTM2.initial,initList]
    split
    · rename_i hk; subst k; simp
    · simp
  have outputs : ∀ q : Bits, TM2OutputsInTime g.tm (q.map g.inputAlphabet.symm)
      (some ((oracle q).map g.outputAlphabet.symm)) (h.time.eval q.length) :=
    fun q => h.outputsFun q
  obtain ⟨n,hn,he⟩ := compiled_run r.machine g h.time outputs hr x.length hN
  refine ⟨{
    steps := n
    steps_le_m := ?_
    evals_in_steps := ?_ }⟩
  · rw [idle_initial,idle_final] at he
    exact he
  · apply hn.trans
    have hi : 6 + x.length + (machinePushBound r.machine.core.tm + 5) * cost +
        h.time.eval cost ≤ 6 + x.length +
        (machinePushBound r.machine.core.tm + 5) * r.time.eval x.length +
        h.time.eval (r.time.eval x.length) :=
      Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hcost) _) (natPolynomial_monotone h.time hcost)
    have hh := Nat.mul_le_mul hcost hi
    simpa [BitEncoding.bits, timePolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp] using hh

end
end PlanarHom.OracleSubstitution

namespace PlanarHom.Complexity

/-- Polynomial-time Turing reductions preserve actual FP, by the fully proved
oracle-subroutine compiler and its cumulative polynomial running-time bound. -/
theorem PolyTimeTuringReduction.fp {target oracle : Bits → Bits}
    (r : PolyTimeTuringReduction target oracle)
    (h : FP BitEncoding.bits BitEncoding.bits oracle) :
    FP BitEncoding.bits BitEncoding.bits target := by
  obtain ⟨computer⟩ := h
  exact ⟨OracleSubstitution.substituteComputer r computer⟩

theorem TuringReduces.fp {target oracle : Bits → Bits}
    (r : TuringReduces target oracle) (h : FP BitEncoding.bits BitEncoding.bits oracle) :
    FP BitEncoding.bits BitEncoding.bits target := by
  obtain ⟨reduction⟩ := r
  exact reduction.fp h

end PlanarHom.Complexity
