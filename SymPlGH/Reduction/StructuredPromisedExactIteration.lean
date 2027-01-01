module

public import SymPlGH.Reduction.StructuredFiniteQueryPromiseBridge
public import PlanarHom.BoundedIterationMachine

/-!
# Promised iteration on an initialized state word

The input contains a unary iteration count and an initial state.
Only actual prefixes from these initializations enter the bit
bound. Every iteration query is a canonical state word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Reduction.Exact

open PlanarHom.Complexity
open Polynomial

/-- Iterate a typed step oracle from the encoded initial
states, with a polynomial bound on all visited state words. -/
def promisedExactIteration {A S : Type}
    (input : SymPlGH.BitEncoding A) (state : SymPlGH.BitEncoding S)
    (count : A → ℕ) (start : A → S) (step : S → S)
    (representation : ∀ a, input.encode a =
      (PlanarHom.Complexity.BitEncoding.unaryNat.prod
        (PlanarHom.Complexity.BitEncoding.ofLocal state)).encode (count a, start a))
    (bound : Polynomial ℕ)
    (prefixBound : ∀ a r, r ≤ count a →
      state.size (step^[r] (start a)) ≤ bound.eval (input.size a)) :
    PromisePolyTimeTuringReduction
      (structuredEncodedProblem input state (fun a => step^[count a] (start a)))
      (structuredEncodedProblem state state step) where
  machine := PlanarHom.BoundedIterationMachine.machine
  time := X * (C 2 * bound + 3) + 2
  computes oracle agrees bits encoded := by
    obtain ⟨a, rfl⟩ := encoded
    let code := PlanarHom.Complexity.BitEncoding.ofLocal state
    obtain ⟨steps, cost, transcript, run, timeBound, good⟩ :=
      PlanarHom.BoundedIterationMachine.run (e := code) (f := step) (count a) (start a)
        (bound.eval (input.size a)) (prefixBound a)
    rw [← representation a] at run
    have agreesOnRun (q v : List Bool) (member : (q, v) ∈ transcript) :
        oracle q = v := by
      obtain ⟨s, eq⟩ := good (q, v) member
      have address : q = code.encode s := congrArg Prod.fst eq
      have answer : v = code.encode (step s) := congrArg Prod.snd eq
      subst q
      subst v
      exact (agrees (state.encode s) ⟨s, rfl⟩).trans
        (structuredEncodedProblem_value_encode state state step s)
    have actual := run.changeOracle (replacement := oracle) agreesOnRun
    refine ⟨steps, cost, transcript, ?_, timeBound.trans ?_, ?_⟩
    · simpa only [structuredEncodedProblem_value_encode, code, PlanarHom.Complexity.BitEncoding.ofLocal] using actual
    · have countLe : count a ≤ input.size a := by
        change count a ≤ (input.encode a).length
        rw [representation, PlanarHom.Complexity.BitEncoding.prod_length,
          PlanarHom.Complexity.BitEncoding.unaryNat_length]
        omega
      simpa only [SymPlGH.BitEncoding.size, eval_add, eval_mul, eval_C, eval_X, eval_ofNat] using
        Nat.add_le_add_right
          (Nat.mul_le_mul_right (2 * bound.eval (input.size a) + 3) countLe) 2
    · intro q v member
      obtain ⟨s, eq⟩ := good (q, v) member
      exact ⟨s, (congrArg Prod.fst eq).symm⟩

end SymPlGH.Reduction.Exact
