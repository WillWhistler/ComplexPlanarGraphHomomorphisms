module

public import SymPlGH.Paper.Section14RecordProgramPieces

/-!
# Machines that repeat a step (proof of Lemma 14.23)

A step of a machine on a state, read with an entry, is repeated once for every entry of a list (`repeatP`). The
machine runs in polynomial time on every input: a state that outgrows the polynomial budget `a (bits + 1)^b` of the
input is reset. When every state along the way stays within the budget, the machine returns the state after all the
entries (`repeatP_run`); with one entry repeated, the step iterated (`repeatP_run_replicate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

section Loop

variable {I S C : Type} {eI : BitEncoding I} {eS : BitEncoding S} {eC : BitEncoding C}

/-- **A step repeated once for every entry of a list**, within the budget `a (bits + 1)^b` of the input. -/
def repeatP (step : Program (S × C) S (prodBitEncoding eS eC) eS) (reset : S) (a b : ℕ)
    (init : Program I S eI eS) (entries : Program I (List C) eI (listBitEncoding eC)) : Program I S eI eS :=
  (projectSecond unaryNatBitEncoding eS).comp ((cappedThreadFold eS eC step reset).comp
    (((physicalMonomialBudget eI a b).fanout init).fanout entries))

/-- **The repeated step returns the state after all the entries** when the states along the way stay within the
budget. -/
theorem repeatP_run (step : Program (S × C) S (prodBitEncoding eS eC) eS) (reset : S) (a b : ℕ)
    (init : Program I S eI eS) (entries : Program I (List C) eI (listBitEncoding eC)) (i : I)
    (h : ∀ consumed remaining, entries.run i = consumed ++ remaining →
      eS.size (stateAfter step.run (init.run i) consumed) ≤ a * (eI.size i + 1) ^ b) :
    (repeatP step reset a b init entries).run i = stateAfter step.run (init.run i) (entries.run i) := by
  have e : (repeatP step reset a b init entries).run i = ((cappedThreadFold eS eC step reset).run
      (((physicalMonomialBudget eI a b).run i, init.run i), entries.run i)).2 := rfl
  rw [e, physicalMonomialBudget_run, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ h, foldWords_eq_stateAfter]

theorem stateAfter_replicate (f : S × C → S) (c : C) : ∀ (n : ℕ) (s : S),
    stateAfter f s (List.replicate n c) = (fun x => f (x, c))^[n] s
  | 0, _ => rfl
  | n + 1, s => by
      rw [List.replicate_succ, stateAfter, List.foldl_cons]
      exact stateAfter_replicate f c n (f (s, c))

/-- **One entry repeated: the step iterated**, when the iterates stay within the budget. -/
theorem repeatP_run_replicate (step : Program (S × C) S (prodBitEncoding eS eC) eS) (reset : S) (a b : ℕ)
    (init : Program I S eI eS) (entries : Program I (List C) eI (listBitEncoding eC)) (i : I) (n : ℕ) (c : C)
    (hrep : entries.run i = List.replicate n c)
    (h : ∀ k ≤ n, eS.size ((fun x => step.run (x, c))^[k] (init.run i)) ≤ a * (eI.size i + 1) ^ b) :
    (repeatP step reset a b init entries).run i = (fun x => step.run (x, c))^[n] (init.run i) := by
  rw [repeatP_run step reset a b init entries i, hrep, stateAfter_replicate]
  intro consumed remaining he
  rw [hrep] at he
  have hc : consumed = List.replicate consumed.length c :=
    List.eq_replicate_iff.2 ⟨rfl, fun y hy => List.eq_of_mem_replicate (he ▸ List.mem_append_left _ hy)⟩
  have hl : consumed.length ≤ n := by have := congrArg List.length he; simp at this; omega
  rw [hc, stateAfter_replicate]
  exact h _ hl

end Loop

end SymPlGH.Paper.Section14Record
