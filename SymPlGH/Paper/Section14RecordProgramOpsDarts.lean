module

public import SymPlGH.Paper.Section14RecordProgramSelect
public import SymPlGH.Paper.Section14RecordMoveWLPCounts

/-!
# The renumbering of the darts by machines (proof of Lemma 14.23)

The moves keep all darts but four (`m2Keep`, `ubKeep`, `leafKeep`) and renumber the others by rank
(`rankBelow`). The rank of a number `i` is `i` less the removed darts below it (`rankBelow_four`), whatever the size
of `i`: the machine never runs over the numbers below `i` (`rankP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run subP subP_run)

/-- All darts but four. -/
def keep4 (a b c d : ℕ) (i : ℕ) : Bool :=
  !(decide (i = a) || decide (i = b) || decide (i = c) || decide (i = d))

theorem keep4_eq (a b c d i : ℕ) : keep4 a b c d i = !decide (i ∈ [a, b, c, d]) := by
  simp [keep4, or_assoc, Bool.and_assoc]

/-- **The rank of a number among all darts but four**: the number less the removed darts below it. -/
theorem rankBelow_four (a b c d i : ℕ) (S : List ℕ) (hS : S.Nodup) (hmem : ∀ x, x ∈ S ↔ x ∈ [a, b, c, d] ∧ x < i) :
    rankBelow (keep4 a b c d) i = i - S.length := by
  have hlen := length_filter_range_not_mem i S hS fun x hx => ((hmem x).1 hx).2
  have he : (List.range i).filter (keep4 a b c d) = (List.range i).filter (fun x => !decide (x ∈ S)) := by
    refine List.filter_congr ?_
    intro x hx
    rw [keep4_eq]
    have := List.mem_range.1 hx
    simp only [hmem x, this, and_true]
  unfold rankBelow
  rw [he]
  omega

section Rank

variable {I : Type} {eI : BitEncoding I}

/-- **The rank of a number among all darts but four, by a machine.** -/
def rankP (a b c d i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  subP i (lengthProgram (belowP ((dedupFramedList NB).comp
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (SymPlGH.Evaluation.Odd.Record.EvenProg.consP b
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP c (singleProgram d))))) i))

theorem rankP_run (a b c d i : Program I ℕ eI NB) (x : I) :
    (rankP a b c d i).run x = rankBelow (keep4 (a.run x) (b.run x) (c.run x) (d.run x)) (i.run x) := by
  simp only [rankP, subP_run, lengthProgram_run, belowP_run, Program.comp_run, Function.comp_apply,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, singleProgram_run]
  rw [rankBelow_four _ _ _ _ _ (((dedupFramedList NB).run [a.run x, b.run x, c.run x, d.run x]).filter
      fun y => decide (y < i.run x)) ((dedupFramedList_run_nodup NB _).filter _)]
  · intro y
    rw [List.mem_filter, mem_dedupFramedList_run, decide_eq_true_iff]

end Rank

end SymPlGH.Paper.Section14Record
