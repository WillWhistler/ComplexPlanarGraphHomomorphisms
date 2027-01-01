module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefsP

/-!
# The further definitions before the nodes in parts

Lemma 12.9, with the quotient lemma (Lemma 12.4).

The further definitions after the fibres of the readings of the labels are parts one after the other (the word tables,
the supports of the bent strips, the fibres of the directions passing the read table and the word tables of the island
cores), a program of the programs of the parts (`restListProgram`); the part at `k` starts after the earlier parts
(`restBaseProgram`), and the parts with the facts of the fold at their starts give the further definitions the facts of the
fold (`preFacts_restList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits foldDefBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open EvenProg (appP appP_run addP addP_run)

section Rest

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- **The further definitions in parts as a program**: the parts one after the other. -/
def restListProgram : List (Program I (FoldDefs r) eI (foldDefsBits r)) → Program I (FoldDefs r) eI (foldDefsBits r)
  | [] => constant _ _ []
  | p :: ps => appP p (restListProgram ps)

/-- Running `restListProgram` concatenates the definitions of the programs. -/
theorem restListProgram_run : ∀ (ps : List (Program I (FoldDefs r) eI (foldDefsBits r))) (i : I),
    (restListProgram ps).run i = (ps.map fun p => p.run i).flatten
  | [], _ => rfl
  | p :: ps, i => by
      rw [restListProgram, appP_run, restListProgram_run ps i, List.map_cons, List.flatten_cons]

/-- **The start of the part at `k`**: the start of the further definitions and the lengths of the earlier parts. -/
def restBaseProgram (b : Program I ℕ eI NB) (ps : List (Program I (FoldDefs r) eI (foldDefsBits r))) (k : ℕ) :
    Program I ℕ eI NB :=
  addP b ((lengthFramedList (foldDefBits r)).comp (restListProgram (ps.take k)))

/-- Running `restBaseProgram` offsets the base by the definitions of the first `k` programs. -/
theorem restBaseProgram_run (b : Program I ℕ eI NB) (ps : List (Program I (FoldDefs r) eI (foldDefsBits r))) (k : ℕ)
    (i : I) : (restBaseProgram b ps k).run i = b.run i + (((ps.take k).map fun p => p.run i).flatten).length := by
  simp only [restBaseProgram, addP_run, Program.comp_run, lengthFramedList_run, restListProgram_run]

variable {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin n → Fin q) → Prop}
  {lab : ℕ → (Fin n → Fin q) → Fin r} {pre : FoldDefs r}

/-- No definitions have the facts of the fold. -/
theorem PreFacts.nil (b : ℕ) : PreFacts op dom lab pre b [] :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **Consecutive parts with the facts of the fold at their starts give their concatenation the facts.** -/
theorem preFacts_restList : ∀ (ls : List (FoldDefs r)) (b : ℕ),
    (∀ k (hk : k < ls.length), PreFacts op dom lab pre (b + ((ls.take k).flatten).length) ls[k]) →
    PreFacts op dom lab pre b ls.flatten
  | [], b, _ => PreFacts.nil b
  | l :: ls, b, h => by
      rw [List.flatten_cons]
      have h₀ := h 0 (by simp)
      simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero, List.getElem_cons_zero] at h₀
      refine PreFacts.append h₀ (preFacts_restList ls (b + l.length) fun k hk => ?_)
      have e := h (k + 1) (by simp only [List.length_cons]; omega)
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ] at e
      rwa [Nat.add_assoc]

end Rest

end SymPlGH.Evaluation.Odd.Record
