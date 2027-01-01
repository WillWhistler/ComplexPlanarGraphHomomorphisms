module

public import SymPlGH.Even.Direct.Elim.ElimTypedSteps

/-!
# The initial nodes of the elimination in order for the typing

Lemmas 14.34 and 14.37 with Lemma 14.37.

A node without oracle values whose leaving runs carry no frame and whose runs off the frames have members of value `1`
is typed (`typedSt_of_reads`) when every such run types its segment at the lift before its letters, its position in
the row word read from the right lift: the read runs and the leaving runs are then typed outright, and there is no value
to type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **The lift before the run `i` of the port `k`** of a row read at the right lift `ρ`: the permutation of the runs
before it times the left lift of the port. -/
def runLift (row : List (ℕ × Bool)) (ρ : H) (k i : ℕ) : H :=
  wordPerm T.σ (segsLetters X.letterOf P ((portSegsW segs (row.getD k (0, false))).take i)) *
    rowPortLift T X ws addr row ρ k

/-- **A node without oracle values is typed** when its leaving runs carry no frame, its runs off the frames have
members of value `1` and each types its segment at the lift before it, at every right lift at which the leaves are read
at the twists of their occurrences and the start variables are the start readers of their labels. -/
theorem typedSt_of_reads (row : List (ℕ × Bool)) (x : NodeW R₀) (mk : StartMarks) (hturns : x.2.2.1 = [])
    (hleave : ∀ k i, RunIdx row x k i → ¬ RunEnt ent row k i → ¬ RunFrame x k i)
    (hone : ∀ k i, RunIdx row x k i → ¬ RunFrame x k i → ∀ leaf fr : ℕ → H,
      ((x.2.1.getD k []).getD i .one).eval leaf fr = 1)
    (hreads : ∀ (ρ : H) (leaf : ℕ → H), LeafAt T X ws x.1 ρ leaf → ReadsAt T X ws st mk x.1 ρ →
      ∀ k i, RunIdx row x k i → ¬ RunFrame x k i →
        TypesPort T X.letterOf st tw P ((portSegsW segs (row.getD k (0, false))).getD i (0, false))
          (runLift T X ws P segs addr row ρ k i)) :
    TypedSt T X ws wp st tw P segs addr ent rr row x mk := by
  intro ρ leaf fr hleaf hrd
  have hrun : ∀ k i, RunIdx row x k i → ¬ RunFrame x k i →
      StRun T X ws st tw P segs addr row x ρ leaf fr k i := by
    intro k i hki hf
    have h := hreads ρ leaf hleaf hrd k i hki hf
    unfold StRun SegTyped
    rw [hone k i hki hf leaf fr, mul_one]
    exact h
  refine ⟨fun k i hki _ hf => hrun k i hki hf, fun _ _ k i hki hne _ => hrun k i hki (hleave k i hki hne),
    fun _ t ht => ?_⟩
  rw [hturns] at ht
  cases ht

end Reads

end SymPlGH.Record.Direct
