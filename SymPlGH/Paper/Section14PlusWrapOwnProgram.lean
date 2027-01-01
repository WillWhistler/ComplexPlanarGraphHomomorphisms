module

public import SymPlGH.Paper.Section14DecorationsOccProgram
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDiscs

/-! Programs for the own occurrence of a bend and its slot queries in the catalogue of Lemma 14.36. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Record (WKey wKeyB discSlotsL aoKey)
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natPairP natPairP_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run)

/-- The own occurrence at a cup or cap, given the leaf and its oriented node.
The port and offset vanish, so the orientation selects one of two constant suffixes. -/
def bendOwnP : Program (ℕ × ℕ × Bool) (ℕ × List (ℕ × ℕ) × ℕ)
    (prodBitEncoding NB (prodBitEncoding NB BB)) OccB :=
  let q := projectSecond NB (prodBitEncoding NB BB)
  let suf := ifProgram ((projectSecond NB BB).comp q)
    (natProgram (Nat.pair 0 (Nat.pair 0 1))) (natProgram (Nat.pair 0 (Nat.pair 0 0)))
  ((projectFirst NB BB).comp q).fanout
    ((constant _ _ []).fanout (natPairP (projectFirst _ _) suf))

theorem bendOwnP_run (o X : ℕ) (b : Bool) :
    bendOwnP.run (o, X, b) = (X, [], encB ⟨o, 0, 0, b⟩) := by
  cases b <;> simp only [bendOwnP, encB, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, natPairP_run, ifProgram_run, natProgram_run] <;> rfl

variable (Sl : Type) [Fintype Sl]

/-- Read the bijection of any occurrence at the fixed slots, using the catalogue encoding. -/
def occAoKeyP : Program (ℕ × List (ℕ × ℕ) × ℕ) (List (WKey × (Bool × ℕ × Sl))) OccB
    (listBitEncoding (prodBitEncoding wKeyB (prodBitEncoding BB (prodBitEncoding NB (finTypeBits Sl))))) :=
  let a := projectSecond (finTypeBits Sl) OccB
  let y := (projectFirst _ _).comp a
  let so := (projectSecond _ _).comp a
  let s := (projectFirst _ _).comp so
  let o := (projectSecond _ _).comp so
  mapWithProgram (constant OccB (listBitEncoding (finTypeBits Sl)) discSlotsL)
    (((natProgram 1).fanout (y.fanout (s.fanout (o.fanout (natProgram 0))))).fanout
      ((constant _ BB false).fanout ((natProgram 0).fanout (entProgram _))))

theorem occAoKeyP_run (a : ℕ × List (ℕ × ℕ) × ℕ) :
    (occAoKeyP Sl).run a = aoKey a := by
  simp only [occAoKeyP, aoKey, mapWithProgram_run, constant_run, Program.fanout_run,
    Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run, entProgram_run]

theorem bendAoKeyP_run (o X : ℕ) (b : Bool) :
    ((occAoKeyP Sl).comp bendOwnP).run (o, X, b) = aoKey (X, [], encB ⟨o, 0, 0, b⟩) := by
  rw [Program.comp_run, bendOwnP_run, occAoKeyP_run]

end SymPlGH.Paper.Decorations
