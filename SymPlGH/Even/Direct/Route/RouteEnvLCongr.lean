module

public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The environment of the walk at the lifts depends on the expansion only through its letters

Lemma 14.37 (Lemma 14.24): the environment of the walk at the lifts holds the
tokens and records of the expression, the tuple, the records at the lifts of its subterms and the permutations of the
words of the program, and the base. The records at the lifts read the expansion only through the permutations of the
input and output words of the subterms (`inPC_congr`, `outPC_congr`), the permutations of the words only through the
letters; and the program of the letters is not read by the value. So two expansions with the same letters, with any
letter programs, give one environment (`envLP_run_congr`): the environment at the expansion of the route at its table is
the environment at the kept table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB)

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {H : Type}
  [Group H] [Fintype H] [DecidableEq H] {d : ℕ} (TL : LiftedLetters R R₀.letters H)
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)

omit [Fintype H] [DecidableEq H] in
/-- The records at the lifts of the subterms depend on the expansion only through its letters. -/
theorem liftRecsOf_congr {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf) (ws : WordProgram)
    (y : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (v : ℕ), EvenProg.liftRecsOf TL X ws code act y c v =
      EvenProg.liftRecsOf TL X' ws code act y c v := by
  have hi := inPC_congr (T := TL) (ws := ws) h
  have ho := outPC_congr (T := TL) (ws := ws) h
  intro c
  induction c with
  | comp f g ihf ihg => intro v; simp only [EvenProg.liftRecsOf, EvenProg.liftRecOf, ihf, ihg, hi, ho]
  | tensor f g ihf ihg => intro v; simp only [EvenProg.liftRecsOf, EvenProg.liftRecOf, ihf, ihg, hi, ho]
  | select ls => intro v; rfl
  | _ => intro v; simp only [EvenProg.liftRecsOf, EvenProg.liftRecOf, hi, ho]

omit [Fintype H] [DecidableEq H] in
/-- The permutations of the words of a program depend on the expansion only through its letters. -/
theorem wordPermTable_congr {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
    (ws : WordProgram) : wordPermTable TL X ws = wordPermTable TL X' ws := by
  have hs : wordPermStep TL X = wordPermStep TL X' := by
    funext acc node
    cases node <;> simp only [wordPermStep, nodePerms, h]
  unfold wordPermTable
  rw [hs]

/-- **The environment of the walk at the lifts depends on the expansion only through its letters** (and not on the
program of the letters). -/
theorem envLP_run_congr {X X' : CompressedExpansion R₀.signature} (h : X.letterOf = X'.letterOf)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
    (letterP' : Program (ℕ × Bool) ℕ PB NB) (letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val)
    (c : CExpr R₀.signature) (P : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) :
    (EvenProg.envLP Tb LB Gl TL X letterP letter_run code act code₀).run (((c, P), y), b) =
      (EvenProg.envLP Tb LB Gl TL X' letterP' letter_run' code act code₀).run (((c, P), y), b) := by
  rw [EvenProg.envLP_run, EvenProg.envLP_run, liftRecsOf_congr TL code act h, wordPermTable_congr TL h]

end Congr

end SymPlGH.Record.Direct
