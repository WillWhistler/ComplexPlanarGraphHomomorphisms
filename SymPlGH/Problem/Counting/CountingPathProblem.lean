module

public import SymPlGH.Problem.Counting.CountingPathVerifierCorrect
public import SymPlGH.Problem.Counting.CountingProgramCodecs

/-!
# The path-counting problem of a presentation

The graph evaluator from counting, for Theorem 39.5. The witness test on raw words is a structured program
(`acceptWordProgram`), so it defines a counting problem of the public model with witnesses of `|x| * c` bits
(`pathCountingProblem`). At the input words of a multigraph for coordinate `j` and the two parities, the difference
of the counts is `D₀ D ^ l` times the coordinate `j` of the value (`scaled_coordinate_eq_count_sub`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {q : ℕ} (P : Presentation q)

/-- **The witness test on raw words, as a structured program.** -/
def acceptWordProgram (c : ℕ) :
    Program (List Bool × List Bool) Bool (prodBitEncoding bitstringEncoding bitstringEncoding) boolBitEncoding :=
  ((acceptPhysCore P).comp (inputFieldsProgram.parallel (witnessValuesProgram c))).transport
    (fun xw => acceptWord P c xw.1 xw.2) (by
      rintro ⟨x, w⟩
      rw [Program.comp_run, Program.parallel_run, inputFieldsProgram_run, witnessValuesProgram_run,
        acceptPhysCore_run, acceptPhys_eq]
      rfl)

/-- **The path-counting problem of the presentation.** -/
def pathCountingProblem : CountingProblem :=
  CountingProblem.ofProgram (Polynomial.X * Polynomial.C (witnessWidth P)) (acceptWordProgram P (witnessWidth P))

theorem pathCountingProblem_count (x : List Bool) :
    (pathCountingProblem P).count x =
      ∑ w : Fin (x.length * witnessWidth P) → Bool,
        (if acceptWord P (witnessWidth P) x (List.ofFn w) then 1 else 0 : ℕ) := by
  rw [pathCountingProblem, CountingProblem.ofProgram_count]
  exact sum_ofFn_cast (by simp) (fun w => if (acceptWordProgram P (witnessWidth P)).run (x, w) then 1 else 0)

/-- **The scaled coordinate of the value at a multigraph as a difference of two counts.** -/
theorem scaled_coordinate_eq_count_sub (n l : ℕ) (src dst : Fin l → Fin n) (j : Fin P.field.dimension) :
    (unitScale P : ℚ) * (tableScale P : ℚ) ^ l * P.field.coordinates (graphValue P n l src dst) j =
      (((pathCountingProblem P).count (graphWord P n l src dst j 0) : ℤ) -
        ((pathCountingProblem P).count (graphWord P n l src dst j 1) : ℤ) : ℤ) := by
  rw [scaled_coordinate_graphValue, pathCountingProblem_count, pathCountingProblem_count,
    count_acceptWord_sub]

end SymPlGH.GHStatement.CountingEvaluation
