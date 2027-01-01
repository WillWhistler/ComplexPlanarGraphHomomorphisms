module

public import SymPlGH.Problem.ReplayStructuredPrograms
/-!
# Complete adaptive replay and natural recovery

After the last oracle answer of a charged run, the public one-query
strategy returns `none`. Its trace therefore stays fixed through any
larger round budget. At the source machine's polynomial charged-time
budget, the physical recovery program returns the exact count.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement

/-- Once the next-round function returns no query, all later answer
traces are identical. -/
theorem adaptiveAnswerTrace_add_of_none
    {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer)
    (input : List Bool) (rounds extra : ℕ)
    (hstop : next (input,
      adaptiveAnswerTrace next oracle input rounds) = none) :
    adaptiveAnswerTrace next oracle input (rounds + extra) =
      adaptiveAnswerTrace next oracle input rounds := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Nat.add_succ, adaptiveAnswerTrace]
      dsimp only
      rw [ih, hstop]

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

end SymPlGH.GHStatement
