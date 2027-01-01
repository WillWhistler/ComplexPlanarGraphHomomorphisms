module

public import SymPlGH.Complexity.Structured.MalTsevFirstPinAvailableProgram
public import SymPlGH.Core.MalTsevOneRoundPinFrame

/-!
# Semantic contract of the physical first-pin availability list

The two-coordinate closure printer retains full rows in the
supplied relation and covers every coordinate value present under
the first-coordinate pin. This discharges the availability
hypotheses of the one-round frame theorem.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Each repeated physical projected-witness round retains a full
row in the preserved relation. -/
theorem malTsevProjectedWitnessRounds_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (indices : List ℕ) (fuel : ℕ)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ relation tuple)
    (row : List (Fin d))
    (hrow : row ∈ malTsevProjectedWitnessRounds
      default operation indices fuel rows) :
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple := by
  induction fuel generalizing rows with
  | zero => exact hrows row hrow
  | succ fuel ih =>
      apply ih
      · intro source hsource
        exact malTsevProjectedWitnessRound_sound
          default operation relation hpreserves indices
            rows hrows source hsource
      · exact hrow

end SymPlGH.Complexity.Structured
