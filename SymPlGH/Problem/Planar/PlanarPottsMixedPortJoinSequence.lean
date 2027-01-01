module

public import SymPlGH.Problem.Planar.PlanarPottsMixedPortJoin

/-!
# Finite mixed joins on a componentwise planar carrier

This trace permits cross-component bridge joins and same-face joins in
one schedule.  The final connectedness certificate is separate: before
all components have been bridged, there is no connected plane Potts input.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- A finite sequence of mixed port joins on a componentwise planar carrier, with the joined dart
    pairs at each stage. -/
structure MixedPortJoinSequence (darts steps : ℕ) where
  stage : ℕ → FixedPlanarPottsForestInput darts
  first : ℕ → Fin darts
  second : ℕ → Fin darts
  resource : ∀ i, i < steps →
    (stage i).JoinResource (first i) (second i)
  next : ∀ i, (hi : i < steps) →
    stage (i + 1) =
      (stage i).join (first i) (second i) (resource i hi)

namespace MixedPortJoinSequence

end MixedPortJoinSequence
end SymPlGH.Problem
