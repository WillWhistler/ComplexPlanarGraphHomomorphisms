module

public import SymPlGH.Problem.Spectator.SpectatorTerminalPhase
public import SymPlGH.Problem.TwoSorted.TwoSortedMomentBoundaryFrames

/-!
# Finite open rays with the spectator

Finite left-and-right spin sets give finitely many signed patterns at
each ordered boundary. Multiplying by one of these patterns is a fixed
linear map of the base tensor, so finite base rays give finite product
rays at the same residual-tag word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.Spectator SymPlGH
open scoped Classical BigOperators

noncomputable section

private def signedValue (K : Type) [Field K] (code : Fin 3) : K :=
  if code = 0 then 0 else if code = 1 then 1 else -1

namespace CyclicBoundaryGadget

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- Boundary spins of the spectator. -/
abbrev SpectatorBoundary (n : ℕ) := Fin n → PhysicalSpin
/-- Boundary data of the product: colours and spectator spins. -/
abbrev SpectatorProductBoundary (l r n : ℕ) := (Fin n → Fin l ⊕ Fin r) × SpectatorBoundary n

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted
