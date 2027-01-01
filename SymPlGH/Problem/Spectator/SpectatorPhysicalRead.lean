module

public import SymPlGH.Problem.Spectator.SpectatorExpandedPalette
public import SymPlGH.Problem.Spectator.SpectatorOpenRead
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue

/-!
# Contracting the physical spectator copies

An interior class sums its two copy phases at the actual degree.
A pinned copy contributes one degree power. The tag law makes every
odd-degree interior mask diagonal, so the contraction retains every
individual mark mask.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.Spectator
open scoped Classical BigOperators

noncomputable section

namespace Spectator

private def copyPhase (a : PhysicalSpin) : ℚ :=
  twinPhase a.1 a.2

private def pinScale (degree : ℕ) (pin : Option PhysicalSpin) : ℚ :=
  (pin.map (fun a => copyPhase a ^ degree / 2)).getD 1

end Spectator

namespace CyclicBoundaryGadget

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : CyclicBoundaryGadget R period word)

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted
