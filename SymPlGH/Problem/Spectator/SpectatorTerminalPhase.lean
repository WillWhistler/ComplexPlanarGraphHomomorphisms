module

public import SymPlGH.Problem.Spectator.SpectatorOpenFrame

/-!
# Spectator phases at the exposed twins

A pinned copy contributes its degree power. On the support of each
mark row this equals its residual-tag power at an even period.
An exposed twin is pinned instead of summed, so it removes its
factor two from the core normalization.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.Spectator
open scoped Classical BigOperators

noncomputable section

namespace Spectator

/-- A physical spin: a spin and a twin bit. -/
abbrev PhysicalSpin := Spin × Fin 2

/-- The surviving sign on the exposed twin coordinates at a fixed
ordered residual-tag word. -/
def terminalGauge {n period : ℕ} (tags : Fin n → Fin period) (a : Fin n → PhysicalSpin) : ℚ :=
  ∏ i, twinPhase (a i).1 (a i).2 ^ (tags i).val

end Spectator

namespace CyclicBoundaryGadget

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : CyclicBoundaryGadget R period word)

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted
