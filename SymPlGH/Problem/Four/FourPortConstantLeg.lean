module

public import SymPlGH.Problem.Four.FourPortPlacedCayley

/-!
# Constant-leg restrictions under one four-port letter

A phase fixes all indices. A pair fixes the indices at its two
other ports. The action at a fixed port preserves the equations
that set the Fourier column to zero on a constant leg.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K : Type} [Field K]

variable {G : Type}

/-- The bit at this port is constant within each tie group. -/
def IsTiedFourPortLeg {d : ℕ} (group : Fin d → G) (j : Fin 4) (s : Fin d → Cube 4) : Prop :=
  ∃ bits : G → Bool, ∀ i, s i j = bits (group i)

/-- The vector vanishes whenever leg `j` is tied. -/
def VanishesAtTiedFourPortLeg {d : ℕ} (group : Fin d → G) (j : Fin 4)
    (v : (Fin d → Cube 4) → K) : Prop :=
  ∀ s, IsTiedFourPortLeg group j s → v s = 0

end SymPlGH.SheetSelector
