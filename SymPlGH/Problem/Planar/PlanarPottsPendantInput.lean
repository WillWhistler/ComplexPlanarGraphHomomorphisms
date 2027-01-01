module

public import SymPlGH.Problem.Planar.PlanarPottsPendantMapConnected
public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import Mathlib.Tactic

/-!
# Certified plane-map pendant insertion

The numbered insertion preserves well-formedness, connectedness, and
Euler characteristic, and it adds two darts. It therefore maps every
official connected plane-map input with a chosen dart to another
official input. Proper three-colouring counts double exactly.

The output is given by explicit finite rotation and pairing tables;
the polynomial-time TM2 printer for its public word is a separate
machine-level construction.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Statement

/-- A certified connected plane input with one new pendant edge at the
vertex incident to `site`. -/
def pendantPlanarPottsInput (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) : PlanarPottsInput :=
  ⟨pendantMapCode input.val site, by
    obtain ⟨hwell, hnonempty, hconnected, heuler⟩ := input.property
    exact ⟨pendantMapCode_wellFormed input.val hwell site,
      by simp,
      pendantMapCode_connected input.val hwell hconnected site,
      by rw [pendantMapCode_eulerCharacteristic input.val hwell site]; exact heuler⟩⟩

/-- Attaching a pendant adds two darts. -/
@[simp]
theorem pendantPlanarPottsInput_dartCount
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    (pendantPlanarPottsInput input site).val.dartCount =
      input.val.dartCount + 2 := rfl

end SymPlGH.Problem
