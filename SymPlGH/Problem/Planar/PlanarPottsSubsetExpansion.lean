module

public import SymPlGH.Problem.Planar.PlanarPottsAnyColourPolynomial
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Edge-subset expansion of the planar Potts spin polynomial

The `q`-state spin sum expands into one term per subset of the public
map's undirected edges. The coefficient counts colourings constant
around vertices and on every selected edge. This is the finite
Fortuin–Kasteleyn expansion before replacing that coefficient by a
power of `q` indexed by the selected subgraph's components.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open Polynomial

/-- The colourings constant along every selected edge and around
every original vertex. -/
def PottsSubsetCompatible (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (colour : Fin input.val.dartCount → Fin q) : Prop :=
  (∀ dart, colour (input.val.rotation dart) = colour dart) ∧
    (∀ dart ∈ selected,
      colour (input.val.pairing dart) = colour dart)

instance (q : ℕ) (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (colour : Fin input.val.dartCount → Fin q) :
    Decidable (PottsSubsetCompatible q input selected colour) := by
  unfold PottsSubsetCompatible
  infer_instance

end SymPlGH.Problem
