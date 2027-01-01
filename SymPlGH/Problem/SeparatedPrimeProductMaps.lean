module

public import SymPlGH.Problem.ParallelInterpolationHardness
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Product recovery from one separated prime coordinate

The reverse interpolation uses a new prime absent
from the old entry-value group. A multiplicative valuation detecting
that prime reads its total exponent from a promoted edge product.
After this exponent is fixed, the old product is recovered by
cancellation. This module states the exact valuation resource and
connects the resulting collision invariant to the public GH reduction.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.ProductCompatibility
open PlanarHom.Complexity
open SymPlGH.Problem

variable {I K : Type} [Field K]

/-- Local prime separation asks only that no quotient of products of
old entries be a nontrivial power of the newly adjoined unit. It does
not require a valuation on every unit of the ambient field. -/
def ProductPrimeIndependent
    (base : I → Kˣ) (prime : Kˣ) : Prop :=
  ∀ first second : List I, ∀ n : ℤ,
    (first.map base).prod =
      (second.map base).prod * prime ^ n → n = 0

/-- Prime independence is preserved by an injective multiplicative
embedding of unit groups. -/
theorem ProductPrimeIndependent.map
    {L : Type} [Field L]
    (base : I → Kˣ) (prime : Kˣ)
    (map : Kˣ →* Lˣ) (hmap : Function.Injective map)
    (independent : ProductPrimeIndependent base prime) :
    ProductPrimeIndependent (fun i => map (base i))
      (map prime) := by
  intro first second n h
  apply independent first second n
  apply hmap
  rw [map_mul, map_zpow, map_list_prod, map_list_prod]
  simpa only [List.map_map, Function.comp_def] using h

end SymPlGH.GHStatement
