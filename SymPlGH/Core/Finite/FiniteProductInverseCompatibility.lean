module

public import PlanarHom.ProductCompatibility

/-!
# Inverting a finite product alphabet

The fixed-field interpolation interface needs consistency on
equal-length products. Pointwise inversion preserves every product
collision, including the empty word and zero entries.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom.ProductCompatibility

variable {I K : Type} [Field K]

/-- A family is compatible with its pointwise inverse. -/
theorem inverse_product_compatible (a : I → K) :
    Compatible a (fun i => (a i)⁻¹) := by
  intro xs ys _ _ _ h
  simpa only [List.map_map, Function.comp_def, List.prod_inv] using
    congrArg Inv.inv h

/-- The inverse alphabet is compatible with the product maps of the alphabet. -/
theorem inverse_hasProductMaps (a : I → K) :
    HasProductMaps a (fun i => (a i)⁻¹) :=
  hasProductMaps_of_compatible a _ (inverse_product_compatible a)

end SymPlGH
