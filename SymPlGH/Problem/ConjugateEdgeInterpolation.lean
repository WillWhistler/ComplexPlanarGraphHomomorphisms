module

public import PlanarHom.ProductCompatibility

/-!
# Product compatibility for conjugate edge interpolation

At fixed length, applying a ring endomorphism to each edge factor
depends only on their product. This supplies the collision invariant
for exact parallel-edge interpolation, including zero entries.
-/

@[expose] public section

namespace SymPlGH.ConjugateInterpolation

open PlanarHom.ProductCompatibility

variable {K I : Type} [Field K]

/-- A ring endomorphism preserves every product collision, without a
nonzero or unimodularity assumption. -/
theorem compatible_ringHom (A : I → K) (conj : K →+* K) :
    Compatible A (conj ∘ A) := by
  intro xs ys _ _ _ heq
  calc
    (xs.map (conj ∘ A)).prod = conj ((xs.map A).prod) := by
      simp only [List.map_map, Function.comp_def, map_list_prod]
    _ = conj ((ys.map A).prod) := congrArg conj heq
    _ = (ys.map (conj ∘ A)).prod := by
      simp only [List.map_map, Function.comp_def, map_list_prod]

/-- The product-class maps required by the costed interpolation
preprocessor exist for conjugation on any fixed exact field. -/
theorem hasProductMaps_ringHom (A : I → K) (conj : K →+* K) :
    HasProductMaps A (conj ∘ A) :=
  hasProductMaps_of_compatible A (conj ∘ A)
    (compatible_ringHom A conj)

variable [DecidableEq K]

end SymPlGH.ConjugateInterpolation
