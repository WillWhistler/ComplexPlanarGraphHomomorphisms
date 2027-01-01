/-
Adapted from `planar-homomorphisms-lean/PlanarHom/AlgebraicMixedLanguage.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.FixedAlgebraicField
public import PlanarHom.PositiveUnaryPowerField
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.AlgebraicMixedAlphabet

/-! A single actual finite field for all fixed real-algebraic mixed constraints,
including a fixed finite auxiliary collection. No field depends on input graphs. -/

@[expose] public section

noncomputable section
namespace PlanarHom.AlgebraicMixedLanguage
open FixedAlgebraicField
variable {C I : Type} [Fintype C] [Fintype I] {bt ut : ℕ}

/-- The source product-map hypothesis descends to literal subfield entries. -/
theorem hasProductMaps_lift {J : Type} (F : IntermediateField ℚ ℝ)
    (A B : J → F)
    (h : ProductCompatibility.HasProductMaps (fun i => (A i : ℝ)) (fun i => (B i : ℝ))) :
    ProductCompatibility.HasProductMaps A B := by
  apply ProductCompatibility.hasProductMaps_of_compatible
  apply ProductCompatibility.compatible_of_field_embedding F.val.toRingHom
  exact ProductCompatibility.compatible_of_hasProductMaps _ _ h

end PlanarHom.AlgebraicMixedLanguage
