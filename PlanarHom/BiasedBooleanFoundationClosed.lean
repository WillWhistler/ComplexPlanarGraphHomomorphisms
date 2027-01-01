/-
Adapted from `planar-homomorphisms-lean/PlanarHom/BiasedBooleanFoundationClosed.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.BiasedPositiveReduction
public import PlanarHom.BooleanTensorSourceAssembly

/-! The independently requested biased Boolean hardness foundation is inhabited
by the actual signed-NAND reduction, rather than assumed at the tensor boundary. -/

@[expose] public section

noncomputable section
namespace PlanarHom.BiasedPositiveHardness

/-- Closed foundation for every real-embedded finite coefficient field and its
actual basis-coded positive, symmetric, biased, nonsingular Boolean matrix. -/
theorem biasedBooleanFoundation : BooleanTensorSourceAssembly.BiasedBooleanFoundation := by
  intro K _ dimension basis B hs hpos hbias hdet
  exact promisedSharpPHard basis K.subtype B hs hpos hbias hdet

end PlanarHom.BiasedPositiveHardness
