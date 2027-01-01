/-
Adapted from `planar-homomorphisms-lean/PlanarHom/PositiveIsingFoundationClosed.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.BooleanTensorEasyAssembly
public import PlanarHom.FKTIsingTractability

/-! The Fisher/FKT algorithm gives the positive zero-field Ising foundation
with computed orientation and calibration in each fixed number field. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.BooleanTensorEasyAssembly

theorem positiveIsingFoundation : PositiveIsingFoundation := by
  intro K hfinite dimension basis ρ hρ
  exact FKTIsingMachines.ising_inFP_of_pos basis K.val.toRingHom ρ hρ

end PlanarHom.BooleanTensorEasyAssembly
