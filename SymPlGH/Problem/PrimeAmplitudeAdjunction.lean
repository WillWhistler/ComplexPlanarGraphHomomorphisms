module

public import SymPlGH.Problem.ScaledPrimeAmplitudeProductMaps
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch

/-!
# Laurent unary adjunction from a paid prime amplitude

The source unary is a scaled prime product on its permitted support.
Its compatible Laurent replacements are available by exact
interpolation in the same number field. Every old table and
placement policy is retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Core
open SymPlGH.Reduction.Exact

/-- Inverting each specialized generator inverts the resulting
Laurent side amplitude. -/
theorem laurentAmplitude_inverse
    {J K : Type} [Fintype J] [Field K]
    (v : J → Multiplicative ℤ) (z : J → Kˣ) :
    (∏ j : J, ((z j)⁻¹ : Kˣ).val ^ (v j).toAdd) =
      (∏ j : J, (z j : K) ^ (v j).toAdd)⁻¹ := by
  simp only [← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, inv_zpow,
    Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

end SymPlGH.GHStatement
