/-
Copied from `planar-homomorphisms-lean/PlanarHom/MainDichotomiesClosed.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.PositivePottsFoundationClosed
public import PlanarHom.MainDichotomyFinalAssembly

/-! Algebraic Theorems 1.1 and 1.3 for the row quotient, weights,
and ordinary planar-input promises. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.MainDichotomyScope
open AlgebraicProductInterpolation.RealLanguage

theorem theorem11 : Theorem11Statement := theorem11Statement_of_potts positivePottsFoundation

theorem theorem13 : Theorem13Statement := theorem13Statement_of_potts positivePottsFoundation

end PlanarHom.MainDichotomyScope
