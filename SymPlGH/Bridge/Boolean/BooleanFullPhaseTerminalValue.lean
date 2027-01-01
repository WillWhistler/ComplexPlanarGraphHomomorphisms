module

public import SymPlGH.Complexity.Structured.GaussianPairBlockProduct
public import SymPlGH.Core.Boolean.BooleanModFourOrthogonalSum

/-!
# Value of a supplied zero-polar Boolean terminal table

At the terminal state of full-phase elimination, a represented
mod-four quadratic phase has no mixed polar terms. The checked
Gaussian-pair product of its unary tags is then its exact finite
Boolean sum. The representation of the physical terminal table by the
original quadratic phase is an explicit premise; proving it through
the costed pivot loop remains separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- A supplied terminal representation and zero polar matrix make
the source phase sum equal the costed Gaussian-pair unary product. -/
theorem BooleanModFourQuadratic.terminal_gaussian_pair_value
    {I : Type*} [Fintype I]
    (Q : BooleanModFourQuadratic C)
    (basis : I → V)
    (phases : I → Fin 4)
    (hpolar : ∀ i j, C (basis i) (basis j) = 0)
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (ι : K) (hι : ι ^ 2 = -1) :
    (∑ bits : I → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      gaussianPairValue ι
        (gaussianBlockProduct
          (Finset.univ.toList.map phases) []) := by
  have hsum :
      (∑ bits : I → Bool,
        fourthPhase ι
          (Q (∑ i, boolToF2 (bits i) • basis i))) =
        ∏ i, (1 + fourthPhase ι (Q (basis i))) := by
    simpa only using Q.orthogonal_boolean_sum ι hι basis
      (by intro i j _; exact hpolar i j)
  calc
    _ = ∏ i, (1 + fourthPhase ι (Q (basis i))) := hsum
    _ = gaussianPairValue ι
        (gaussianBlockProduct
          (Finset.univ.toList.map phases) []) := by
      rw [gaussianBlockProduct_value ι hι]
      simp only [List.map_map, List.map_nil,
        List.prod_nil, mul_one]
      rw [Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Function.comp_def, hphases i]

end SymPlGH.Bridge
