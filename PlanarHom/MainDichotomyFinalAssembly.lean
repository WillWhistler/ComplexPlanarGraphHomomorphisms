/-
Adapted from `planar-homomorphisms-lean/PlanarHom/MainDichotomyFinalAssembly.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.MainStructuralDichotomyConditional
public import PlanarHom.MainWeightedDichotomyConditional
public import PlanarHom.MainDichotomyScope
public import PlanarHom.PositiveIsingFoundationClosed

/-! Main nonnegative planar-homomorphism dichotomy under a positive-Potts
hardness premise. The Ising evaluator is instantiated by the Fisher/FKT proof. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open Complexity Structures BooleanTensorEasyAssembly
variable {q : ℕ}

theorem nonnegative_class_inFP (L : RealLanguage q 1 0)
    (hunit : ∀i,L.weights i=1) (h : NonnegativeClass (L.matrices 0)) :
    L.problem.InFP := L.nonnegative_class_inFP_of_ising positiveIsingFoundation hunit h

theorem positive_vertex_weight_class_inFP (L : RealLanguage q 1 0)
    (hs : ∀i j,L.matrices 0 i j=L.matrices 0 j i)
    (h : PositiveVertexWeightClass (L.matrices 0) L.weights hs) :
    L.problem.InFP := L.positive_vertex_weight_class_inFP_of_ising positiveIsingFoundation hs h

theorem theorem11_of_potts (hPotts : PositivePottsFoundation) (L : RealLanguage q 1 0)
    (hunit : ∀i,L.weights i=1) (hs : ∀i j,L.matrices 0 i j=L.matrices 0 j i)
    (hnn : ∀i j,0≤L.matrices 0 i j) :
    (NonnegativeClass (L.matrices 0) → L.problem.InFP) ∧
    (¬NonnegativeClass (L.matrices 0) → PromisedSharpPHard L.problem) :=
  L.theorem11_of_potts_ising hPotts positiveIsingFoundation hunit hs hnn

theorem theorem13_of_potts (hPotts : PositivePottsFoundation) (L : RealLanguage q 1 0)
    (hs : ∀i j,L.matrices 0 i j=L.matrices 0 j i)
    (hnn : ∀i j,0≤L.matrices 0 i j) (hw : ∀i,0<L.weights i) :
    (PositiveVertexWeightClass (L.matrices 0) L.weights hs → L.problem.InFP) ∧
    (¬PositiveVertexWeightClass (L.matrices 0) L.weights hs → PromisedSharpPHard L.problem) :=
  L.theorem13_of_potts_ising hPotts positiveIsingFoundation hs hnn hw

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
namespace PlanarHom.MainDichotomyScope
open AlgebraicProductInterpolation.RealLanguage

theorem theorem11Statement_of_potts (hPotts : PositivePottsFoundation) : Theorem11Statement := by
  intro q L hunit hs hnn
  exact L.theorem11_of_potts hPotts hunit hs hnn

theorem theorem13Statement_of_potts (hPotts : PositivePottsFoundation) : Theorem13Statement := by
  intro q L hs hnn hw
  exact L.theorem13_of_potts hPotts hs hnn hw

end PlanarHom.MainDichotomyScope
