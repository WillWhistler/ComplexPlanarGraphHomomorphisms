/-
Adapted from `planar-homomorphisms-lean/PlanarHom/CommonCubeChartBasicConsequences.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.CostedCommonCube
public import PlanarHom.CommonCubeChartBasicConsequences

/-! Public nonhardness yields the common Boolean-cube tensor form for
positive-definite, nonnegative matrices in the ordinary costed family. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.ClosedMatrixFamily
open PlanarHom.LogarithmicSupport
open PlanarHom.Boolean PlanarHom.CubeTensorExponential
open Classical

/-- Connected numerical support makes every Boolean factor in the common
cube coordinates strictly positive. The exact scalar, positive definiteness
and algebraicity are inherited from the `PlanarHom` source,
Proposition 4.8. -/
theorem costedConnectedPositiveTensor_of_publicNonhard
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (hne : ∃ H, Admissible L.ordinaryCostedFamily H)
    (hnot : ¬ IsTuringHard P)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (hpd : N.PosDef) (hnn : ∀ i j, 0 ≤ N i j)
    (hconn : (offDiagonalSupport N hpd.1).Connected) :
    ∃ d : ℕ, ∃ e : Fin q ≃ Cube d,
      ∃ γ : ℝ, ∃ A : Fin d → Matrix Bool Bool ℝ,
        0 < γ ∧ IsAlgebraic ℚ γ ∧
        (∀ r, (A r).PosDef ∧ (∀ i j, 0 < A r i j) ∧
          (∀ i j, IsAlgebraic ℚ (A r i j))) ∧
        Matrix.reindex e e N = γ • tensor A := by
  obtain ⟨W⟩ := ordinaryCostedFamily_commonCube_of_publicNonhard
    P L φ hM hw hunit hne hnot
  obtain ⟨he, hγ, hγalg, hf, hiff⟩ :=
    proposition48 L.ordinaryCostedFamily
      L.ordinaryCostedFamily_algebraic
      L.ordinaryCostedFamily_effective L.ordinaryCostedFamily_gadgets
      W.maximum W.admissible W.isMaximum W.positive_log W.graphIso
      N hN hpd hnn
  refine ⟨W.dimension, W.graphIso.toEquiv,
    N (W.graphIso.symm zeroColor) (W.graphIso.symm zeroColor),
    factorInCoordinates W.graphIso.toEquiv N,
    hγ, hγalg, ?_, ?_⟩
  · intro r
    exact ⟨(hf r).1, fun i j => (hiff.mp hconn) r i j,
      (hf r).2.2.1⟩
  · ext x y
    convert he (W.graphIso.symm x) (W.graphIso.symm y) using 1
    all_goals
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, PlanarHom.CubeTensorExponential.tensor]
    all_goals rfl

end SymPlGH.GHStatement
