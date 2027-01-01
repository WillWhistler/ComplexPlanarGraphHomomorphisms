module

public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.GridClosureTies
public import SymPlGH.Problem.Positive.PositivePointFrameComponent
public import SymPlGH.Problem.Positive.PositiveFullRankCubeSample
public import SymPlGH.Problem.AllOnesFrameComponent
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import SymPlGH.Problem.ExactBinaryFrameClosure

/-!
# A single strict Ising seed in a mixed frame

A full-rank positive return supplies the rational uniform
contraction and the series identity in its original cube.
The return's coordinate weights may coincide.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube tensor tensor_diag tensor_pos W)
open SymPlGH.MixedTriangles SymPlGH.TwoSorted SymPlGH
open scoped Classical BigOperators Matrix

variable {d : ℕ}

/-- The normalized uniform rational Ising probe. -/
def uniformHalfIsingKernel (K : Type*) [Field K] (d : ℕ) : CubeMatrix d K :=
  fun x y => ∏ i : Fin d, if x i = y i then 1 else (1 / 2 : K)

/-- Its complex read keeps the original cube, including its bit numbering. -/
theorem uniformHalfIsingKernel_embed (F : ExactFieldPresentation) (x y : Cube d) :
    F.complexEmbedding (uniformHalfIsingKernel F.K d x y) = (tensor (fun _ => 1 / 2) x y : ℂ) := by
  unfold uniformHalfIsingKernel tensor
  simp only [map_prod,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases same : x i = y i <;> simp [same,W,map_ofNat]

end SymPlGH.IsingProbes
