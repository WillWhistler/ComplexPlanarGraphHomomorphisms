module

public import SymPlGH.Problem.Positive.PositiveCrossSupportComponents
public import PlanarHom.NonnegativeSupportShapesBasic

/-!
# Exact certificate from a real bipartite support shape

The real support classification supplies a shore equivalence and a
positive rectangular matrix. The source language already contains
each matrix entry in a finite real number field. This module lifts the
real block equality to that field and records the resulting exact
certificate for the public support-component theorem.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open Classical
open SymPlGH.TwoSorted
open PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.NonnegativeSupportShapes

/-- The exact field lift of a real rectangular cross block. The source
field and colour relabelling are recorded alongside their value laws. -/
structure PositiveCrossBlockRealLift {q x y : ℕ}
    (Q : Presentation q) (V : Matrix (Fin x) (Fin y) ℝ) where
  d : ℕ
  source : IntermediateField ℚ ℝ
  basis : Module.Basis (Fin d) ℚ source
  block : Matrix (Fin x) (Fin y) source
  embedding : source →ₐ[ℚ] Q.field.K
  colours : Fin q ≃ Fin (x + y)
  realBlock : (fun i j => (block i j : ℝ)) = V
  table : ∀ i j,
    embedding (crossFin block (colours i) (colours j)) =
      Q.interaction.table i j

/-- Numerical shapes for which the positive cross-block theorem supplies
an evaluator. The bipartite case retains its actual shore equivalence. -/
inductive SeparatedSupportShape {C : Type}
    (M : Matrix C C ℝ) : Prop
  | positive (h : ∀ i j, 0 < M i j)
  | zero (h : ∀ i j, M i j = 0)
  | bipartite (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
      (e : C ≃ Fin x ⊕ Fin y)
      (V : Matrix (Fin x) (Fin y) ℝ)
      (hV : ∀ i j, 0 < V i j)
      (hM : Matrix.reindex e e M = double V)
      (hrows : ∀ i j, i ≠ j → ∀ t : ℝ,
        (fun k => V i k) ≠ t • (fun k => V j k))
      (hcols : ∀ i j, i ≠ j → ∀ t : ℝ,
        (fun k => V k i) ≠ t • (fun k => V k j))

end SymPlGH.GHStatement
