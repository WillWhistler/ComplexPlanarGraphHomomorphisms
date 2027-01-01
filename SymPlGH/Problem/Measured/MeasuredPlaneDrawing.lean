module

public import SymPlGH.Problem.Measured.MeasuredRotationPowers
public import SymPlGH.Problem.RotationWheelMeasuredGerms

/-!
# Keep the measured ranks on one original plane drawing

The rows are attached to the actual germ directions at each
literal port. This lets geometric links compare two rows without
changing the underlying drawing or its named points.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry SymPlGH.Bridge.RotationContour

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]

/-- A drawing with exact measured heights for each literal rotation row. -/
structure MeasuredPlaneDrawing (R : RotationRows G) where
  drawing : PlaneDrawing G
  ray : Dart E → Plane
  pole : V → Plane
  unit : ∀ a, rayLength (ray a) = 1
  away : ∀ a, ray a ≠ pole (G.dartPair a).1
  germ : ∀ a, StraightGerm (drawing.dartPath a) (drawing.point (G.dartPair a).1) (ray a)
  poleCircle : ∀ v, rayLength (pole v) = 1
  row : ∀ v, MeasuredRotationRow R (fun a => height (pole (G.dartPair a).1) (ray a)) v

/-- The measured height of a dart. -/
abbrev MeasuredPlaneDrawing.dartHeight {R : RotationRows G} (D : MeasuredPlaneDrawing R) (a : Dart E) : ℝ :=
  height (D.pole (G.dartPair a).1) (D.ray a)

/-- Realize the exact printed rows in one measured plane drawing. -/
theorem exists_measuredPlaneDrawing [Fintype V] [Fintype E] (R : RotationRows G)
    (plane : (rotationSystem R).planarEulerMeasure = 0) : Nonempty (MeasuredPlaneDrawing R) := by
  obtain ⟨D,ray,pole,atDart,atVertex⟩ := exists_originalDrawing_measuredGerms R plane
  have rankExists (v : V) : Nonempty (MeasuredRotationRow R (fun a => height (pole (G.dartPair a).1) (ray a)) v) := by
    obtain ⟨_,rank,sorted,ascending,exactRead,turn⟩ := atVertex v
    refine ⟨⟨rank,sorted,ascending,fun i => ?_,turn⟩⟩
    have owner := (R.mem v ((R.row v).get i)).mp (List.get_mem _ i)
    rw [owner]
    exact exactRead i
  exact ⟨⟨D,ray,pole,fun a => (atDart a).1,fun a => (atDart a).2.1,fun a => (atDart a).2.2,
    fun v => (atVertex v).1,fun v => Classical.choice (rankExists v)⟩⟩

end SymPlGH.Bridge.RotationWheel
