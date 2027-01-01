module

public import SymPlGH.Problem.RotationWheelOriginalCut
public import SymPlGH.Problem.ThetaRayOrder

/-!
# Measured original rotation rows and their actual outgoing germs

A single restored wheel drawing carries the literal circle
directions of every original dart. The stored row reads those
directions on their actual endpoint circles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour

variable {V E : Type} {G : MultiGraph V E} [Fintype V] [Fintype E] [DecidableEq (Dart E)]
variable (R : RotationRows G)

private theorem measuredHeight_reads_center_direction
    {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    {v : V} (H : HostFanChart F (.inr v)) (a : HostDart G v) :
    measuredHeight R H a = height H.pole (normalizedFan F (spokeCenter a.val) 0) := by
  have read := H.realizes (centrePort R a) 0
  have noHit := H.gap (centrePort R a) 0
  exact congrArg Prod.snd (diskMap_injOn (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl)
    (read.trans (height_realizes H.pole_circle
      (normalizedFan_circle F (spokeCenter a.val) 0) noHit).symm))

/-- The actual drawing, the measured straight germs and the
stored rows all share the same original dart labels. The local
order may have either orientation at this stage. -/
theorem exists_originalDrawing_measuredGerms (plane : (rotationSystem R).planarEulerMeasure = 0) :
    ∃ (D : PlaneDrawing G) (ray : Dart E → Plane) (pole : V → Plane),
      (∀ a, rayLength (ray a) = 1 ∧ ray a ≠ pole (G.dartPair a).1 ∧
        StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (ray a)) ∧
      ∀ v, rayLength (pole v) = 1 ∧
        let n := (R.row v).length
        ∃ (rank : Fin n ≃ Fin n) (sorted : Fin n → ℝ),
          StrictMono sorted ∧
          (∀ i, sorted (rank i) = height (pole v) (ray ((R.row v).get i))) ∧
          (Function.Semiconj rank (finRotate n) (finRotate n) ∨
            Function.Semiconj rank (finRotate n) (finRotate n).symm) := by
  obtain ⟨_,_,_,fans,C,charts,reads⟩ := exists_labelled_clipping R plane
  let ray (a : Dart E) := normalizedFan fans (spokeCenter a) 0
  let pole (v : V) := (charts (.inr v)).pole
  refine ⟨originalDrawing R C,ray,pole,?_,?_⟩
  · intro a
    let v := (G.dartPair a).1
    let H := charts (.inr v)
    exact ⟨normalizedFan_circle fans (spokeCenter a) 0,H.gap (centrePort R ⟨a,rfl⟩) 0,
      originalDrawing_straightGerm R C a⟩
  · intro v
    obtain ⟨rank,sorted,increasing,exactHeights,turn⟩ := reads v
    refine ⟨(charts (.inr v)).pole_circle,rank,sorted,increasing,?_,turn⟩
    intro i
    exact (exactHeights i).trans (measuredHeight_reads_center_direction R (charts (.inr v)) (rowPort R v i))

end SymPlGH.Bridge.RotationWheel
