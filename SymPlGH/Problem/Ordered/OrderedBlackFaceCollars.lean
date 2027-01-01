module

public import SymPlGH.Problem.Ordered.OrderedDisplacedBlackDiscs
public import SymPlGH.Problem.AlternatingFaceOrbitClock

/-!
# Ordered occurrence collars for all black faces of the original drawing

Each black face has its own closed disk and the full marked corner row
on the original orbit. The original axis ports stay exposed. Repeated
visits to a vertex keep distinct radial leads and distinct rim marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open Set unitInterval Function Equiv.Perm

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

/-- The positive black disks, with their original names, and their exact
ordered access from the fixed measured drawing. -/
def OrderedBlackFaceCollars (M : MeasuredPlaneDrawing R) (black : Dart E → Bool) : Prop :=
    let P := R.rotation * reversePerm E
    let step := alternatingBoundaryStep P
    ∃ A : PlaneDrawing (permutationArrows step),
      Disjoint A.support M.drawing.support ∧
      let arrive (a : Dart E) := M.drawing.point (G.dartPair ((reversePerm E) a)).1
      ∃ (lead : ∀ a : Dart E, Path (arrive a) (A.curve (a,true) PlaneDrawing.half))
        (H : DisplacedBlackOrbit P black → Plane ≃ₜ Plane),
        Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) ∧
        Pairwise (fun o p => Disjoint (homeomorphicClosedDisk (H o)) (homeomorphicClosedDisk (H p))) ∧
        (∀ o, Disjoint (homeomorphicClosedDisk (H o)) M.drawing.support ∧
          ∀ p ∈ homeomorphicClosedDisk (H o), 0 < p.2) ∧
        (∀ a (t : I), black a = true → 0 < (t : ℝ) → 0 < (lead a t).2) ∧
        (∀ a (t : I), t < 1 → ∀ o, lead a t ∉ homeomorphicClosedDisk (H o)) ∧
        ∀ (a : Dart E) (dark : black a = true),
          ∃ (f : ℝ → Plane) (time : Fin (minimalPeriod P a) → ℝ),
            ContinuousOn f unitInterval ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) ∧
            f '' unitInterval = H (displacedBlackOrbitAt P black a dark) '' Metric.sphere (0 : Plane) 1 ∧
            StrictMono time ∧ (∀ i, time i ∈ Ioo 0 1) ∧
            ∀ (i : Fin (minimalPeriod P a)), f (time i) = lead ((P^[i.val]) a) 1

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
