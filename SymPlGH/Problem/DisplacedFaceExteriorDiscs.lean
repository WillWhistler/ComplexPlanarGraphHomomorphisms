module

public import SymPlGH.Problem.InvertedDisplacedFaceLeads
public import SymPlGH.Problem.AlternatingFaceOrbitClock
public import SymPlGH.Problem.Ordered.OrderedDisplacedBlackDiscs

/-!
# Displaced face discs after the same-chart inversion

Every corner is approached from the one unbounded component. Its
literal orbit contour therefore bounds a disk disjoint from the
transported source and every open corner lead.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Function Equiv.Perm

variable {A : Type} [Finite A] (P : Equiv.Perm A)

abbrev DisplacedFaceExteriorDiscs.step := alternatingBoundaryStep P
open DisplacedFaceExteriorDiscs

/-- An accessible family of displaced orbit contours has disjoint
closed fills in the complement of the common exterior. -/
theorem exists_displacedOrbitDiscs_ofExterior (D : PlaneDrawing (permutationArrows (step P)))
    {U : Set Plane} (pre : IsPreconnected U) (unbounded : ¬ Bornology.IsBounded U)
    (outside : Disjoint U D.support) {source : A → Plane}
    (lead : ∀ a, Path (source a) (D.curve (a,true) PlaneDrawing.half))
    (openLead : ∀ a t, t < 1 → lead a t ∈ U) :
    ∃ H : PermutationOrbit (step P) → Plane ≃ₜ Plane,
      (∀ o, H o '' Metric.sphere (0 : Plane) 1 = permutationOrbitCarrier (step P) D o) ∧
      Pairwise (fun o p => Disjoint (homeomorphicClosedDisk (H o)) (homeomorphicClosedDisk (H p))) ∧
      ∀ o, Disjoint U (homeomorphicClosedDisk (H o)) := by
  let B := permutationOrbitCarrier (step P) D
  have sub (o : PermutationOrbit (step P)) : B o ⊆ D.support := by
    intro z hz
    rw [← iUnion_permutationOrbitCarrier (step P) D]
    exact mem_iUnion.mpr ⟨o,hz⟩
  have chart (o : PermutationOrbit (step P)) : ∃ H : Plane ≃ₜ Plane, H '' Metric.sphere (0 : Plane) 1 = B o :=
    exists_ambientDiskChart_of_loop (exists_permutationOrbitCarrierLoop (step P) D o)
  choose H row using chart
  have near (a : A) : lead a 1 ∈ closure U := by
    have close : (1 : I) ∈ closure (Iio (1 : I)) := by
      rw [closure_Iio' (a := (1 : I)) ⟨0,by norm_num⟩]
      exact Set.mem_Iic.mpr le_rfl
    have along : lead a '' Iio (1 : I) ⊆ U := by
      rintro _ ⟨t,early,rfl⟩
      exact openLead a t early
    exact closure_mono along (mem_closure_image (lead a).continuous.continuousAt close)
  have meet (o : PermutationOrbit (step P)) :
      (H o '' Metric.sphere (0 : Plane) 1 ∩ closure U).Nonempty := by
    rw [row]
    induction o using Quotient.inductionOn with
    | h b =>
      rcases b with ⟨a,s⟩
      refine ⟨lead a 1,?_,near a⟩
      rw [Path.target]
      apply D.curve_mem_selectedImage (permutationOrbitSubgraph _ _)
      cases s
      · exact Quotient.sound ((show step P (a,false) = (a,true) from rfl) ▸ SameCycle.rfl.apply_left)
      · rfl
  have clear (o : PermutationOrbit (step P)) : Disjoint U (H o '' Metric.sphere (0 : Plane) 1) := by
    rw [row]
    exact outside.mono_right (sub o)
  have disjointRims : Pairwise (fun o p : PermutationOrbit (step P) =>
      Disjoint (H o '' Metric.sphere (0 : Plane) 1) (H p '' Metric.sphere (0 : Plane) 1)) := by
    intro o p ne
    first | rw [row,row] | (rw [row]; dsimp only; rw [row])
    exact pairwise_disjoint_permutationOrbitCarrier (step P) D ne
  exact ⟨H,row,pairwise_disjoint_homeomorphicClosedDisk_of_commonExterior H pre unbounded disjointRims clear meet,
    fun o => disjoint_homeomorphicClosedDisk_of_unboundedRegion (H o) pre unbounded (clear o)⟩

end PlanarHom.MultiGraph

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open Set unitInterval Function Equiv.Perm

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G} (M : MeasuredPlaneDrawing R)

local notation "face" => R.rotation * reversePerm E

/-- Actual disjoint fills and ordered old corner visits from one
chosen original corner of one forward polygonal source. -/
theorem exists_displacedFaceDiscs_atCorner (d : PolygonalDrawing G) (same : d.drawing = M.drawing)
    (forward : ∀ v, (M.row v).Forward) (connected : IsPreconnected M.drawing.support)
    (root : Dart E) :
    ∃ (pole : Plane) (safe : pole ∉ M.drawing.support)
      (A : PlaneDrawing (permutationArrows (alternatingBoundaryStep face))),
      let fresh := M.drawing.invertAbout pole safe
      let arrive (a : Dart E) := fresh.point (G.dartPair ((reversePerm E) a)).1
      ∃ (lead : ∀ a, Path (arrive a) (A.curve (a,true) PlaneDrawing.half))
        (H : PermutationOrbit (alternatingBoundaryStep face) → Plane ≃ₜ Plane),
        Disjoint A.support fresh.support ∧
        Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) ∧
        Pairwise (fun o p => Disjoint (homeomorphicClosedDisk (H o)) (homeomorphicClosedDisk (H p))) ∧
        (∀ o, Disjoint (homeomorphicClosedDisk (H o)) fresh.support) ∧
        (∀ a (t : I), t < 1 → ∀ o, lead a t ∉ homeomorphicClosedDisk (H o)) ∧
        (∀ a t, Inside t → lead a t ∉ fresh.support) ∧
        (∀ a, Function.Injective (lead a)) ∧
        ∀ a : Dart E,
          ∃ (f : ℝ → Plane) (time : Fin (minimalPeriod face a) → ℝ),
            ContinuousOn f unitInterval ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) ∧
            f '' unitInterval = H (Quotient.mk (SameCycle.setoid (alternatingBoundaryStep face)) (a,true)) ''
              Metric.sphere (0 : Plane) 1 ∧
            StrictMono time ∧ (∀ i, time i ∈ Ioo 0 1) ∧
            ∀ i : Fin (minimalPeriod face a), f (time i) = lead (face^[i.val] a) 1 := by
  obtain ⟨pole,safe,A,lead,U,pre,unbounded,off,oldIn,leadIn,clear,simple,separate⟩ :=
    M.exists_displacedFaceExterior d same forward connected root
  obtain ⟨H,chart,apart,avoid⟩ := exists_displacedOrbitDiscs_ofExterior face A pre unbounded off lead leadIn
  refine ⟨pole,safe,A,lead,H,(off.mono_left oldIn).symm,separate,apart,
    (fun o => ((avoid o).mono_left oldIn).symm),?_,clear,simple,?_⟩
  · intro a t early o hit
    exact Set.disjoint_left.mp (avoid o) (leadIn a t early) hit
  · intro a
    obtain ⟨f,time,continuous,closed,simple,rim,increasing,inside,atTip⟩ :=
      exists_alternatingBoundaryLoop_withCorners face A a
    refine ⟨f,time,continuous,closed,simple,?_,increasing,inside,?_⟩
    · have named : (Quotient.mk (SameCycle.setoid (alternatingBoundaryStep face)) (a,false) :
          PermutationOrbit (alternatingBoundaryStep face)) =
            Quotient.mk (SameCycle.setoid (alternatingBoundaryStep face)) (a,true) := by
        apply Quotient.sound
        have next : (alternatingBoundaryStep face) (a,false) = (a,true) := rfl
        rw [← next]
        exact SameCycle.rfl.apply_right
      first | rw [chart,← named,permutationOrbitCarrier_mk_eq] | (rw [chart]; dsimp only; rw [← named, permutationOrbitCarrier_mk_eq])
      exact rim
    · intro i
      exact (atTip i).trans (lead (face^[i.val] a)).target.symm

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
