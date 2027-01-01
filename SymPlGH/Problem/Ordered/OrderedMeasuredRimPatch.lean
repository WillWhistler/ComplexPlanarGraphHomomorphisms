module

public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.Ordered.OrderedCirclePlacement
public import SymPlGH.Problem.Ordered.OrderedPortPrivateHeight
public import PlanarHom.PlaneDrawingTwoPrivateBoundaryGluing

/-!
# Place an ordered patch at measured rim times

The drawing uses the literal points of the given chart. Only
the named boundary vertices can meet the rim. The exterior
can be welded at those same port names without moving any
retained point or reparametrizing any exterior curve.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open Set unitInterval

variable {V E : Type} {n : ℕ} {G : MultiGraph V E} {ports : Fin n ↪ V}
  (P : OrderedPortDrawing G ports)

include P in
/-- A prescribed ordered cut on the actual chart is enough to
place the full graph realization, with precisely these contacts. -/
theorem exists_placed_at_roundRimTimes (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin n → I)
    (live : ∀ i, Inside (time i)) (ordered : StrictMono time) :
    ∃ placed : PlaneDrawing G,
      (∀ i, placed.point (ports i) = roundRimTraversal H base (time i)) ∧
      (∀ v, placed.point v ∈ homeomorphicClosedDisk H) ∧
      (∀ v ∉ range ports, placed.point v ∈ interior (homeomorphicClosedDisk H)) ∧
      (∀ e t, Inside t → placed.curve e t ∈ interior (homeomorphicClosedDisk H)) ∧
      placed.support ∩ frontier (homeomorphicClosedDisk H) = range (roundRimTraversal H base ∘ time) := by
  let pole := Complex.equivRealProdCLM (base : ℂ)
  let direction (t : I) := Complex.equivRealProdCLM ((base * Circle.exp (2*Real.pi*(t : ℝ)) : Circle) : ℂ)
  obtain ⟨unit,unitDir,away,orderDir⟩ := roundTurn_cayley_height base
  obtain ⟨strict,_,privateHeight⟩ := P.exists_drawing_privateHeight
  obtain ⟨draw,vertices,curves,read,strictVertices⟩ :=
    strict.exists_placed_on_circle_preserving_height 0 pole (radius := 1) zero_lt_one unit
      (direction ∘ time) (fun _ => unitDir _) (fun i => away _ (live i))
      (fun i j less => (orderDir _ _ (live i) (live j)).mp (ordered less))
  let chart := roundDiskChart H
  let placed := HardcoreLogicGadgets.mapPlaneDrawing draw ⟨chart,chart.continuous⟩ chart.injective
  have portal (i : Fin n) : placed.point (ports i) = roundRimTraversal H base (time i) := by
    change chart (draw.point (ports i)) = chart (direction (time i))
    rw [read]
    congr 1
    simp only [Function.comp_apply,MultiGraph.placeInBall,Prod.fst_zero,Prod.snd_zero,one_mul,zero_add,Prod.mk.eta]
  have inDisk (v : V) : placed.point v ∈ homeomorphicClosedDisk H := by
    rw [roundDiskChart_mem_closedDisk]
    change rayLength (chart.symm (chart (draw.point v))) ≤ 1
    rw [chart.symm_apply_apply]
    have fit := vertices v
    exact sub_zero (draw.point v) ▸ (show rayLength (draw.point v - 0) ≤ 1 from fit)
  have privateIn (v : V) (off : v ∉ range ports) : placed.point v ∈ interior (homeomorphicClosedDisk H) := by
    rw [roundDiskChart_mem_interior]
    change rayLength (chart.symm (chart (draw.point v))) < 1
    rw [chart.symm_apply_apply]
    simpa only [sub_zero] using strictVertices v (privateHeight v off)
  have curveIn (e : E) (t : I) (proper : Inside t) :
      placed.curve e t ∈ interior (homeomorphicClosedDisk H) := by
    rw [roundDiskChart_mem_interior]
    change rayLength (chart.symm (chart (draw.curve e t))) < 1
    rw [chart.symm_apply_apply]
    simpa only [sub_zero] using curves e t proper
  refine ⟨placed,portal,inDisk,privateIn,curveIn,?_⟩
  have frontierPoint (v : V) (on : placed.point v ∈ frontier (homeomorphicClosedDisk H)) :
      placed.point v ∈ range (roundRimTraversal H base ∘ time) := by
    by_contra off
    apply on.2
    apply privateIn
    rintro ⟨i,rfl⟩
    exact off ⟨i,(portal i).symm⟩
  apply Set.Subset.antisymm
  · rintro x ⟨(⟨v,rfl⟩ | hit),rim⟩
    · exact frontierPoint v rim
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hit
      rcases eq_or_ne t 0 with rfl | nonzero
      · rw [placed.curve_zero] at rim ⊢
        exact frontierPoint _ rim
      rcases eq_or_ne t 1 with rfl | nonone
      · rw [placed.curve_one] at rim ⊢
        exact frontierPoint _ rim
      exact (rim.2 (curveIn e t (PlaneDrawing.inside_of_ne_endpoints nonzero nonone))).elim
  · rintro x ⟨i,rfl⟩
    exact ⟨Or.inl ⟨ports i,portal i⟩,roundRimTraversal_on_frontier H base (time i)⟩

end SymPlGH.OrderedPortDrawing

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {B V W E F : Type} {G : MultiGraph (B ⊕ V) E} {H : MultiGraph (B ⊕ W) F}
  (patch : PlaneDrawing G) (outer : PlaneDrawing H) (chart : Plane ≃ₜ Plane)

end PlanarHom.MultiGraph.PlaneDrawing
