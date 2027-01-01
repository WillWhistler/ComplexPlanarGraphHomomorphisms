module

public import SymPlGH.Problem.ParametrizedArcChart
public import SymPlGH.Problem.ExteriorTerminalTree
public import SymPlGH.Problem.SegmentTreeVertexArc
public import PlanarHom.PolygonalArc

/-!
# A returning arc from two continuous endpoint accesses

A complement tree joins the first contacts of the two access
arcs. Concatenating just the two clipped prefixes and their
simple tree path gives a return disjoint from the outgoing
route away from its named endpoints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

variable {x y : Plane} (route : Path x y)

private abbrev model := euclideanCoordinates.toHomeomorph

private theorem range_compl_connected (simple : Function.Injective route) :
    IsPathConnected (Set.range route)ᶜ := by
  have geom := path_isArcBetween_in_model route simple
  have connect := Schoenflies.arc_complement geom.isArc
  have same : model.symm '' (model '' Set.range route)ᶜ = (Set.range route)ᶜ := by
    ext p
    constructor
    · rintro ⟨v,away,rfl⟩ on
      exact away ⟨model.symm v,on,model.apply_symm_apply v⟩
    · intro away
      refine ⟨model p,?_,model.symm_apply_apply p⟩
      rintro ⟨q,on,equal⟩
      exact away (model.injective equal ▸ on)
  have isOpen : IsOpen ((Set.range route)ᶜ) := (isCompact_range route.continuous).isClosed.isOpen_compl
  apply isOpen.isConnected_iff_isPathConnected.mp
  rw [← same]
  exact connect.image model.symm model.symm.continuous.continuousOn

variable (access : Fin 2 → C(I,Plane))
    (start : access 0 0 = x) (finish : access 1 0 = y)
    (simpleAccess : ∀ i, Function.Injective (access i))
    (apart : Disjoint (Set.range (access 0)) (Set.range (access 1)))
    (outside : ∀ i (t : I), 0 < t → access i t ∉ Set.range route)

private theorem initial_range_subset (arc : C(I,Plane)) (cut : I) :
    Set.range (initialBoundaryLeg arc cut) ⊆ Set.range arc := by
  rintro _ ⟨s,rfl⟩
  exact ⟨middleParameter 0 cut (by simp) s,rfl⟩

include start finish simpleAccess apart outside in
/-- Continuous access at the two ends suffices for an exact
parametrized ambient chart once the access arcs are disjoint. -/
theorem exists_parametrizedArcChart_of_endpointAccess (simple : Function.Injective route) :
    ∃ H : Plane ≃ₜ Plane, ∀ t : I, H (t,0) = route t := by
  let U := (Set.range route)ᶜ
  have openU : IsOpen U := (isCompact_range route.continuous).isClosed.isOpen_compl
  have starts (i : Fin 2) : access i 0 ∉ U := by
    have inRange : access i 0 ∈ Set.range route := by
      fin_cases i
      · exact ⟨0,route.source.trans start.symm⟩
      · exact ⟨1,route.target.trans finish.symm⟩
    exact fun away => away inRange
  have tips (i : Fin 2) : access i 1 ∈ U := outside i 1 zero_lt_one
  obtain ⟨tree,_,cut,_,isTree,drawing,location,_,contacts⟩ :=
    exists_exteriorTerminalTree openU (range_compl_connected route simple) access starts tips simpleAccess
  let B := segmentOccurrenceDrawing drawing
  have within : B.support ⊆ U := by
    rw [segmentOccurrenceDrawing_support]
    exact location
  let vertex (i : Fin 2) : tree.vertexSet := ⟨model (access i (cut i)),(contacts i).2.1⟩
  have exactEnd (i : Fin 2) : B.point (vertex i) = access i (cut i) :=
    model.symm_apply_apply _
  have distinct : vertex 0 ≠ vertex 1 := by
    intro h
    have same := (exactEnd 0).symm.trans ((congrArg B.point h).trans (exactEnd 1))
    exact Set.disjoint_left.mp apart ⟨cut 0,rfl⟩ ⟨cut 1,same.symm⟩
  obtain ⟨middle,midSimple,midWithin⟩ := exists_segmentTreeVertexArc isTree drawing
    (vertex 0) (vertex 1) distinct
  let leg (i : Fin 2) := initialBoundaryLeg (access i) (cut i)
  let first : Path x (B.point (vertex 0)) :=
    { toContinuousMap := leg 0
      source' := (initialBoundaryLeg_zero _ _).trans start
      target' := (initialBoundaryLeg_one _ _).trans (exactEnd 0).symm }
  let last : Path y (B.point (vertex 1)) :=
    { toContinuousMap := leg 1
      source' := (initialBoundaryLeg_zero _ _).trans finish
      target' := (initialBoundaryLeg_one _ _).trans (exactEnd 1).symm }
  have legSimple (i : Fin 2) : Function.Injective (leg i) :=
    (simpleAccess i).comp (middleParameter_strictMono 0 (cut i) (contacts i).1).injective
  have uniqueContact (i : Fin 2) {z : Plane} (onLeg : z ∈ Set.range (leg i)) (onTree : z ∈ B.support) :
      z = B.point (vertex i) := by
    rw [segmentOccurrenceDrawing_support] at onTree
    have atContact := Set.mem_inter onLeg onTree
    change z ∈ Set.range (initialBoundaryLeg (access i) (cut i)) ∩ _ at atContact
    rw [(contacts i).2.2,Set.mem_singleton_iff] at atContact
    exact atContact.trans (exactEnd i).symm
  let approach := first.trans middle
  have approachSimple : Function.Injective approach :=
    Polygonal.path_trans_injective first middle (legSimple 0) midSimple
      (fun _ onLeg onMid => uniqueContact 0 onLeg (midWithin onMid))
  let back := (approach.trans last.symm).symm
  have forwardSimple : Function.Injective (approach.trans last.symm) := by
    refine Polygonal.path_trans_injective approach last.symm approachSimple
      ((legSimple 1).comp unitInterval.symm_involutive.injective) ?_
    intro z arrived onBack
    rw [Path.symm_range] at onBack
    change z ∈ Set.range (first.trans middle) at arrived
    rw [Path.trans_range] at arrived
    rcases arrived with onFirst | onMiddle
    · exact (Set.disjoint_left.mp apart (initial_range_subset _ _ onFirst)
        (initial_range_subset _ _ onBack)).elim
    · exact uniqueContact 1 onBack (midWithin onMiddle)
  apply exists_parametrizedArcChart_of_return route back simple
    (forwardSimple.comp unitInterval.symm_involutive.injective)
  intro z onRoute onBack
  change z ∈ Set.range (approach.trans last.symm).symm at onBack
  rw [Path.symm_range,Path.trans_range,Path.symm_range] at onBack
  change z ∈ Set.range (first.trans middle) ∪ Set.range last at onBack
  rw [Path.trans_range] at onBack
  have atInitial (i : Fin 2) (onLeg : z ∈ Set.range (leg i)) : z = access i 0 := by
    obtain ⟨t,hit⟩ := onLeg
    by_cases hz : t = 0
    · subst t
      exact hit.symm.trans (initialBoundaryLeg_zero _ _)
    · have live : 0 < t := lt_of_le_of_ne bot_le (Ne.symm hz)
      have liveParam := middleParameter_strictMono 0 (cut i) (contacts i).1 live
      rw [middleParameter_zero] at liveParam
      exact (outside i _ liveParam (hit.symm ▸ onRoute)).elim
  rcases onBack with (onFirst | onMid) | onLast
  · exact Or.inl ((atInitial 0 onFirst).trans start)
  · exact (within (midWithin onMid) onRoute).elim
  · exact Or.inr ((atInitial 1 onLast).trans finish)

end PlanarHom.MultiGraph
