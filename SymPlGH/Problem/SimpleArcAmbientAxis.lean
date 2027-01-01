module

public import SymPlGH.Problem.Arc.ArcChartEndpointAccess
public import SymPlGH.Problem.SimpleArcEndpointAccess

/-!
# An ambient axis for a parametrized simple arc

Complementary access from disjoint neighbourhoods of its endpoints
completes the arc to a Jordan curve. The axis comparison retains its
original parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- An arbitrary parametrized simple plane arc is the image of the
horizontal interval under an ambient homeomorphism, point by point. -/
theorem exists_parametrizedSimpleArcChart {p q : Plane} (arc : Path p q)
    (simple : Function.Injective arc) :
    ∃ H : Plane ≃ₜ Plane, ∀ t : I, H (t,0) = arc t := by
  have distinct : p ≠ q := fun same =>
    zero_ne_one (simple (arc.source.trans (same.trans arc.target.symm)))
  obtain ⟨U,V,openU,openV,inU,inV,disjoint⟩ := t2_separation distinct
  obtain ⟨first,head,firstSimple,firstIn,firstOff⟩ :=
    exists_simpleArc_endpointAccess arc simple openU inU
  obtain ⟨last,tail,lastSimple,lastIn,lastOff⟩ := exists_simpleArc_endpointAccess arc.symm
    (simple.comp unitInterval.symm_involutive.injective) openV inV
  let access : Fin 2 → C(I,Plane) := Fin.cases first (fun _ => last)
  refine exists_parametrizedArcChart_of_endpointAccess arc access head tail ?_ ?_ ?_ simple
  · intro i
    fin_cases i
    · exact firstSimple
    · exact lastSimple
  · rw [Set.disjoint_left]
    exact fun _ p q => Set.disjoint_left.mp disjoint (firstIn p) (lastIn q)
  · intro i t live
    fin_cases i
    · exact firstOff t live
    · rw [← Path.symm_range arc]
      exact lastOff t live

end PlanarHom.MultiGraph
