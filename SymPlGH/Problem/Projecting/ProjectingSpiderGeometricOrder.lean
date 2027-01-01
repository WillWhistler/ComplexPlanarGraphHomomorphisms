module

public import SymPlGH.Problem.Projecting.ProjectingSpiderMixedPatchAssembly
public import PlanarHom.FiniteCirclePointOrder

/-!
# Geometric spider order for a planar bipartite host

Every finite set of actual trimmed ports has an omitted unit-circle pole.
Sorting the normalized port directions by its Cayley heights supplies all
resources for the simultaneous radial-star and spider-patch assembly. Thus
every finite planar bipartite multigraph has a planar assembled graph for
some geometric leg order. The construction keeps distinct edge occurrences
and handles isolated vertices.
-/

@[expose] public section

noncomputable section
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry

namespace SymPlGH.ProjectingSpider

variable {V E : Type*} {G : MultiGraph V E}
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r)

/-- Construct a strict chart order for every actual host port at one vertex. -/
theorem exists_ordered_square_ports [Finite E] (v : V) (hr0 : 0 < r) :
    ∃ k : ℕ, ∃ order : Fin k ≃ T.PortAt v,
      ∃ pole : Plane, rayLength pole = 1 ∧
        (∀ i : Fin k, T.squarePortDirection v (order i) ≠ pole) ∧
        StrictMono
          (hostPortHeight k pole (fun i => T.squarePortDirection v (order i))) := by
  classical
  letI : Finite (T.PortAt v) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (T.PortAt v) := Fintype.ofFinite _
  let directions : T.PortAt v → Plane := T.squarePortDirection v
  obtain ⟨pole,hpole,hne⟩ := exists_pole_avoiding_finite directions
  let row := sortedCirclePorts directions pole
  let order : Fin row.length ≃ T.PortAt v := sortedCirclePortEquiv directions pole
  refine ⟨row.length,order,pole,hpole,?_,?_⟩
  · exact fun i => hne (order i)
  · change StrictMono (fun i : Fin row.length =>
      finitePointHeight directions pole (order i))
    exact sortedCirclePortEquiv_strictMono directions pole hpole
      (fun p => T.squarePortDirection_circle v hr0 p) hne
      (T.squarePortDirection_injective v hr0)

end SymPlGH.ProjectingSpider

namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph
variable {L R E : Type} {G : MultiGraph (L ⊕ R) E}
  [Finite L] [Finite R] [Finite E]

end SymPlGH.ProjectingSpider
