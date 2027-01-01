module

public import SymPlGH.Bridge.RotationContourConnectedSelection
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoubledContour
public import SymPlGH.Source.PlanarPermutationQuotient
public import PlanarHom.FisherExpansionConnected
public import PlanarHom.IncidenceEmbedding

/-!
# Planarity recovery from the supplied rotation

A Fisher polygon contracts along one rooted path for each rotation row.
The quotient retains exactly the original edge occurrences. Doubling
the edges first gives the contour drawing when a row has a single dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open PlanarHom.ParallelSource
open SymPlGH.Source.Permutation (OrbitQuotient)

variable {V E : Type} {G : MultiGraph V E} [Fintype V] [Fintype E] [DecidableEq (Dart E)]

private def rotationHostEquiv (R : RotationRows G)
    (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v) : OrbitQuotient R.rotation ≃ V := by
  let host : OrbitQuotient R.rotation → V := Quotient.lift (fun a => (G.dartPair a).1)
    (fun a b same => (Fisher.rotation_sameCycle_iff_host R a b).mp same)
  refine Equiv.ofBijective host ⟨?_, ?_⟩
  · intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro a b equal
    exact Quotient.sound ((Fisher.rotation_sameCycle_iff_host R a b).mpr equal)
  · intro v
    obtain ⟨a, eq⟩ := incident v
    exact ⟨⟦a⟧, eq⟩

/-- Contract each rotation cycle of the literal Fisher polygon. Every
vertex has an incident dart, so the row contraction covers all vertices. -/
theorem planar_of_fisherPolygon (R : RotationRows G)
    (incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v)
    (plane : (Fisher.polygonGraph R).Planar) : G.Planar := by
  let polygon := Fisher.polygonGraph R
  let reordered := polygon.reindex (Equiv.refl (Dart E)) (Equiv.sumComm E (Dart E))
  have reorderedPlane : reordered.Planar :=
    (MultiGraph.planar_reindex_iff polygon (Equiv.refl (Dart E)) (Equiv.sumComm E (Dart E))).mpr plane
  let quotient := reordered.quotientGraph (fun dart => (⟦dart⟧ : OrbitQuotient R.rotation))
    (Sum.inr : E → Dart E ⊕ E)
  have quotientPlane : quotient.Planar :=
    reordered.planar_quotient_of_permutationEdges R.rotation reorderedPlane (fun _ => rfl) (fun _ => rfl)
  let incidence : IncidenceEquiv quotient G := {
    vertex := rotationHostEquiv R incident
    edge := Equiv.refl E
    src_eq := fun _ => rfl
    dst_eq := fun _ => rfl }
  exact incidence.planar_iff.mp quotientPlane

/-- From a connected stored rotation with at least one dart and the
sphere Euler count, recover a drawing of the original multigraph.
The doubling step allows rows with just one dart. -/
theorem planar_of_connectedEulerRotation (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : Fintype.card V + count R.facePerm = Fintype.card E + 2) : G.Planar := by
  let _ : Nonempty E := ⟨anchor.1⟩
  have incident : ∀ v, ∃ a : Dart E, (G.dartPair a).1 = v := Fisher.incident_of_connected connected
  obtain ⟨S, contour, rotationCount⟩ := exists_connectedContour R anchor connected
  have tree : Fintype.card V = 1 + S.card :=
    (Fisher.rotation_count_of_incident R incident).symm.trans rotationCount
  have polygon : (SymPlGH.Bridge.caiFuXZZDoublePolygon R).Planar :=
    caiFuXZZDoublePolygon_planar_of_componentContour R S anchor contour connected incident tree euler
  have doubled : (G.thicken 2).Planar := by
    let _ : DecidableEq E := Classical.decEq E
    let _ : DecidableEq (Dart (E × Fin 2)) := inferInstance
    change (Fisher.polygonGraph (rows R 2)).Planar at polygon
    exact planar_of_fisherPolygon (rows R 2) (parallel_incident 2 (by decide) incident) polygon
  let firstCopy : IncidenceEmbedding G (G.thicken 2) := {
    vertex := (Equiv.refl V).toEmbedding
    edge := ⟨fun e => (e,0), fun _ _ eq => congrArg Prod.fst eq⟩
    src_eq := fun _ => rfl
    dst_eq := fun _ => rfl }
  exact firstCopy.planar doubled

end SymPlGH.Bridge.RotationContour
