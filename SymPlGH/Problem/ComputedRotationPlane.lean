module

public import SymPlGH.Problem.ComputedRotationOrbitCounts
public import SymPlGH.Source.Map.MapGeneratedComponents
public import PlanarHom.PlanarityLRGlobalEuler
public import PlanarHom.PlanarityLRAcceptedGlobalEuler
public import PlanarHom.RotationRowsHereditaryEuler
public import PlanarHom.FisherExpansionConnected
public import PlanarHom.GraphComponentConnectivity
public import PlanarHom.PottsComponentCode

/-!
# Planarity of the computed numbered map

For a connected edgeful occurrence graph whose LR solver accepts, the
computed rotation is a connected plane map. The proof transports dart
connectivity and the computed Euler equation.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRDirect
open PlanarHom.MultiGraph.Kasteleyn
open scoped Classical

noncomputable section

private theorem support_connected_components
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected) :
    ∀ u v : Fin g.vertices,
      (g.toMultiGraph hg).componentSetoid Finset.univ u v := by
  intro u v
  exact (PlanarHom.GraphComponentCode.componentSetoid_univ_iff_reach g hg u v).2
    ((PlanarHom.GraphComponentCode.support_reachable_iff g hg u v).1
      (hconnected u v))

private theorem computedRotationMap_euler_two_of_accepts
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected)
    (hedge : 0 < g.edges.length) :
    (computedRotationMap g hg).eulerCharacteristic = 2 := by
  let : Nonempty (Fin g.edges.length) := ⟨⟨0, hedge⟩⟩
  have hcomponents := support_connected_components g hg hconnected
  have hinc : ∀ v : Fin g.vertices,
      ∃ a : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length),
        ((g.toMultiGraph hg).dartPair a).1 = v := by
    intro v
    exact PlanarHom.Fisher.incident_of_connected hcomponents v
  have hrot : PlanarHom.FinitePermutationCycles.count
      (computedRotation g hg) = g.vertices := by
    simpa only [computedRotation, Fintype.card_fin] using
      (directRotationRows g hg (decideAligned g).2).rotation_count_of_incident hinc
  have hcomp : (g.toMultiGraph hg).componentCount Finset.univ = 1 := by
    let : Unique ((g.toMultiGraph hg).Components Finset.univ) :=
      { default := Quotient.mk _ ((g.toMultiGraph hg).src ⟨0, hedge⟩)
        uniq := by
          intro x
          induction x using Quotient.inductionOn with
          | h v =>
              exact Quotient.sound
                (hcomponents v ((g.toMultiGraph hg).src ⟨0, hedge⟩))
      }
    change Fintype.card ((g.toMultiGraph hg).Components Finset.univ) = 1
    exact Fintype.card_unique
  have hnoisolates : ∀ r : Root g,
      Nonempty (ComponentEdge g r.val.val) := by
    intro r
    obtain ⟨a, ha⟩ := hinc r.val
    refine ⟨⟨a.1, ?_⟩⟩
    rw [← original_host_componentRoot g hg a, ha]
    exact componentRoot_eq_self g r.val.isLt r.property
  have hisolated :
      Fintype.card {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} = 0 := by
    have : IsEmpty {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} :=
      ⟨fun v =>
        (isolated_emptyRoot g hg v.val v.property).false
          (Classical.choice (hnoisolates (vertexRoot g v.val)))⟩
    simp
  have heuler := accepted_global_euler_with_isolates g hg haccept
  rw [hcomp, hisolated] at heuler
  have hface :
      globalRowFace g hg (directRotationRows g hg (decideAligned g).2) =
        facePermutation g hg (decideAligned g).2 := rfl
  rw [hface] at heuler
  rw [computedRotationMap_eulerCharacteristic_eq, hrot]
  omega

/-- The two dart permutations of the computed typed rotation. -/
private def typedSystem
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    PermutationSystem (PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) where
  left := computedRotation g hg
  right := reversePerm (Fin g.edges.length)

private theorem typedSystem_connected
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected)
    (a b : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) :
    (typedSystem g hg).Connected a b := by
  let rows := directRotationRows g hg (decideAligned g).2
  have hadj (x y : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
      (h : DartAdjacent g x y) :
      (typedSystem g hg).Connected x y := by
    rcases h with hreverse | hhost
    · exact Relation.EqvGen.rel _ _ (Or.inr hreverse.symm)
    · have hhost' : ((g.toMultiGraph hg).dartPair x).1 =
          ((g.toMultiGraph hg).dartPair y).1 := by
        apply Fin.ext
        simpa only [← eraseDart_host g hg] using hhost
      exact (typedSystem g hg).connected_of_left_sameCycle
        ((rows.sameCycle_iff_host x y).2 hhost')
  have hgraph := support_connected_components g hg hconnected
    ⟨dartHost g a, dartHost_valid g hg a⟩
    ⟨dartHost g b, dartHost_valid g hg b⟩
  have hroot : componentRoot g (dartHost g a) =
      componentRoot g (dartHost g b) := by
    have hv := (component_iff_vertexRoot g hg _ _).1 hgraph
    exact congrArg (fun r : Root g => r.val.val) hv
  have hwalk := dartConnected_of_componentRoot_eq g hg a b hroot
  have hlift : ∀ {x y}, Relation.ReflTransGen (DartAdjacent g) x y →
      (typedSystem g hg).Connected x y := by
    intro x y h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | @tail x y _ hstep ih =>
        exact Relation.EqvGen.trans _ _ _ ih (hadj x y hstep)
  exact hlift hwalk

set_option maxHeartbeats 400000 in
private def computedSystemIsomorphism
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    PermutationSystem.Isomorphism
      (typedSystem g hg)
      ((computedRotationMap g hg).componentPermutationSystem
        (computedRotationMap_wellFormed g hg)) where
  pointEquiv := PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length
  left_commutes := by
    intro dart
    exact (computedRotationMap_rotation_apply g hg dart).symm
  right_commutes := by
    intro dart
    exact (computedRotationMap_pairing_apply g hg dart).symm

private theorem computedRotationMap_connected
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected) :
    (computedRotationMap g hg).Connected := by
  intro start target
  let equiv := PlanarHom.RadialPotts.Assembly.dartIndexEquiv g.edges.length
  let a := equiv.symm start
  let b := equiv.symm target
  have htyped := typedSystem_connected g hg hconnected a b
  have hnumeric := (computedSystemIsomorphism g hg).connected_iff a b |>.1 htyped
  change Relation.EqvGen (computedRotationMap g hg).ComponentStep
    (equiv a) (equiv b) at hnumeric
  have ha : equiv a = start := equiv.apply_symm_apply start
  have hb : equiv b = target := equiv.apply_symm_apply target
  simpa only [ha, hb] using
    ((computedRotationMap g hg).mem_reachableFrom_iff_eqvGen
      (computedRotationMap_wellFormed g hg) (equiv a) (equiv b)).2 hnumeric

/-- Solver acceptance gives a plane numbered rotation map for a connected
edgeful occurrence graph. This conclusion is combinatorial and does not
assert a topological drawing of the graph. -/
theorem computedRotationMap_isPlane_of_accepts
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected)
    (hedge : 0 < g.edges.length) :
    (computedRotationMap g hg).IsPlane := by
  refine ⟨computedRotationMap_wellFormed g hg, ?_,
    computedRotationMap_connected g hg hconnected,
    computedRotationMap_euler_two_of_accepts g hg
      haccept hconnected hedge⟩
  simpa [computedRotationMap] using hedge

/-- A connected edgeful planar occurrence graph yields a plane numbered
map under the deterministic LR rotation algorithm. -/
theorem computedRotationMap_isPlane
    (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut)
    (hconnected : (PlanarHom.GraphComponentCode.support g).Connected)
    (hedge : 0 < g.edges.length) :
    (computedRotationMap g hp.1).IsPlane :=
  computedRotationMap_isPlane_of_accepts g hp.1
    (planar_decideAligned_accepts g hp) hconnected hedge

end
end SymPlGH.Medial
