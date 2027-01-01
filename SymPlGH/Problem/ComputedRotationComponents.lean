module

public import SymPlGH.Problem.ComputedRotationPlane
public import SymPlGH.Problem.ComputedRotationCutLift
public import PlanarHom.PlanarityLRGlobalEulerIsolates
public import SymPlGH.Source.Map.MapGeneratedComponents

/-!
Components of the computed rotation map: its component count equals the number of edgeful roots,
its vertex count with isolated vertices, and its planarity.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRDirect
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.RadialPotts.Assembly
open scoped Classical

noncomputable section

private def dartSystem (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    PermutationSystem (PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) where
  left := computedRotation g hg
  right := reversePerm (Fin g.edges.length)

set_option maxHeartbeats 400000 in
private def dartSystemIso (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    PermutationSystem.Isomorphism (dartSystem g hg)
      ((computedRotationMap g hg).componentPermutationSystem
        (computedRotationMap_wellFormed g hg)) where
  pointEquiv := dartIndexEquiv g.edges.length
  left_commutes := by
    intro dart
    exact (computedRotationMap_rotation_apply g hg dart).symm
  right_commutes := by
    intro dart
    exact (computedRotationMap_pairing_apply g hg dart).symm

private theorem dartSystem_connected_of_root_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (a b : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
    (hroot : componentRoot g (dartHost g a) = componentRoot g (dartHost g b)) :
    (dartSystem g hg).Connected a b := by
  let rows := directRotationRows g hg (decideAligned g).2
  have hadj (x y : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
      (h : DartAdjacent g x y) : (dartSystem g hg).Connected x y := by
    rcases h with hreverse | hhost
    · exact Relation.EqvGen.rel _ _ (Or.inr hreverse.symm)
    · have hhost' : ((g.toMultiGraph hg).dartPair x).1 =
          ((g.toMultiGraph hg).dartPair y).1 := by
        apply Fin.ext
        simpa only [← eraseDart_host g hg] using hhost
      exact (dartSystem g hg).connected_of_left_sameCycle
        ((rows.sameCycle_iff_host x y).2 hhost')
  have hwalk := dartConnected_of_componentRoot_eq g hg a b hroot
  have hlift : ∀ {x y}, Relation.ReflTransGen (DartAdjacent g) x y →
      (dartSystem g hg).Connected x y := by
    intro x y h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | @tail x y _ hstep ih =>
        exact Relation.EqvGen.trans _ _ _ ih (hadj x y hstep)
  exact hlift hwalk

private theorem dartSystem_root_eq_of_connected
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (a b : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
    (h : (dartSystem g hg).Connected a b) :
    componentRoot g (dartHost g a) = componentRoot g (dartHost g b) := by
  induction h with
  | rel x y hstep =>
      rcases hstep with hrot | hrev
      · change computedRotation g hg x = y at hrot
        subst y
        have hhost : dartHost g ((computedRotation g hg) x) = dartHost g x := by
          simpa only [computedRotation, dartHost, eraseDart_host g hg] using
            congrArg Fin.val
              ((directRotationRows g hg (decideAligned g).2).rotation_host x)
        exact congrArg (componentRoot g) hhost.symm
      · change reversePerm (Fin g.edges.length) x = y at hrev
        subst y
        simpa [dartHost] using (reverse_componentRoot g hg (a := eraseDart x) x.1.isLt).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

private theorem dartSystem_connected_iff_root_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (a b : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) :
    (dartSystem g hg).Connected a b ↔
      componentRoot g (dartHost g a) = componentRoot g (dartHost g b) :=
  ⟨dartSystem_root_eq_of_connected g hg a b,
    dartSystem_connected_of_root_eq g hg a b⟩


abbrev EdgefulRoot (g : MixedCode) :=
  {r : Root g // Nonempty (ComponentEdge g r.val.val)}

private def edgefulRootOfDart (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) : EdgefulRoot g :=
  ⟨vertexRoot g ⟨dartHost g dart, dartHost_valid g hg dart⟩,
    ⟨⟨dart.1, (dartHost_componentRoot g hg dart).symm⟩⟩⟩

private theorem edgefulRootOfDart_eq_iff (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (a b : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) :
    edgefulRootOfDart g hg a = edgefulRootOfDart g hg b ↔
      componentRoot g (dartHost g a) = componentRoot g (dartHost g b) := by
  constructor
  · intro h
    exact congrArg (fun r : EdgefulRoot g => r.val.val.val) h
  · intro h
    apply Subtype.ext
    exact (root_eq_iff g _ _).mpr h

private def dartComponentToEdgefulRoot (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (dartSystem g hg).ComponentQuotient → EdgefulRoot g :=
  Quotient.lift (edgefulRootOfDart g hg) (by
    intro a b hab
    exact (edgefulRootOfDart_eq_iff g hg a b).2
      ((dartSystem_connected_iff_root_eq g hg a b).1 hab))

private theorem dartComponentToEdgefulRoot_bijective
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Function.Bijective (dartComponentToEdgefulRoot g hg) := by
  constructor
  · intro qa qb h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
    obtain ⟨b, rfl⟩ := Quotient.exists_rep qb
    apply Quotient.sound
    apply (dartSystem_connected_iff_root_eq g hg a b).2
    exact (edgefulRootOfDart_eq_iff g hg a b).1 h
  · rintro ⟨r, ⟨e⟩⟩
    refine ⟨Quotient.mk _ (e.val, true), ?_⟩
    apply Subtype.ext
    apply (root_eq_iff g _ _).mpr
    change componentRoot g (dartHost g (e.val, true)) = r.val.val
    exact (dartHost_componentRoot g hg (e.val, true)).trans e.property

private noncomputable def dartComponentEdgefulRootEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (dartSystem g hg).ComponentQuotient ≃ EdgefulRoot g :=
  Equiv.ofBijective (dartComponentToEdgefulRoot g hg)
    (dartComponentToEdgefulRoot_bijective g hg)

/-- The computed rotation map has one component per edgeful root of the graph. -/
theorem computedRotationMap_componentCount_eq_edgefulRoots
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).componentCount = Nat.card (EdgefulRoot g) := by
  calc
    (computedRotationMap g hg).componentCount =
        ((computedRotationMap g hg).componentPermutationSystem
          (computedRotationMap_wellFormed g hg)).componentCount :=
      ((computedRotationMap g hg).componentPermutationSystem_componentCount
        (computedRotationMap_wellFormed g hg)).symm
    _ = (dartSystem g hg).componentCount :=
      (dartSystemIso g hg).componentCount_eq.symm
    _ = Nat.card (EdgefulRoot g) :=
      Nat.card_congr (dartComponentEdgefulRootEquiv g hg)


private abbrev IncidentVertex (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :=
  {v : Fin g.vertices // ∃ a : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length),
    ((g.toMultiGraph hg).dartPair a).1 = v}

private def incidentVertexOfDart (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (a : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length)) : IncidentVertex g hg :=
  ⟨((g.toMultiGraph hg).dartPair a).1, ⟨a, rfl⟩⟩

private def rotationOrbitIncidentVertex (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Quotient (Equiv.Perm.SameCycle.setoid (computedRotation g hg)) → IncidentVertex g hg :=
  Quotient.lift (incidentVertexOfDart g hg) (by
    intro a b h
    apply Subtype.ext
    exact ((directRotationRows g hg (decideAligned g).2).sameCycle_iff_host a b).1 h)

private theorem rotationOrbitIncidentVertex_bijective
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Function.Bijective (rotationOrbitIncidentVertex g hg) := by
  constructor
  · intro qa qb h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
    obtain ⟨b, rfl⟩ := Quotient.exists_rep qb
    apply Quotient.sound
    exact ((directRotationRows g hg (decideAligned g).2).sameCycle_iff_host a b).2
      (congrArg Subtype.val h)
  · rintro ⟨v, ⟨a, ha⟩⟩
    refine ⟨Quotient.mk _ a, ?_⟩
    exact Subtype.ext ha

private theorem vertexCount_eq_incidentCard
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).vertexCount = Fintype.card (IncidentVertex g hg) := by
  rw [computedRotationMap_vertexCount_eq]
  calc
    PlanarHom.FinitePermutationCycles.count (computedRotation g hg) =
        Nat.card (IncidentVertex g hg) :=
      Nat.card_congr (Equiv.ofBijective (rotationOrbitIncidentVertex g hg)
        (rotationOrbitIncidentVertex_bijective g hg))
    _ = Fintype.card (IncidentVertex g hg) := Nat.card_eq_fintype_card

private theorem incident_iff_degree_ne_zero
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) (v : Fin g.vertices) :
    (∃ a : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length),
      ((g.toMultiGraph hg).dartPair a).1 = v) ↔
      (g.toMultiGraph hg).selectedDegree Finset.univ v ≠ 0 := by
  constructor
  · rintro ⟨⟨e, side⟩, hhost⟩ hzero
    have hn := ((g.toMultiGraph hg).degree_zero_iff_no_endpoints v).mp hzero e
    cases side
    · exact (hn.2 (by simpa [PlanarHom.MultiGraph.dartPair] using hhost)).elim
    · exact (hn.1 (by simpa [PlanarHom.MultiGraph.dartPair] using hhost)).elim
  · intro hne
    by_contra hno
    apply hne
    apply ((g.toMultiGraph hg).degree_zero_iff_no_endpoints v).mpr
    intro e
    constructor
    · intro hs
      exact hno ⟨(e, true), by simpa [PlanarHom.MultiGraph.dartPair] using hs⟩
    · intro ht
      exact hno ⟨(e, false), by simpa [PlanarHom.MultiGraph.dartPair] using ht⟩

/-- The vertex count of the computed rotation map plus the number of isolated vertices of the code
    is the number of vertices of the code. -/
theorem computedRotationMap_vertexCount_add_isolated
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).vertexCount +
      Fintype.card {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} = g.vertices := by
  classical
  rw [vertexCount_eq_incidentCard]
  have hcard :
      Fintype.card (IncidentVertex g hg) =
        Fintype.card {v : Fin g.vertices //
          (g.toMultiGraph hg).selectedDegree Finset.univ v ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
      (incident_iff_degree_ne_zero g hg))
  rw [hcard]
  have hpart := Fintype.card_subtype_compl
    (fun v : Fin g.vertices => (g.toMultiGraph hg).selectedDegree Finset.univ v = 0)
  have hle : Fintype.card {v : Fin g.vertices //
      (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} ≤ g.vertices := by
    simpa using Fintype.card_subtype_le
      (fun v : Fin g.vertices => (g.toMultiGraph hg).selectedDegree Finset.univ v = 0)
  have hle' : Fintype.card {v : Fin g.vertices //
      (g.toMultiGraph hg).selectedDegree Finset.univ v ≠ 0} ≤ g.vertices := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le
      (fun v : Fin g.vertices => (g.toMultiGraph hg).selectedDegree Finset.univ v ≠ 0)
  simp only [Fintype.card_fin] at hpart
  have hpart' : Fintype.card {v : Fin g.vertices //
      (g.toMultiGraph hg).selectedDegree Finset.univ v ≠ 0} =
        g.vertices - Fintype.card {v : Fin g.vertices //
          (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} := by
    simpa only [ne_eq] using hpart
  omega


private theorem root_card_eq_edgeful_add_isolated
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Fintype.card (Root g) = Fintype.card (EdgefulRoot g) +
      Fintype.card {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} := by
  classical
  have hiso : Fintype.card {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} =
      Fintype.card (EmptyRoot g) :=
    Fintype.card_congr (isolatedRootEquiv g hg)
  have hiff (r : Root g) :
      Nonempty (ComponentEdge g r.val.val) ↔
        ¬ IsEmpty (ComponentEdge g r.val.val) := by
    exact not_isEmpty_iff.symm
  have hcard : Fintype.card (EdgefulRoot g) =
      Fintype.card {r : Root g // ¬ IsEmpty (ComponentEdge g r.val.val)} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hiff)
  have hpart :
      Fintype.card {r : Root g // ¬ IsEmpty (ComponentEdge g r.val.val)} =
        Fintype.card (Root g) - Fintype.card (EmptyRoot g) :=
    Fintype.card_subtype_compl
      (fun r : Root g => IsEmpty (ComponentEdge g r.val.val))
  have hle : Fintype.card (EmptyRoot g) ≤ Fintype.card (Root g) :=
    Fintype.card_subtype_le _
  omega

/-- The computed rotation map of a planar valid code is planar. -/
theorem computedRotationMap_isPlanar
    (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut) :
    (computedRotationMap g hp.1).IsPlanar := by
  let := hp.1
  have hvertex := computedRotationMap_vertexCount_add_isolated g hp.1
  have hcomponents := computedRotationMap_componentCount_eq_edgefulRoots g hp.1
  rw [Nat.card_eq_fintype_card] at hcomponents
  have hroots := root_card_eq_edgeful_add_isolated g hp.1
  have hgraph := componentCount_eq_roots g hp.1
  have hglobal := planar_global_euler_with_isolates g hp
  have hface :
      (computedRotationMap g hp.1).faceCount =
        PlanarHom.FinitePermutationCycles.count
          (globalRowFace g hp.1
            (directRotationRows g hp.1 (decideAligned g).2)) := by
    exact computedRotationMap_faceCount_eq g hp.1
  have hnat :
      (computedRotationMap g hp.1).vertexCount +
        (computedRotationMap g hp.1).faceCount =
      g.edges.length + 2 * (computedRotationMap g hp.1).componentCount := by
    omega
  have hInt :
      ((computedRotationMap g hp.1).vertexCount : ℤ) +
        (computedRotationMap g hp.1).faceCount =
      (g.edges.length : ℤ) +
        2 * ((computedRotationMap g hp.1).componentCount : ℤ) := by
    exact_mod_cast hnat
  refine ⟨computedRotationMap_wellFormed g hp.1, ?_⟩
  dsimp [MapCode.IsPlanar, MapCode.HasTotalGenus,
    MapCode.eulerCharacteristic]
  rw [computedRotationMap_edgeCount_eq]
  omega

end
end SymPlGH.Medial
