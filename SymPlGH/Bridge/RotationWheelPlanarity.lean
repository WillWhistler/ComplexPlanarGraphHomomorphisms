module

public import SymPlGH.Bridge.RotationWheelFaces

/-!
# Plane wheels for a planar rotation

Each old incidence contributes one new rim vertex, one
additional face, and two new edge occurrences. The resulting
finite rotation has the same componentwise Euler measure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles
open SymPlGH.Bridge.RotationContour SymPlGH.Source SymPlGH.Source.Permutation
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

private abbrev Incident := {v : V // ∃ a : Dart E, (G.dartPair a).1 = v}

private def incidentHost (a : Dart E) : Incident (G := G) := ⟨(G.dartPair a).1,⟨a,rfl⟩⟩

omit [DecidableEq (Dart E)] in
private theorem incidentHost_surjective : Function.Surjective (incidentHost (G := G)) := by
  rintro ⟨v,⟨a,atV⟩⟩
  exact ⟨a,Subtype.ext atV⟩

private def vertexLabel : Dart (Edge E) → Dart E ⊕ Incident (G := G)
  | (.inr (.inr a),true) => .inr (incidentHost a)
  | t => .inl (originalDart R t)

private theorem vertexLabel_surjective : Function.Surjective (vertexLabel R) := by
  rintro (a | v)
  · obtain ⟨e,b⟩ := a
    exact ⟨connector (e,b),rfl⟩
  · obtain ⟨a,read⟩ := incidentHost_surjective v
    exact ⟨spokeCenter a,congrArg Sum.inr read⟩

private def forgetIncident : Dart E ⊕ Incident (G := G) → Vertex V E :=
  Sum.map id Subtype.val

omit [DecidableEq (Dart E)] in
private theorem forgetIncident_injective : Function.Injective (forgetIncident (G := G)) :=
  Function.Injective.sumMap Function.injective_id Subtype.val_injective

private theorem vertexLabel_reads (d : Dart (Edge E)) :
    forgetIncident (vertexLabel R d) = ((graph R).dartPair d).1 := by
  rcases d with ⟨(e | (a | a)),b⟩ <;> cases b <;> rfl

variable [Fintype V] [Fintype E]

/-- The wheel has one more vertex for each dart. -/
theorem vertex_count :
    count (rows R).rotation = count R.rotation + Fintype.card (Dart E) := by
  have centers : count R.rotation = Fintype.card (Incident (G := G)) :=
    count_eq_card_of_label R.rotation incidentHost incidentHost_surjective (fun a b => by
      rw [Fisher.rotation_sameCycle_iff_host]
      constructor
      · intro read
        apply Subtype.ext
        exact read
      · intro read
        exact congrArg Subtype.val read)
  rw [count_eq_card_of_label (rows R).rotation (vertexLabel R) (vertexLabel_surjective R),
    Fintype.card_sum,centers,Nat.add_comm]
  intro a b
  rw [Fisher.rotation_sameCycle_iff_host,← vertexLabel_reads R a,← vertexLabel_reads R b]
  exact forgetIncident_injective.eq_iff

/-- The literal decorated rotation preserves the planar Euler measure. -/
theorem planarEuler_eq :
    (rotationSystem (rows R)).planarEulerMeasure = (rotationSystem R).planarEulerMeasure := by
  have components : (rotationSystem (rows R)).componentCount = (rotationSystem R).componentCount :=
    Nat.card_congr (componentEquiv R)
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  change 2 * ((rotationSystem (rows R)).componentCount : ℤ) - orbitCount (rows R).rotation -
      orbitCount (rows R).facePerm + (Fintype.card (Dart (Edge E)) / 2 : ℕ) =
    2 * ((rotationSystem R).componentCount : ℤ) - orbitCount R.rotation -
      orbitCount R.facePerm + (Fintype.card (Dart E) / 2 : ℕ)
  have edgeHalf {A : Type} [Fintype A] : Fintype.card (Dart A) / 2 = Fintype.card A := by
    simp [Dart,Fintype.card_prod]
  rw [components,← card_orbitQuotient,← card_orbitQuotient,← card_orbitQuotient,← card_orbitQuotient]
  change 2 * ((rotationSystem R).componentCount : ℤ) - count (rows R).rotation -
      count (rows R).facePerm + (Fintype.card (Dart (Edge E)) / 2 : ℕ) =
    2 * ((rotationSystem R).componentCount : ℤ) - count R.rotation -
      count R.facePerm + (Fintype.card (Dart E) / 2 : ℕ)
  rw [vertex_count R,face_count R,edgeHalf,edgeHalf]
  simp only [Edge,Fintype.card_sum,Nat.cast_add]
  ring

/-- A zero Euler measure provides an actual drawing of the
decorated graph, including components made of isolated sites. -/
theorem planar (plane : (rotationSystem R).planarEulerMeasure = 0) : (graph R).Planar :=
  planar_of_rotationMeasure_zero (rows R) ((planarEuler_eq R).trans plane)

end SymPlGH.Bridge.RotationWheel
