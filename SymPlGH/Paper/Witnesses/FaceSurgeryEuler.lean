module

public import SymPlGH.Bridge.RotationContourEulerSystem

/-!
# Planarity from a lower bound on the number of faces

For a connected multigraph with an edge, every rotation system satisfies
`V + F ≤ E + 2`: its genus is nonnegative. Hence a rotation system with at least
`E + 2 - V` faces has genus zero, and the graph is planar. Surgeries inside one
face are proved planar this way: it suffices to exhibit enough pairwise distinct
faces of the new rotation system.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour

variable {V E : Type} {G : PlanarHom.MultiGraph V E} [Fintype V] [Fintype E] [DecidableEq (Dart E)]

/-- In a connected multigraph, any two darts are joined by rotation and reversal steps. -/
theorem rotationSystem_connected_of_connected (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) (a b : Dart E) :
    (rotationSystem R).Connected a b := by
  let _ : Nonempty E := ⟨anchor.1⟩
  have incident := Fisher.incident_of_connected connected
  have reachable := Fisher.polygon_connected R incident connected a b
  induction reachable with
  | rel a b step =>
    obtain ⟨e,_,rfl,rfl⟩ := step
    cases e with
    | inl e => exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | inr e => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ path => exact Relation.EqvGen.symm _ _ path
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- A type has half as many edges as darts. -/
theorem card_dart_div_two {A : Type} [Fintype A] :
    Fintype.card (Dart A) / 2 = Fintype.card A := by
  simp [Dart, Fintype.card_prod]

/-- The rotation system of a connected multigraph with an edge has one component. -/
theorem componentCount_rotationSystem (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    (rotationSystem R).componentCount = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ anchor, ?_⟩
  intro orbit
  induction orbit using Quotient.inductionOn with
  | _ a =>
    exact Quotient.sound (rotationSystem_connected_of_connected R anchor connected a anchor)

/-- **Nonnegative genus.** A rotation system of a connected multigraph with an
edge has at most `E + 2 - V` faces. -/
theorem card_add_faceCount_le (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    Fintype.card V + count R.facePerm ≤ Fintype.card E + 2 := by
  let _ : Nonempty E := ⟨anchor.1⟩
  have one := componentCount_rotationSystem R anchor connected
  have vertexCount : count R.rotation = Fintype.card V :=
    Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connected)
  let _ : LinearOrder (Dart E) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have lower : 0 ≤ (rotationSystem R).planarEulerMeasure := by
    apply (rotationSystem R).planarEulerMeasure_nonnegative
    · rintro ⟨e,b⟩
      cases b <;> rfl
    · rintro ⟨e,b⟩ eq
      have direction : (!b) = b := congrArg Prod.snd eq
      cases b <;> simp at direction
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at lower
  rw [card_dart_div_two, one, ← card_orbitQuotient, ← card_orbitQuotient] at lower
  change 0 ≤ 2 * ((1 : ℕ) : ℤ) - (count R.rotation : ℤ) - (count R.facePerm : ℤ) +
    (Fintype.card E : ℤ) at lower
  rw [vertexCount] at lower
  omega

/-- **Planarity from enough faces.** A connected multigraph with an edge and a
rotation system with at least `E + 2 - V` faces is planar. -/
theorem planar_of_faceCount_ge (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (bound : Fintype.card E + 2 ≤ Fintype.card V + count R.facePerm) : G.Planar :=
  planar_of_connectedEulerRotation R anchor connected
    (le_antisymm (card_add_faceCount_le R anchor connected) bound)

end SymPlGH.Paper.Witnesses
