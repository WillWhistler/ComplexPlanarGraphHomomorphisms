module

public import SymPlGH.Bridge.RotationContourComponentRows
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity
public import PlanarHom.FisherRotationConnected

/-!
# From a zero Euler measure to component Euler equations

The graph components restrict the stored rotation and the opposite-dart
pairing together. The finite permutation Euler measure passes to each
such restriction. In an edgeful component its generated dart relation
has one class, so measure zero reads as the connected Euler equation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Source.Permutation

variable {V E : Type} {G : MultiGraph V E}
variable [DecidableEq (Dart E)]

/-- The two generators of the actual typed rotation system. -/
def rotationSystem (R : RotationRows G) : PermutationSystem (Dart E) :=
  ⟨R.rotation, reversePerm E⟩

variable [Fintype V] [Fintype E] (R : RotationRows G)

private theorem rotationSystem_connected (anchor : Dart E)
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

private theorem connectedEuler_of_measure_zero (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (measure : (rotationSystem R).planarEulerMeasure = 0) :
    Fintype.card V + count R.facePerm = Fintype.card E + 2 := by
  let _ : Nonempty E := ⟨anchor.1⟩
  have one : (rotationSystem R).componentCount = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨Quotient.mk _ anchor, ?_⟩
    intro orbit
    induction orbit using Quotient.inductionOn with
    | _ a => exact Quotient.sound (rotationSystem_connected R anchor connected a anchor)
  have vertexCount : orbitCount R.rotation = Fintype.card V :=
    (card_orbitQuotient R.rotation).symm.trans
      (Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connected))
  have faceCount : orbitCount (R.rotation * reversePerm E) = count R.facePerm :=
    (card_orbitQuotient (R.rotation * reversePerm E)).symm
  have edgeCount : Fintype.card (Dart E) / 2 = Fintype.card E := by
    simp [Dart, Fintype.card_prod]
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at measure
  change 2 * ((rotationSystem R).componentCount : ℤ) - (orbitCount R.rotation : ℤ) -
    (orbitCount (R.rotation * reversePerm E) : ℤ) + ((Fintype.card (Dart E) / 2 : ℕ) : ℤ) = 0 at measure
  rw [one,vertexCount,faceCount,edgeCount] at measure
  omega

namespace Component

variable (c : Index G)

omit [Fintype V] in
private theorem rotation_class (a : Dart E) :
    edgeClass G (R.rotation a).1 = edgeClass G a.1 :=
  (edgeClass_dartHost G (R.rotation a)).trans
    ((congrArg (vertexClass G) (R.rotation_host a)).trans (edgeClass_dartHost G a).symm)

private def dartEquiv :
    Dart (Edge G c) ≃ {a : Dart E // edgeClass G a.1 = c} where
  toFun a := ⟨liftDart G a,a.1.prop⟩
  invFun a := (⟨a.val.1,a.prop⟩,a.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
private theorem invariant_left (a : Dart E) :
    edgeClass G ((rotationSystem R).left a).1 = c ↔ edgeClass G a.1 = c := by
  change edgeClass G (R.rotation a).1 = c ↔ edgeClass G a.1 = c
  rw [rotation_class]

private def systemIso :
    (rotationSystem (rows G R c)).Isomorphism
      ((rotationSystem R).invariantPart (fun a => edgeClass G a.1 = c)
        (invariant_left R c) (fun _ => Iff.rfl)) where
  pointEquiv := dartEquiv c
  left_commutes a := Subtype.ext (liftDart_rotation G R c a)
  right_commutes _ := rfl

end Component

private theorem reversePair_involutive (E : Type) : Function.Involutive (reversePerm E) := by
  rintro ⟨e,b⟩
  cases b <;> rfl

private theorem reversePair_ne {E : Type} (a : Dart E) : reversePerm E a ≠ a := by
  rcases a with ⟨e,b⟩
  intro equal
  have bit : Bool.not b = b := congrArg Prod.snd equal
  cases b <;> simp at bit

omit [Fintype V] in
/-- A component of a planar rotation system has Euler measure zero. -/
theorem componentMeasure_zero (c : Component.Index G)
    (zero : (rotationSystem R).planarEulerMeasure = 0) :
    (rotationSystem (Component.rows G R c)).planarEulerMeasure = 0 := by
  let _ : LinearOrder (Dart E) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have restricted := (rotationSystem R).invariantPart_planarEulerMeasure_zero
    (fun a => Component.edgeClass G a.1 = c) (Component.invariant_left R c) (fun _ => Iff.rfl)
    (reversePair_involutive E) reversePair_ne zero
  refine (Component.systemIso R c).planarEulerMeasure_eq.trans ?_
  let restrictedSystem :=
    (rotationSystem R).invariantPart (fun a => Component.edgeClass G a.1 = c)
      (Component.invariant_left R c) (fun _ => Iff.rfl)
  -- Both constructions enumerate the same dart subtype with their own Fintype instances.
  exact (restrictedSystem.planarEulerMeasure_eq_of_instances _ _ _ _).trans restricted

/-- The literal graph components satisfy the connected Euler equation
whenever the stored two-permutation system has zero Euler measure. -/
theorem componentEuler_of_measure_zero
    (zero : (rotationSystem R).planarEulerMeasure = 0) : Component.Euler G R := by
  intro c hasEdge
  obtain ⟨edge⟩ := hasEdge
  have localZero := componentMeasure_zero R c zero
  simpa only [Nat.card_eq_fintype_card] using
    connectedEuler_of_measure_zero (Component.rows G R c) (edge,true) (Component.connected G c) localZero

/-- Recover actual ordinary planarity from the Euler measure of the
supplied finite rotation, including isolated vertices. -/
theorem planar_of_rotationMeasure_zero
    (zero : (rotationSystem R).planarEulerMeasure = 0) : G.Planar :=
  Component.planar_of_euler G R (componentEuler_of_measure_zero R zero)

end SymPlGH.Bridge.RotationContour
