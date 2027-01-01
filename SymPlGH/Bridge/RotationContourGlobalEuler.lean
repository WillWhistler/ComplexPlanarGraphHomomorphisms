module

public import SymPlGH.Bridge.RotationContourEulerSystem
public import PlanarHom.FisherIncidenceOrdering

/-!
# Global Euler counts for rotation rows with isolated vertices

An isolate contributes a graph component but has no vertex or face cycle.
Separating these vertices relates the multigraph Euler equation to the
Euler measure on the finite dart carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Source.Permutation

variable {V E : Type} {G : MultiGraph V E} [Fintype V] [Fintype E]
variable [DecidableEq (Dart E)] (R : RotationRows G)

private abbrev incident (v : V) : Prop := ∃ a : Dart E, (G.dartPair a).1 = v

private def incidentLabel (a : Dart E) : {v : V // incident (G := G) v} :=
  ⟨(G.dartPair a).1, a, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq (Dart E)] in
private theorem incidentLabel_surjective : Function.Surjective (incidentLabel (G := G)) := by
  rintro ⟨v,a,ha⟩
  exact ⟨a,Subtype.ext ha⟩

/-- The rotation has one orbit per incident vertex. -/
theorem rotation_orbitCount_eq_incident :
    orbitCount R.rotation = Fintype.card {v : V // ∃ a : Dart E, (G.dartPair a).1 = v} :=
  (card_orbitQuotient R.rotation).symm.trans
    (count_eq_card_of_label R.rotation incidentLabel incidentLabel_surjective (by
      intro a b
      rw [Subtype.ext_iff]
      exact Fisher.rotation_sameCycle_iff_host R a b))

omit [Fintype V] in
private theorem connected_same_host (a b : Dart E)
    (h : (G.dartPair a).1 = (G.dartPair b).1) :
    (rotationSystem R).Connected a b := by
  obtain ⟨n,hn⟩ := R.exists_rotation_iterate_of_sameHost a b h
  have steps (i : ℕ) : (rotationSystem R).Connected a (R.rotation^[i] a) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))
  exact hn ▸ steps n

omit [Fintype V] in
private theorem host_connected (a b : Dart E) (h : (rotationSystem R).Connected a b) :
    G.componentSetoid Finset.univ (G.dartPair a).1 (G.dartPair b).1 := by
  induction h with
  | rel a b step =>
    rcases step with first | second
    · change R.rotation a = b at first
      rw [← first,R.rotation_host]
    · change reversePerm E a = b at second
      rw [← second]
      exact G.dart_hosts_connected a
  | refl => exact .refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

private abbrev Isolate := {v : V // ¬ incident (G := G) v}

private def componentLabel (v : V) :
    (rotationSystem R).ComponentQuotient ⊕ Isolate (G := G) :=
  if h : incident (G := G) v then .inl (Quotient.mk _ (Classical.choose h))
  else .inr ⟨v,h⟩

omit [Fintype V] in
private theorem componentLabel_dart (a : Dart E) :
    componentLabel R (G.dartPair a).1 = .inl (Quotient.mk _ a) := by
  have h : ∃ b : Dart E, (G.dartPair b).1 = (G.dartPair a).1 := ⟨a,rfl⟩
  change (if hb : incident (G := G) _ then _ else _) = _
  rw [dite_eq_left h]
  exact congrArg Sum.inl (Quotient.sound
    (connected_same_host R _ a (Classical.choose_spec h)))

private def graphComponentLabel : G.Components Finset.univ →
    (rotationSystem R).ComponentQuotient ⊕ Isolate (G := G) :=
  Quotient.lift (componentLabel R) (by
    intro u v connected
    exact G.edgeConstant_respects Finset.univ (componentLabel R) (by
      intro e _
      have src := componentLabel_dart R (e,true)
      have dst := componentLabel_dart R (e,false)
      change componentLabel R (G.src e) = _ at src
      change componentLabel R (G.dst e) = _ at dst
      rw [src,dst]
      exact congrArg Sum.inl (Quotient.sound
        (show (rotationSystem R).Connected (e,true) (e,false) from .rel _ _ (Or.inr rfl))))
      connected)

private def componentHost :
    (rotationSystem R).ComponentQuotient ⊕ Isolate (G := G) → G.Components Finset.univ :=
  Sum.elim (Quotient.lift (fun a => Quotient.mk _ (G.dartPair a).1)
    (fun _ _ h => Quotient.sound (host_connected R _ _ h)))
    (fun v => Quotient.mk _ v.val)

private def graphComponentEquiv :
    G.Components Finset.univ ≃
      (rotationSystem R).ComponentQuotient ⊕ Isolate (G := G) where
  toFun := graphComponentLabel R
  invFun := componentHost R
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | _ v =>
      change componentHost R (componentLabel R v) = Quotient.mk _ v
      by_cases h : ∃ a : Dart E, (G.dartPair a).1 = v
      · rw [componentLabel,dite_eq_left h]
        exact congrArg (Quotient.mk _) (Classical.choose_spec h)
      · rw [componentLabel,dite_eq_right h]
        rfl
  right_inv := by
    rintro (c | ⟨v,h⟩)
    · induction c using Quotient.inductionOn with
      | _ a => exact componentLabel_dart R a
    · change componentLabel R v = .inr ⟨v,h⟩
      rw [componentLabel,dite_eq_right h]

omit [Fintype V] [Fintype E] [DecidableEq (Dart E)] in
private theorem isolate_iff_degree_zero [Fintype E] (v : V) :
    ¬ incident (G := G) v ↔ G.selectedDegree Finset.univ v = 0 := by
  rw [G.degree_eq_dartCard,Fintype.card_eq_zero_iff]
  constructor
  · intro noDart
    exact ⟨fun ⟨⟨e,b⟩,h⟩ => noDart ⟨(e,!b), by cases b <;> exact h⟩⟩
  · rintro empty ⟨⟨e,b⟩,h⟩
    exact empty.false ⟨(e,!b), by cases b <;> exact h⟩

omit [DecidableEq (Dart E)] in
private theorem isolate_card_eq : Fintype.card (Isolate (G := G)) =
    Fintype.card {v : V // G.selectedDegree Finset.univ v = 0} :=
  Fintype.card_congr (Equiv.subtypeEquivRight (isolate_iff_degree_zero (G := G)))

/-- For any rotation rows, the graph count is the dart component count
plus the number of isolated vertices. -/
theorem componentCount_eq_dartComponents_add_isolates :
    G.componentCount Finset.univ = (rotationSystem R).componentCount +
      Fintype.card {v : V // G.selectedDegree Finset.univ v = 0} := by
  have card := Nat.card_congr (graphComponentEquiv R)
  simpa only [MultiGraph.componentCount,Nat.card_eq_fintype_card,Fintype.card_sum,
    PermutationSystem.componentCount,isolate_card_eq] using card

/-- Convert the global Euler equation with its explicit isolate correction
to zero Euler measure on the darts. -/
theorem rotationMeasure_zero_of_globalEuler
    (euler : Fintype.card V + count R.facePerm +
      Fintype.card {v : V // G.selectedDegree Finset.univ v = 0} =
      Fintype.card E + 2 * G.componentCount Finset.univ) :
    (rotationSystem R).planarEulerMeasure = 0 := by
  have split : orbitCount R.rotation +
      Fintype.card {v : V // G.selectedDegree Finset.univ v = 0} = Fintype.card V := by
    rw [rotation_orbitCount_eq_incident, ← isolate_card_eq (G := G)]
    exact Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl (incident (G := G))))
  have face : orbitCount ((rotationSystem R).left * (rotationSystem R).right) =
      count R.facePerm :=
    (card_orbitQuotient ((rotationSystem R).left * (rotationSystem R).right)).symm
  have edge : Fintype.card (Dart E) / 2 = Fintype.card E := by
    simp [Dart,Fintype.card_prod]
  rw [componentCount_eq_dartComponents_add_isolates R] at euler
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  rw [face,edge]
  change 2 * ((rotationSystem R).componentCount : ℤ) - (orbitCount R.rotation : ℤ) -
    (count R.facePerm : ℤ) + (Fintype.card E : ℤ) = 0
  omega

end SymPlGH.Bridge.RotationContour
