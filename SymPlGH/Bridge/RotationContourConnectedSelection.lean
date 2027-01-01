module

public import SymPlGH.Bridge.RotationContourNoncrossing
public import PlanarHom.FisherPolygonEuler

/-!
# One contour from a connected rotation

Selecting an occurrence between distinct components joins two contour
cycles. A selection built by these joins has one contour cycle per
component, with a count loss of one per selected occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open PlanarHom.RadialPotts.Assembly

variable {V E : Type} {G : MultiGraph V E}

private theorem exists_incidentDart [Fintype E] (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) (v : V) :
    ∃ a : Dart E, (G.dartPair a).1 = v := by
  by_contra absent
  have constant : G.EdgeConstant Finset.univ (fun u => u = v) := by
    intro e _
    have source : G.src e ≠ v := fun equal => absent ⟨(e,true), equal⟩
    have target : G.dst e ≠ v := fun equal => absent ⟨(e,false), equal⟩
    exact propext (iff_of_false source target)
  have atAnchor := G.edgeConstant_respects Finset.univ _ constant
    (connected (G.dartPair anchor).1 v)
  exact absent ⟨anchor, atAnchor.mpr rfl⟩

private theorem exists_componentJoin [Fintype E] (selected : Finset E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (separate : ¬ ∀ u v, G.componentSetoid selected u v) :
    ∃ e, e ∉ selected ∧ ¬ G.componentSetoid selected (G.src e) (G.dst e) := by
  have joins : ∃ e, ¬ G.componentSetoid selected (G.src e) (G.dst e) := by
    by_contra! all
    apply separate
    intro u v
    let component (w : V) : G.Components selected := Quotient.mk _ w
    have constant : G.EdgeConstant Finset.univ component :=
      fun e _ => Quotient.sound (all e)
    exact Quotient.exact (G.edgeConstant_respects Finset.univ component constant (connected u v))
  obtain ⟨e, joins⟩ := joins
  refine ⟨e, ?_, joins⟩
  intro member
  exact joins (Relation.EqvGen.rel _ _ ⟨e,member,rfl,rfl⟩)

private theorem componentCount_one [Fintype V] (selected : Finset E) (anchor : V)
    (connected : ∀ u v, G.componentSetoid selected u v) : G.componentCount selected = 1 := by
  rw [MultiGraph.componentCount, ← Nat.card_eq_fintype_card]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ anchor, ?_⟩
  intro component
  induction component using Quotient.inductionOn with
  | _ v => exact Quotient.sound (connected v anchor)

variable [Fintype E] [DecidableEq (Dart E)] (R : RotationRows G)

omit [Fintype E] in
private theorem flipped_step_component (selected : Finset E) (a : Dart E) :
    G.componentSetoid selected (G.dartPair a).1 (G.dartPair (flipped R.rotation selected a)).1 := by
  rw [flipped_apply, R.rotation_host]
  rcases a with ⟨e,b⟩
  by_cases member : e ∈ selected
  · rw [ite_eq_left member]
    have ends : G.componentSetoid selected (G.src e) (G.dst e) :=
      Relation.EqvGen.rel _ _ ⟨e,member,rfl,rfl⟩
    cases b
    · exact ends.symm
    · exact ends
  · rw [ite_eq_right member]

private theorem flipped_cycle_component (selected : Finset E) {a b : Dart E}
    (same : (flipped R.rotation selected).SameCycle a b) :
    G.componentSetoid selected (G.dartPair a).1 (G.dartPair b).1 := by
  let contour := flipped R.rotation selected
  let component (a : Dart E) : G.Components selected := Quotient.mk _ (G.dartPair a).1
  have constant : (permutationGraph contour).EdgeConstant Finset.univ component :=
    fun x _ => Quotient.sound (flipped_step_component R selected x)
  exact Quotient.exact ((permutationGraph contour).edgeConstant_respects Finset.univ component constant
    ((permutation_reach_iff contour a b).mpr same))

private theorem count_flipped_insert_join (selected : Finset E) (e : E) (fresh : e ∉ selected)
    (joins : ¬ G.componentSetoid selected (G.src e) (G.dst e)) :
    count (flipped R.rotation (insert e selected)) + 1 = count (flipped R.rotation selected) := by
  change count (subsetBoundary R.rotation.symm (insert e selected)) + 1 =
    count (subsetBoundary R.rotation.symm selected)
  rw [subsetBoundary_insert _ _ _ fresh]
  apply count_swap_of_separate
  intro same
  exact joins (flipped_cycle_component R selected same.symm)

variable [Fintype V]

private theorem extend_connectedContour (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) (selected : Finset E)
    (cycles : count (flipped R.rotation selected) = G.componentCount selected)
    (balance : count R.rotation = count (flipped R.rotation selected) + selected.card) :
    ∃ S : Finset E, (∀ u v, G.componentSetoid S u v) ∧ count (flipped R.rotation S) = 1 ∧
      count R.rotation = 1 + S.card := by
  induction selected using (measure G.componentCount).wf.induction with
  | h selected ih =>
    by_cases done : ∀ u v, G.componentSetoid selected u v
    · have one : count (flipped R.rotation selected) = 1 :=
        cycles.trans (componentCount_one selected (G.dartPair anchor).1 done)
      exact ⟨selected, done, one, by rw [← one]; exact balance⟩
    · obtain ⟨e, fresh, joins⟩ := exists_componentJoin selected connected done
      have nextComponents := G.componentCount_insert_add_one_of_not_related selected e joins
      have nextCycles := count_flipped_insert_join R selected e fresh joins
      apply ih (insert e selected)
      · show G.componentCount (insert e selected) < G.componentCount selected
        omega
      · omega
      · rw [Finset.card_insert_of_notMem fresh]
        omega

/-- For the supplied connected rotation, reverse an occurrence set
that puts every dart on one contour and pays one cycle per occurrence.
Any dart can be the origin of that contour. -/
theorem exists_connectedContour (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ S : Finset E, (∀ b, (flipped R.rotation S).SameCycle anchor b) ∧
      count R.rotation = 1 + S.card := by
  have emptyCycles : count (flipped R.rotation ∅) = G.componentCount ∅ := by
    simpa only [flipped, subsetBoundary_empty, Equiv.symm_symm, MultiGraph.componentCount_empty] using
      Fisher.rotation_count_of_incident R (exists_incidentDart anchor connected)
  obtain ⟨S, _, one, balance⟩ := extend_connectedContour R anchor connected ∅ emptyCycles (by simp [flipped])
  let C := flipped R.rotation S
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid C)) = 1 at one
  have unique := (Nat.card_eq_one_iff_unique.mp one).1
  refine ⟨S, fun b => ?_, balance⟩
  exact Quotient.exact (unique.elim (Quotient.mk _ anchor) (Quotient.mk _ b))

end SymPlGH.Bridge.RotationContour
