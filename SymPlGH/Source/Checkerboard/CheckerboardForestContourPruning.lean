module

public import SymPlGH.Source.Checkerboard.CheckerboardForestContourOrbits
public import SymPlGH.Source.Permutation.PermutationFirstReturnPendantCycle
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Contour order survives trimming the original forest

A subtree that retains the connections between marked endpoint
vertices has the same marked contour successor. Each removed
edge only cuts away a branch that carries no marked endpoint.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation

variable {source : MapCode} (well : source.WellFormed)
variable {D : Type*} [Finite D] {returned : Perm D} {origin : D → Fin source.dartCount}

private theorem contour_join_unmarked (p : Perm (Fin source.dartCount))
    {small full : Set source.CanonicalEdgeDart} (edge : source.CanonicalEdgeDart)
    (injective : Function.Injective origin)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full)
    (included : small ⊆ full) (new : edge ∉ small) (selected : edge ∈ full)
    (keeps : ∀ d e, NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full ⟦origin d⟧ ⟦origin e⟧ → NamedEdgeConnected (source.checkerboardEdgeSource p)
      (source.checkerboardEdgeTarget p) small ⟦origin d⟧ ⟦origin e⟧) :
    FirstReturnOnEmbedding (p * checkerboardForestDartSwap well (insert edge small)) returned origin ↔
      FirstReturnOnEmbedding (p * checkerboardForestDartSwap well small) returned origin := by
  classical
  let a := source.pairing edge.val
  let b := edge.val
  let before := p * checkerboardForestDartSwap well small
  have classes (x y : Fin source.dartCount) := checkerboardForestDartSwap_sameCycle_iff well p small
    (forest.mono included) x y
  have apart : ¬before.SameCycle a b := by
    intro joined
    apply forest edge selected
    apply namedEdgeConnected_mono _ _ _ _ _ (EqvGen.symm _ _ ((classes a b).mp joined))
    intro f live
    exact ⟨included live,fun equal => new ((Set.mem_singleton_iff.mp equal) ▸ live)⟩
  have unmarked : (∀ d, ¬before.SameCycle b (origin d)) ∨ (∀ d, ¬before.SameCycle a (origin d)) := by
    by_cases right : ∀ d, ¬before.SameCycle b (origin d)
    · exact Or.inl right
    obtain ⟨s,fromB⟩ := not_forall.mp right
    right
    intro t fromA
    have fromB := not_not.mp fromB
    have bridge : NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
        full ⟦b⟧ ⟦a⟧ := EqvGen.rel _ _ ⟨edge,selected,rfl,rfl⟩
    have reach := namedEdgeConnected_mono (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) included
    have walk := EqvGen.trans _ _ _ (EqvGen.symm _ _ (reach _ _ ((classes b (origin s)).mp fromB)))
      (EqvGen.trans _ _ _ bridge (reach _ _ ((classes a (origin t)).mp fromA)))
    have inSmall := (classes (origin s) (origin t)).mpr (keeps s t walk)
    exact apart (fromA.trans (inSmall.symm.trans fromB.symm))
  have name : source.checkerboardEdgeName well b = edge := Subtype.ext (min_eq_left edge.prop.le)
  have joins : p * checkerboardForestDartSwap well (insert edge small) = before * swap a b := by
    change p * checkerboardForestDartSwap well (insert edge small) =
      (p * checkerboardForestDartSwap well small) * swap (source.pairing b) b
    rw [← name,checkerboardForestDartSwap_insert well small b (name.symm ▸ new),mul_assoc]
  rw [joins]
  rcases unmarked with fromB | fromA
  · exact firstReturnOnEmbedding_mul_swap_unmarked_cycle_iff injective apart fromB
  · rw [swap_comm]
    exact firstReturnOnEmbedding_mul_swap_unmarked_cycle_iff injective (fun same => apart same.symm) fromA

/-- The same literal successor survives replacing a forest by any
subforest preserving all of its connections between marked
endpoints. This applies independently to either shore of a track. -/
theorem checkerboardForestFirstReturn_prune (p : Perm (Fin source.dartCount))
    {small full : Set source.CanonicalEdgeDart}
    (injective : Function.Injective origin)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full)
    (included : small ⊆ full)
    (keeps : ∀ d e, NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full ⟦origin d⟧ ⟦origin e⟧ → NamedEdgeConnected (source.checkerboardEdgeSource p)
      (source.checkerboardEdgeTarget p) small ⟦origin d⟧ ⟦origin e⟧) :
    FirstReturnOnEmbedding (p * checkerboardForestDartSwap well full) returned origin ↔
      FirstReturnOnEmbedding (p * checkerboardForestDartSwap well small) returned origin := by
  classical
  let _ : Finite source.CanonicalEdgeDart := inferInstanceAs (Finite {d : Fin source.dartCount // d < source.pairing d})
  let predicate (edges : Set source.CanonicalEdgeDart) := small ⊆ edges ∧
    (FirstReturnOnEmbedding (p * checkerboardForestDartSwap well edges) returned origin ↔
      FirstReturnOnEmbedding (p * checkerboardForestDartSwap well small) returned origin)
  have atFull : predicate full := by
    refine (Set.toFinite full).induction_to small included ⟨Set.Subset.rfl,Iff.rfl⟩ ?_
    intro edges strict previous
    obtain ⟨edge,selected,fresh⟩ := Set.exists_of_ssubset strict
    have iffPrevious := contour_join_unmarked well (returned := returned) p edge injective forest strict.le fresh selected
      (fun d e joins => namedEdgeConnected_mono _ _ previous.1 _ _ (keeps d e joins))
    exact ⟨edge,⟨selected,fresh⟩,previous.1.trans (Set.subset_insert _ _),iffPrevious.trans previous.2⟩
  exact atFull.2

end SymPlGH.Source.MapCode
