module

public import SymPlGH.Source.Checkerboard.CheckerboardForestDartSwap
public import SymPlGH.Source.Permutation.PermutationContractionMergedOrbits
public import Mathlib.Data.Set.Finite.Basic

/-!
# Orbits of a rewired original forest contour

One incoming permutation arrow moves across each selected named
edge. Forest acyclicity makes each such rewire a join of two
distinct old cycles, including components with no active flag.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm Relation

/-- Right-multiplying by a transposition between distinct cycles
joins exactly those two orbit classes. -/
theorem sameCycle_mul_swap_iff_join {D : Type*} [Fintype D] [DecidableEq D]
    (p : Perm D) (a b x y : D) (apart : ¬p.SameCycle a b) :
    (p * swap a b).SameCycle x y ↔
      EqvGen (fun u v => p.SameCycle u v ∨ u = a ∧ v = b) x y := by
  have inverse : (p * swap a b)⁻¹ = swap a b * p⁻¹ := rfl
  have apartInv : ¬(p⁻¹).SameCycle a b := fun h => apart (sameCycle_inv.mp h)
  have joined :
      (swap a b * p⁻¹).SameCycle x y ↔
        EqvGen (fun u v => (p⁻¹).SameCycle u v ∨ u = a ∧ v = b) x y := by
    constructor
    · intro after
      exact (normaliseMergedOrbit_eq_iff_join p⁻¹ a b x y apartInv).mp
        (normaliseMergedOrbit_eq_of_joined_sameCycle apartInv after)
    · let _ : IsEquiv D (swap a b * p⁻¹).SameCycle :=
        { refl := fun _ => SameCycle.refl _ _, symm := fun _ _ h => h.symm, trans := fun _ _ _ h k => h.trans k }
      apply Relation.eqvGen_le
      intro u v step
      rcases step with previous | ⟨rfl,rfl⟩
      · exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle apartInv previous
      · exact sameCycle_swap_mul_of_not_sameCycle apartInv
  rw [← sameCycle_inv, inverse, joined]
  simp only [sameCycle_inv]

end SymPlGH.Source.Permutation

namespace SymPlGH.Source

/-- Restricting the named edge set of a forest keeps it acyclic. -/
theorem NamedEdgeForest.mono {E V : Type*} {source target : E → V} {small full : Set E}
    (forest : NamedEdgeForest source target full) (included : small ⊆ full) :
    NamedEdgeForest source target small := by
  intro edge comes reconnect
  exact forest edge (included comes)
    (namedEdgeConnected_mono _ _ (Set.sdiff_subset_sdiff_left included) _ _ reconnect)

end SymPlGH.Source

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation

variable {source : MapCode} (well : source.WellFormed)

/-- The original contour cycles are the components of a named
edge forest on the original permutation's orbit classes. -/
theorem checkerboardForestDartSwap_sameCycle_iff (p : Perm (Fin source.dartCount))
    (edges : Set source.CanonicalEdgeDart)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges)
    (x y : Fin source.dartCount) :
    (p * checkerboardForestDartSwap well edges).SameCycle x y ↔
      NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges ⟦x⟧ ⟦y⟧ := by
  classical
  let _ : Finite source.CanonicalEdgeDart := inferInstanceAs (Finite {d : Fin source.dartCount // d < source.pairing d})
  revert forest x y
  induction edges, Set.toFinite edges using Set.Finite.induction_on with
  | empty =>
    intro _ x y
    simp only [checkerboardForestDartSwap_empty,mul_one]
    constructor
    · intro same
      rw [show (⟦x⟧ : OrbitQuotient p) = ⟦y⟧ from Quotient.sound same]
      exact EqvGen.refl _
    · intro connected
      have same : (⟦x⟧ : OrbitQuotient p) = ⟦y⟧ := by
        apply (Relation.eqvGen_le (r' := (· = ·)) ?_) _ _ connected
        rintro _ _ ⟨_,impossible,_⟩
        exact False.elim impossible
      exact Quotient.exact same
  | @insert edge edges fresh finite ih =>
    intro forest x y
    have smaller : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges :=
      forest.mono (Set.subset_insert edge edges)
    have old := ih smaller
    have representative : source.checkerboardEdgeName well edge.val = edge :=
      Subtype.ext (min_eq_left edge.prop.le)
    have separate : ¬(p * checkerboardForestDartSwap well edges).SameCycle
        (source.pairing edge.val) edge.val := by
      intro cycle
      apply forest edge (Set.mem_insert _ _)
      apply namedEdgeConnected_mono _ _ _ _ _ (EqvGen.symm _ _ ((old _ _).mp cycle))
      intro e oldEdge
      refine ⟨Set.mem_insert_of_mem _ oldEdge,?_⟩
      rintro rfl
      exact fresh oldEdge
    have swapExact := checkerboardForestDartSwap_insert well edges edge.val (representative.symm ▸ fresh)
    rw [representative] at swapExact
    let _ : IsEquiv (Fin source.dartCount) (p * checkerboardForestDartSwap well edges).SameCycle :=
      { refl := fun _ => SameCycle.refl _ _, symm := fun _ _ h => h.symm, trans := fun _ _ _ h k => h.trans k }
    rw [swapExact,← mul_assoc,sameCycle_mul_swap_iff_join _ _ _ _ _ separate,eqvGen_join_iff,
      namedEdgeConnected_insert]
    simp only [old,checkerboardEdgeSource,checkerboardEdgeTarget]
    tauto

end SymPlGH.Source.MapCode
