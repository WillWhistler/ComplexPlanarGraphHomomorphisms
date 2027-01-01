/-
Adapted from `undec-formal/Undec/Core/Holant/Source/MapNumberedContraction.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`; module-system wrappers removed; imports resolved to SymPlGH modules; the `noncomputable section` is closed at the end of the file.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.Map.MapEulerSurgery
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.Permutation.PermutationIndexedContractionProtectedRotation

/-!
# Number a finite planar contraction as a MapCode

The vertex and edge permutations are transported through a common dart
numbering. The edge-count identity turns zero Euler measure of the
permutation system into planarity of that map.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Source.FiniteContractionState

open SymPlGH.Source.Permutation

variable (state : FiniteContractionState)

/-- A numbering of the darts of a finite contraction state. -/
def numbering : state.carrier ≃ Fin (@Fintype.card state.carrier state.finite) :=
  @Fintype.equivFin state.carrier state.finite

/-- The map code of a contraction state under its numbering. -/
def numberedMap : MapCode where
  dartCount := @Fintype.card state.carrier state.finite
  rotation := state.numbering.permCongr state.system.left
  pairing := state.numbering.permCongr state.system.right

/-- The numbered map rotates numbered darts by the left permutation. -/
theorem numberedMap_rotation (d : state.carrier) :
    state.numberedMap.rotation (state.numbering d) = state.numbering (state.system.left d) := by
  change state.numbering (state.system.left (state.numbering.symm (state.numbering d))) = _
  rw [Equiv.symm_apply_apply]

/-- The numbered map pairs numbered darts by the right permutation. -/
theorem numberedMap_pairing (d : state.carrier) :
    state.numberedMap.pairing (state.numbering d) = state.numbering (state.system.right d) := by
  change state.numbering (state.system.right (state.numbering.symm (state.numbering d))) = _
  rw [Equiv.symm_apply_apply]

/-- If the right permutation is a fixed-point-free involution, the numbered map is well formed. -/
theorem numberedMap_wellFormed (involutive : Function.Involutive state.system.right)
    (free : ∀ d, state.system.right d ≠ d) : state.numberedMap.WellFormed := by
  refine ⟨(state.numbering.permCongr state.system.left).bijective,?_,?_⟩
  · intro d
    obtain ⟨old,rfl⟩ := state.numbering.surjective d
    rw [state.numberedMap_pairing,state.numberedMap_pairing,involutive]
  · intro d fixed
    obtain ⟨old,rfl⟩ := state.numbering.surjective d
    rw [state.numberedMap_pairing] at fixed
    exact free old (state.numbering.injective fixed)

end SymPlGH.Source.FiniteContractionState

namespace SymPlGH.Source.IndexedContractionPrefix

open SymPlGH.Source.Permutation

variable {I V : Type*} {before : FiniteContractionState}
  {data : IndexedContractionData before I V} {processed : Finset I}
  (stage : IndexedContractionPrefix before data processed)

section ProtectedRow

variable [Fintype I] [DecidableEq I] {J : Type*}

end ProtectedRow

end SymPlGH.Source.IndexedContractionPrefix

end
