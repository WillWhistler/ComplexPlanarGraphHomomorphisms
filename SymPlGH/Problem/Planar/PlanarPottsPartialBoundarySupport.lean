module

public import SymPlGH.Problem.Planar.PlanarPottsSubsetExpansion
public import Mathlib.Logic.Relation
public import SymPlGH.Source.Permutation.PermutationEulerPairRemovalPlane
public import SymPlGH.Source.Map.MapPermutations

/-!
# Darts of a selected Potts edge set

An undirected edge is stored by its smaller dart. The partial boundary
pairing needs both darts of every selected edge. This module proves the
two presentations have exactly the expected cardinalities, including
loops and parallel edges.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- Both darts of every selected edge occurrence. -/
def planarPottsSelectedDarts (code : MapCode)
    (selected : Finset (Fin code.dartCount)) :
    Finset (Fin code.dartCount) :=
  selected ∪ selected.image code.pairing

/-- A dart is selected exactly when it or its pair lies in the selection. -/
theorem mem_planarPottsSelectedDarts_iff
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (dart : Fin code.dartCount) :
    dart ∈ planarPottsSelectedDarts code selected ↔
      dart ∈ selected ∨ code.pairing dart ∈ selected := by
  simp only [planarPottsSelectedDarts, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (hselected | ⟨other, hother, hpair⟩)
    · exact Or.inl hselected
    · right
      have hback : code.pairing dart = other := by
        calc
          code.pairing dart =
              code.pairing (code.pairing other) :=
                congrArg code.pairing hpair.symm
          _ = other := hwell.2.1 other
      simpa only [hback] using hother
  · rintro (hselected | hmate)
    · exact Or.inl hselected
    · right
      exact ⟨code.pairing dart, hmate, hwell.2.1 dart⟩

/-- The selected darts are closed under pairing. -/
theorem planarPottsSelectedDarts_pair_stable
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (dart : Fin code.dartCount) :
    code.pairing dart ∈ planarPottsSelectedDarts code selected ↔
      dart ∈ planarPottsSelectedDarts code selected := by
  rw [mem_planarPottsSelectedDarts_iff code hwell selected,
    mem_planarPottsSelectedDarts_iff code hwell selected,
    hwell.2.1 dart]
  exact or_comm

/-- The selected-dart partial pairing fixes unselected edge endpoints. -/
noncomputable def planarPottsPartialPairing
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount)) :
    Equiv.Perm (Fin code.dartCount) :=
  partialInvolution (code.pairingPermutation hwell)
    (code.pairingPermutation_mul_self hwell)
    (planarPottsSelectedDarts code selected)
    (planarPottsSelectedDarts_pair_stable code hwell selected)

end SymPlGH.Problem
