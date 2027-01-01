module

public import SymPlGH.Bridge.DiagonalIdentificationSchedule
public import SymPlGH.Problem.CSPConstraintDedupScope

/-!
# Finite surjections as routed diagonal identifications

The occurrence map of a deduplicated public scope is a surjection.
This module constructs a finite schedule of coordinate permutations
and last-pair identifications for any finite surjection, then proves its
table action is exactly pullback along that map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The two final coordinates are identified, with all earlier
coordinates unchanged. -/
def duplicateLastIndex (left : ℕ) :
    Fin (left + 2) → Fin (left + 1) :=
  Fin.lastCases (Fin.last left) id

/-- The duplicate-last index map fixes the old indices. -/
@[simp] theorem duplicateLastIndex_castSucc (left : ℕ)
    (index : Fin (left + 1)) :
    duplicateLastIndex left index.castSucc = index := by
  simp [duplicateLastIndex]

/-- The duplicate-last index map sends the new last index to the old last index. -/
@[simp] theorem duplicateLastIndex_last (left : ℕ) :
    duplicateLastIndex left (Fin.last (left + 1)) =
      Fin.last left := by
  simp [duplicateLastIndex]

/-- Appending a copy of the last entry to an assignment is reindexing it by the duplicating map. -/
theorem snoc_duplicateLastIndex (left : ℕ)
    (assignment : Fin (left + 1) → Domain d) :
    Fin.snoc assignment (assignment (Fin.last left)) =
      assignment ∘ duplicateLastIndex left := by
  funext index
  refine Fin.lastCases ?_ (fun earlier => ?_) index
  · simp
  · simp

/-- The two final positions before a last-pair identification. -/
def penultimateIndex (left : ℕ) : Fin (left + 2) :=
  (Fin.last left).castSucc

/-- The last index of `Fin (left + 2)`. -/
def finalIndex (left : ℕ) : Fin (left + 2) :=
  Fin.last (left + 1)

/-- The penultimate and final indices differ. -/
theorem penultimateIndex_ne_finalIndex (left : ℕ) :
    penultimateIndex left ≠ finalIndex left := by
  exact Fin.castSucc_ne_last _

/-- A concrete two-swap permutation sending the final two cable
positions to any selected distinct pair. Its table can be computed
directly from the two numeric indices, without finite search. -/
def explicitPermutationLastPair (left : ℕ)
    (first second : Fin (left + 2)) :
    Equiv.Perm (Fin (left + 2)) :=
  let firstSwap := Equiv.swap (penultimateIndex left) first
  let secondPreimage := firstSwap.symm second
  (Equiv.swap (finalIndex left) secondPreimage).trans firstSwap

/-- The last-pair permutation sends the penultimate index to `first`. -/
theorem explicitPermutationLastPair_first (left : ℕ)
    (first second : Fin (left + 2))
    (hne : first ≠ second) :
    explicitPermutationLastPair left first second
        (penultimateIndex left) = first := by
  let firstSwap := Equiv.swap (penultimateIndex left) first
  let secondPreimage := firstSwap.symm second
  have hpre : penultimateIndex left ≠ secondPreimage := by
    intro h
    apply hne
    calc
      first = firstSwap (penultimateIndex left) :=
        (Equiv.swap_apply_left _ _).symm
      _ = firstSwap secondPreimage := congrArg firstSwap h
      _ = second := firstSwap.apply_symm_apply second
  have hfixed : (Equiv.swap (finalIndex left) secondPreimage)
      (penultimateIndex left) = penultimateIndex left :=
    Equiv.swap_apply_of_ne_of_ne
      (penultimateIndex_ne_finalIndex left) hpre
  change firstSwap
    ((Equiv.swap (finalIndex left) secondPreimage)
      (penultimateIndex left)) = first
  rw [hfixed]
  exact Equiv.swap_apply_left _ _

/-- The last-pair permutation sends the final index to `second`. -/
theorem explicitPermutationLastPair_second (left : ℕ)
    (first second : Fin (left + 2)) :
    explicitPermutationLastPair left first second
        (finalIndex left) = second := by
  simp [explicitPermutationLastPair, Equiv.swap_apply_left]

/-- The concrete route used after finding an equal-valued pair. -/
def deterministicReductionRoute (left : ℕ)
    (first second : Fin (left + 2)) :
    Equiv.Perm (Fin (left + 2)) :=
  (explicitPermutationLastPair left first second).symm

/-- The smaller numeric occurrence map after deleting one duplicate
coordinate. Its table is obtained by reading the routed source row at
all but the final position. -/
def deterministicReducedIndex (left target : ℕ)
    (index : Fin (left + 2) → Fin target)
    (first second : Fin (left + 2)) :
    Fin (left + 1) → Fin target :=
  fun earlier => index
    (explicitPermutationLastPair left first second earlier.castSucc)

/-- If two distinct indices have the same image, the index map factors through the reduction route
    merging them, the map duplicating the last index, and the reduced index map. -/
theorem deterministicReducedIndex_factor
    (left target : ℕ)
    (index : Fin (left + 2) → Fin target)
    (first second : Fin (left + 2))
    (hne : first ≠ second)
    (hequal : index first = index second) :
    index =
      deterministicReducedIndex left target index first second ∘
        duplicateLastIndex left ∘
          deterministicReductionRoute left first second := by
  let toPair := explicitPermutationLastPair left first second
  have hfirst := explicitPermutationLastPair_first left first second hne
  have hsecond := explicitPermutationLastPair_second left first second
  have hfactor : index ∘ toPair =
      deterministicReducedIndex left target index first second ∘
        duplicateLastIndex left := by
    funext position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · simp only [Function.comp_apply, duplicateLastIndex_last]
      change index (toPair (finalIndex left)) =
        index (toPair (penultimateIndex left))
      rw [hfirst, hsecond]
      exact hequal.symm
    · simp only [Function.comp_apply, duplicateLastIndex_castSucc,
        deterministicReducedIndex]
      rfl
  funext position
  have h := congrFun hfactor (toPair.symm position)
  simpa [deterministicReductionRoute, toPair,
    Function.comp_def] using h

/-- Identifying two positions with the same image keeps a surjective index map surjective. -/
theorem deterministicReducedIndex_surjective
    (left target : ℕ)
    (index : Fin (left + 2) → Fin target)
    (hsurj : Function.Surjective index)
    (first second : Fin (left + 2))
    (hne : first ≠ second)
    (hequal : index first = index second) :
    Function.Surjective
      (deterministicReducedIndex left target index first second) := by
  intro value
  obtain ⟨original, horiginal⟩ := hsurj value
  let route := deterministicReductionRoute left first second
  refine ⟨duplicateLastIndex left (route original), ?_⟩
  have hfactor := deterministicReducedIndex_factor
    left target index first second hne hequal
  have h := congrFun hfactor original
  have hvalue : index original = value := horiginal
  simpa [route, Function.comp_def] using h.symm.trans hvalue

end SymPlGH.Bridge
