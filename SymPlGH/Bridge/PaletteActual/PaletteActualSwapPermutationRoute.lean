module

public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapWordProgram
public import Mathlib.GroupTheory.Perm.Sign
/-!
# Physical adjacent routes for arbitrary finite wire permutations

The physical slot at index `i` exchanges exactly the coordinates
swapped by Mathlib's adjacent transposition. The chronological
gadget-word convention is compared with permutation multiplication
before using Mathlib's positive-word generation theorem. No bound is
claimed for extracting the word from a permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The two actual crossing coordinates in the concatenated cable. -/
def adjacentFirst (left right : ℕ) :
    Fin ((left + 2) + right) := ⟨left, by omega⟩

def adjacentSecond (left right : ℕ) :
    Fin ((left + 2) + right) := ⟨left + 1, by omega⟩

/-- A physical adjacent crossing changes the complete cable
assignment by precomposition with the corresponding index swap. -/
theorem adjacentSwapAssignment_eq_comp_swap
    (left right : ℕ)
    (input : Fin ((left + 2) + right) → Domain d) :
    adjacentSwapAssignment left right input =
      input ∘ Equiv.swap
        (adjacentFirst left right) (adjacentSecond left right) := by
  funext index
  refine Fin.addCases (fun head => ?_) (fun tail => ?_) index
  · refine Fin.addCases (fun before => ?_) (fun pair => ?_) head
    · have hfirst :
          (Fin.castAdd right (Fin.castAdd 2 before)) ≠
            adjacentFirst left right := by
          intro h
          have hv := congrArg Fin.val h
          simp [adjacentFirst] at hv
          omega
      have hsecond :
          (Fin.castAdd right (Fin.castAdd 2 before)) ≠
            adjacentSecond left right := by
          intro h
          have hv := congrArg Fin.val h
          simp [adjacentSecond] at hv
          omega
      simp [adjacentSwapAssignment, adjacentLeftColours,
        adjacentFirst, adjacentSecond]
      exact (congrArg input
        (Equiv.swap_apply_of_ne_of_ne hfirst hsecond)).symm
    · fin_cases pair
      · simp [adjacentSwapAssignment, adjacentPairColours,
          adjacentFirst, adjacentSecond]
        apply congrArg input
        have h0 : Fin.castAdd right
            (Fin.natAdd left (0 : Fin 2)) =
              adjacentFirst left right := Fin.ext rfl
        have h1 : Fin.castAdd right
            (Fin.natAdd left (1 : Fin 2)) =
              adjacentSecond left right := Fin.ext rfl
        change Fin.castAdd right (Fin.natAdd left (1 : Fin 2)) =
          (Equiv.swap (adjacentFirst left right)
            (adjacentSecond left right)) (adjacentFirst left right)
        rw [Equiv.swap_apply_left]
        exact h1
      · simp [adjacentSwapAssignment, adjacentPairColours,
          adjacentFirst, adjacentSecond]
        apply congrArg input
        have h0 : Fin.castAdd right
            (Fin.natAdd left (0 : Fin 2)) =
              adjacentFirst left right := Fin.ext rfl
        have h1 : Fin.castAdd right
            (Fin.natAdd left (1 : Fin 2)) =
              adjacentSecond left right := Fin.ext rfl
        change Fin.castAdd right (Fin.natAdd left (0 : Fin 2)) =
          (Equiv.swap (adjacentFirst left right)
            (adjacentSecond left right)) (adjacentSecond left right)
        rw [Equiv.swap_apply_right]
        exact h0
  · have hfirst :
        (Fin.natAdd (left + 2) tail) ≠
          adjacentFirst left right := by
        intro h
        have hv := congrArg Fin.val h
        simp [adjacentFirst] at hv
        omega
    have hsecond :
        (Fin.natAdd (left + 2) tail) ≠
          adjacentSecond left right := by
        intro h
        have hv := congrArg Fin.val h
        simp [adjacentSecond] at hv
        omega
    simp [adjacentSwapAssignment, adjacentRightColours,
      adjacentFirst, adjacentSecond]
    exact (congrArg input
      (Equiv.swap_apply_of_ne_of_ne hfirst hsecond)).symm

namespace AdjacentCableSlot

/-- Reindex the literal `(left+2)+right` cable positions to the
standard externally supplied width. -/
def indexEquiv {width : ℕ} (slot : AdjacentCableSlot width) :
    Fin ((slot.left + 2) + slot.right) ≃ Fin width :=
  (Fin.castOrderIso slot.width_eq).toEquiv

/-- The coordinate permutation made by this physical adjacent slot. -/
def coordinateSwap {width : ℕ} (slot : AdjacentCableSlot width) :
    Equiv.Perm (Fin width) :=
  ((slot.indexEquiv.symm.trans
    (Equiv.swap (adjacentFirst slot.left slot.right)
      (adjacentSecond slot.left slot.right))).trans slot.indexEquiv)

/-- The physical assignment action is precomposition by its exact
coordinate swap, including the port-count transport. -/
theorem assignment_eq_comp_coordinateSwap
    {width : ℕ} (slot : AdjacentCableSlot width)
    (input : Fin width → Domain d) :
    slot.assignment input = input ∘ slot.coordinateSwap := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      change adjacentSwapAssignment left right input =
        input ∘ Equiv.swap
          (adjacentFirst left right) (adjacentSecond left right)
      exact adjacentSwapAssignment_eq_comp_swap left right input

end AdjacentCableSlot

/-- For a concrete `Fin n` position, the physical slot action is
exactly Mathlib's adjacent transposition on `Fin (n+1)`. -/
theorem adjacentSlotOfFin_assignment
    (n : ℕ) (i : Fin n)
    (input : Fin (n + 1) → Domain d) :
    (adjacentSlotOfFin n i).assignment input =
      input ∘ Equiv.swap i.castSucc i.succ := by
  rw [AdjacentCableSlot.assignment_eq_comp_coordinateSwap]
  let slot := adjacentSlotOfFin n i
  have hswap : slot.coordinateSwap =
      Equiv.swap i.castSucc i.succ := by
    change ((slot.indexEquiv.symm.trans
      (Equiv.swap (adjacentFirst slot.left slot.right)
        (adjacentSecond slot.left slot.right))).trans
        slot.indexEquiv) = _
    rw [Equiv.symm_trans_swap_trans]
    have hfirst :
        slot.indexEquiv (adjacentFirst slot.left slot.right) =
          i.castSucc := Fin.ext rfl
    have hsecond :
        slot.indexEquiv (adjacentSecond slot.left slot.right) =
          i.succ := Fin.ext rfl
    rw [hfirst, hsecond]
  rw [hswap]

/-- Chronological physical gluing of an adjacent-slot word acts by
precomposition with Mathlib's product of the same adjacent swaps.
The product order is therefore exactly the one used by
`exists_adjacentTranspositionWord`. -/
theorem adjacentWordAssignment_fin_slots
    (n : ℕ) (word : List (Fin n))
    (input : Fin (n + 1) → Domain d) :
    adjacentWordAssignment
        (word.map (adjacentSlotOfFin n)) input =
      input ∘ (word.map fun i =>
        Equiv.swap i.castSucc i.succ).prod := by
  induction word generalizing input with
  | nil =>
      simp [adjacentWordAssignment]
  | cons i rest ih =>
      simp only [List.map_cons, adjacentWordAssignment,
        List.prod_cons]
      rw [ih, adjacentSlotOfFin_assignment]
      funext position
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]

/-- A weighted permutation of full cable-colour assignments, with
the coordinate permutation acting on the input by precomposition. -/
def weightedCoordinatePermutationMatrix
    {width : ℕ} (permutation : Equiv.Perm (Fin width))
    (amplitude : (Fin width → Domain d) → F) :
    Matrix (Fin width → Domain d) (Fin width → Domain d) F :=
  fun row column =>
    if row = column ∘ permutation then amplitude column else 0

end SymPlGH.Bridge
