module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardComplementBinary

/-!
# One shared reference for Boolean pins

All occurrences of colour-zero and colour-one pins may refer to one
fresh free variable. Equality and disequality to that reference give
the pinned contribution when it is zero. When it is one, simultaneous
complement of every original variable gives the same contribution for
complement-invariant original factors. The finite sum is therefore
exactly twice the pinned sum, including unused variables and repeated
pin occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators

variable {K : Type} [Field K]

/-- Complement every Boolean variable. -/
def caiFuComplementAssignment {n : ℕ}
    (assignment : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun site => assignment site + 1

/-- Complementing an assignment twice returns it. -/
@[simp] theorem caiFuComplementAssignment_involutive {n : ℕ}
    (assignment : Fin n → Fin 2) :
    caiFuComplementAssignment (caiFuComplementAssignment assignment) =
      assignment := by
  funext site
  change assignment site + 1 + 1 = assignment site
  have hbit : assignment site = 0 ∨ assignment site = 1 := by omega
  rcases hbit with h | h <;> simp [h]

/-- The source weight with an ordered list of both pin colours. -/
def caiFuPinnedWeight {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (zeroPins onePins : List (Fin n))
    (assignment : Fin n → Fin 2) : K :=
  weight assignment *
    (zeroPins.map fun site =>
      if assignment site = 0 then (1 : K) else 0).prod *
    (onePins.map fun site =>
      if assignment site = 1 then (1 : K) else 0).prod

/-- Replace each pin by a binary equality or disequality to one
shared reference value. -/
def caiFuRelativePinWeight {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (zeroPins onePins : List (Fin n))
    (assignment : Fin n → Fin 2) (reference : Fin 2) : K :=
  weight assignment *
    (zeroPins.map fun site =>
      if assignment site = reference then (1 : K) else 0).prod *
    (onePins.map fun site =>
      if assignment site ≠ reference then (1 : K) else 0).prod

/-- Reference zero gives the original pinned assignment weight. -/
theorem caiFuRelativePinWeight_zero {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (zeroPins onePins : List (Fin n))
    (assignment : Fin n → Fin 2) :
    caiFuRelativePinWeight weight zeroPins onePins assignment 0 =
      caiFuPinnedWeight weight zeroPins onePins assignment := by
  simp only [caiFuRelativePinWeight, caiFuPinnedWeight]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro site _
  have hbit : assignment site = 0 ∨ assignment site = 1 := by omega
  rcases hbit with h | h <;> simp [h]

/-- Reference one is the pinned weight after complementing every
original variable. -/
theorem caiFuRelativePinWeight_one {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (hweight : ∀ assignment,
      weight (caiFuComplementAssignment assignment) = weight assignment)
    (zeroPins onePins : List (Fin n))
    (assignment : Fin n → Fin 2) :
    caiFuRelativePinWeight weight zeroPins onePins assignment 1 =
      caiFuPinnedWeight weight zeroPins onePins
        (caiFuComplementAssignment assignment) := by
  have hzero (bit : Fin 2) :
      (bit = 1) = (bit + 1 = 0) := by
    fin_cases bit <;> decide
  have hone (bit : Fin 2) :
      (bit ≠ 1) = (bit + 1 = 1) := by
    fin_cases bit <;> decide
  simp only [caiFuRelativePinWeight, caiFuPinnedWeight,
    caiFuComplementAssignment, hweight]
  congr 1
  · congr 1
    apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    simp only [← hzero]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    simp only [← hone]

/-- Complement is a permutation of all assignments, even when some
declared variables never occur in a constraint or pin. -/
def caiFuComplementAssignmentEquiv (n : ℕ) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := caiFuComplementAssignment
  invFun := caiFuComplementAssignment
  left_inv := caiFuComplementAssignment_involutive
  right_inv := caiFuComplementAssignment_involutive

/-- The two reference fibres are equal by a literal finite
complement bijection. -/
theorem caiFuRelativePinSum_one_eq_pinned {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (hweight : ∀ assignment,
      weight (caiFuComplementAssignment assignment) = weight assignment)
    (zeroPins onePins : List (Fin n)) :
    (∑ assignment : Fin n → Fin 2,
      caiFuRelativePinWeight weight zeroPins onePins assignment 1) =
    ∑ assignment : Fin n → Fin 2,
      caiFuPinnedWeight weight zeroPins onePins assignment := by
  classical
  apply Fintype.sum_equiv (caiFuComplementAssignmentEquiv n)
  intro assignment
  exact caiFuRelativePinWeight_one weight hweight
    zeroPins onePins assignment

/-- One shared reference yields exactly twice the original pinned
value. The factor is independent of the number and placement of pins. -/
theorem caiFuRelativePinSum_eq_two_pinned {n : ℕ}
    (weight : (Fin n → Fin 2) → K)
    (hweight : ∀ assignment,
      weight (caiFuComplementAssignment assignment) = weight assignment)
    (zeroPins onePins : List (Fin n)) :
    (∑ reference : Fin 2,
      ∑ assignment : Fin n → Fin 2,
        caiFuRelativePinWeight weight zeroPins onePins
          assignment reference) =
      (2 : K) *
        ∑ assignment : Fin n → Fin 2,
          caiFuPinnedWeight weight zeroPins onePins assignment := by
  rw [Fin.sum_univ_two]
  simp only [caiFuRelativePinWeight_zero,
    caiFuRelativePinSum_one_eq_pinned weight hweight zeroPins onePins]
  ring

end SymPlGH.Bridge
