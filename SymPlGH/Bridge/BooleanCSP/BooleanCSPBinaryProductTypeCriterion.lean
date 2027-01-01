module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeRawValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Product type of an ordered Boolean binary table

For one ordered `2 × 2` table, product type means an outer product,
diagonal support, or antidiagonal support. The outer-product branch
includes the zero table. Both support branches permit arbitrary values
on their two allowed entries, including zeros.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

variable (P : Presentation 2) (matrix : Fin 2 → Fin 2 → P.K)

/-- An explicit, exhaustive algebraic criterion for a Boolean binary
table to have a product-type representation. -/
def BinaryProductTypeCriterion : Prop :=
  (∃ (left right : Fin 2 → P.K),
      ∀ x y, matrix x y = left x * right y) ∨
  (matrix 0 1 = 0 ∧ matrix 1 0 = 0) ∨
  (matrix 0 0 = 0 ∧ matrix 1 1 = 0)

private def binaryAssignment (x y : Fin 2) : Fin 2 → Fin 2 :=
  fun port => if port = 0 then x else y

private theorem binaryAssignment_zero (x y : Fin 2) :
    binaryAssignment x y 0 = x := by
  simp [binaryAssignment]

private theorem binaryAssignment_one (x y : Fin 2) :
    binaryAssignment x y 1 = y := by
  simp [binaryAssignment]

private theorem relation_swap_invariant
    (relation : BooleanPortParity 2) :
    relation.Holds (binaryAssignment 0 1) ↔
      relation.Holds (binaryAssignment 1 0) := by
  obtain ⟨left, right, unequal⟩ := relation
  fin_cases left <;> fin_cases right <;>
    cases unequal <;>
    simp [BooleanPortParity.Holds, binaryAssignment]

private theorem relation_constant_invariant
    (relation : BooleanPortParity 2) :
    relation.Holds (binaryAssignment 0 0) ↔
      relation.Holds (binaryAssignment 1 1) := by
  cases relation.unequal <;>
    simp [BooleanPortParity.Holds, binaryAssignment]

private theorem binarySignature_eq
    (scalar : P.K) (unary : Fin 2 → Fin 2 → P.K)
    (relations : List (BooleanPortParity 2))
    (h : ∀ assignment : Fin 2 → Fin 2,
      matrix (assignment 0) (assignment 1) =
        scalar * (∏ port, unary port (assignment port)) *
          (if ∀ relation ∈ relations,
            relation.Holds assignment then 1 else 0))
    (x y : Fin 2) :
    matrix x y =
      scalar * (unary 0 x * unary 1 y) *
        (if ∀ relation ∈ relations,
          relation.Holds (binaryAssignment x y) then 1 else 0) := by
  simpa only [binaryAssignment_zero, binaryAssignment_one,
    Fin.prod_univ_two] using h (binaryAssignment x y)

/-- A binary product-type factorization obeys the three-way criterion,
including degenerate supports and self-disequality factors. -/
theorem binaryProductTypeCriterion_of_member
    (hmember : FixedLanguageProductType P (matrixLanguage matrix)) :
    BinaryProductTypeCriterion P matrix := by
  dsimp only [FixedLanguageProductType, matrixLanguage] at hmember
  obtain ⟨scalar, unary, relations, hsignature⟩ := hmember 0
  have h (x y : Fin 2) :=
    binarySignature_eq P matrix scalar unary relations
      hsignature x y
  by_cases hoff : ∀ relation ∈ relations,
      relation.Holds (binaryAssignment 0 1)
  · by_cases hdiag : ∀ relation ∈ relations,
        relation.Holds (binaryAssignment 0 0)
    · left
      refine ⟨fun x => scalar * unary 0 x, unary 1, ?_⟩
      intro x y
      have hall : ∀ relation ∈ relations,
          relation.Holds (binaryAssignment x y) := by
        fin_cases x <;> fin_cases y
        · exact hdiag
        · exact hoff
        · intro relation hrel
          exact (relation_swap_invariant relation).mp (hoff relation hrel)
        · intro relation hrel
          exact (relation_constant_invariant relation).mp
            (hdiag relation hrel)
      have hxy := h x y
      rw [ite_eq_left hall, mul_one] at hxy
      simpa [mul_assoc] using hxy
    · right; right
      have hdiag' : ¬ ∀ relation ∈ relations,
          relation.Holds (binaryAssignment 1 1) := by
        intro hall
        apply hdiag
        intro relation hrel
        exact (relation_constant_invariant relation).mpr
          (hall relation hrel)
      constructor
      · have h00 := h 0 0
        rw [ite_eq_right hdiag, mul_zero] at h00
        exact h00
      · have h11 := h 1 1
        rw [ite_eq_right hdiag', mul_zero] at h11
        exact h11
  · right; left
    have hoff' : ¬ ∀ relation ∈ relations,
        relation.Holds (binaryAssignment 1 0) := by
      intro hall
      apply hoff
      intro relation hrel
      exact (relation_swap_invariant relation).mpr
        (hall relation hrel)
    constructor
    · have h01 := h 0 1
      rw [ite_eq_right hoff, mul_zero] at h01
      exact h01
    · have h10 := h 1 0
      rw [ite_eq_right hoff', mul_zero] at h10
      exact h10

private theorem binaryProductTypeCriterion_outer
    (left right : Fin 2 → P.K)
    (houter : ∀ x y, matrix x y = left x * right y) :
    FixedLanguageProductType P (matrixLanguage matrix) := by
  intro label
  change ∃ (scalar : P.K) (unary : Fin 2 → Fin 2 → P.K)
      (relations : List (BooleanPortParity 2)),
    ∀ assignment : Fin 2 → Fin 2,
      matrix (assignment 0) (assignment 1) =
        scalar * (∏ port, unary port (assignment port)) *
          (if ∀ relation ∈ relations,
            relation.Holds assignment then 1 else 0)
  refine ⟨1, (fun port colour => if port = 0 then left colour else right colour),
    [], ?_⟩
  intro assignment
  rw [Fin.prod_univ_two]
  simpa [matrixLanguage] using houter (assignment 0) (assignment 1)

private theorem binaryProductTypeCriterion_diagonal
    (h01 : matrix 0 1 = 0) (h10 : matrix 1 0 = 0) :
    FixedLanguageProductType P (matrixLanguage matrix) := by
  intro label
  change ∃ (scalar : P.K) (unary : Fin 2 → Fin 2 → P.K)
      (relations : List (BooleanPortParity 2)),
    ∀ assignment : Fin 2 → Fin 2,
      matrix (assignment 0) (assignment 1) =
        scalar * (∏ port, unary port (assignment port)) *
          (if ∀ relation ∈ relations,
            relation.Holds assignment then 1 else 0)
  have htable (x y : Fin 2) :
      matrix x y = matrix x x * (if x = y then 1 else 0) := by
    fin_cases x <;> fin_cases y <;> simp [h01, h10]
  let equality : BooleanPortParity 2 := ⟨0, 1, false⟩
  refine ⟨1, (fun port colour => if port = 0 then matrix colour colour else 1),
    [equality], ?_⟩
  intro assignment
  rw [Fin.prod_univ_two]
  simpa [equality, BooleanPortParity.Holds] using
    htable (assignment 0) (assignment 1)

private theorem binaryProductTypeCriterion_antidiagonal
    (h00 : matrix 0 0 = 0) (h11 : matrix 1 1 = 0) :
    FixedLanguageProductType P (matrixLanguage matrix) := by
  intro label
  change ∃ (scalar : P.K) (unary : Fin 2 → Fin 2 → P.K)
      (relations : List (BooleanPortParity 2)),
    ∀ assignment : Fin 2 → Fin 2,
      matrix (assignment 0) (assignment 1) =
        scalar * (∏ port, unary port (assignment port)) *
          (if ∀ relation ∈ relations,
            relation.Holds assignment then 1 else 0)
  have htable (x y : Fin 2) :
      matrix x y =
        (if x = 0 then matrix 0 1 else matrix 1 0) *
          (if x ≠ y then 1 else 0) := by
    fin_cases x <;> fin_cases y <;> simp [h00, h11]
  let inequality : BooleanPortParity 2 := ⟨0, 1, true⟩
  refine ⟨1, (fun port colour =>
      if port = 0 then
        (if colour = 0 then matrix 0 1 else matrix 1 0)
      else 1), [inequality], ?_⟩
  intro assignment
  rw [Fin.prod_univ_two]
  simpa [inequality, BooleanPortParity.Holds] using
    htable (assignment 0) (assignment 1)

/-- Exact criterion for product type of one ordered Boolean binary
signature. No nonzero-support or nondegeneracy hypothesis is needed. -/
theorem binaryProductTypeCriterion_iff :
    BinaryProductTypeCriterion P matrix ↔
      FixedLanguageProductType P (matrixLanguage matrix) := by
  constructor
  · rintro (⟨left, right, houter⟩ | ⟨h01, h10⟩ | ⟨h00, h11⟩)
    · exact binaryProductTypeCriterion_outer P matrix left right houter
    · exact binaryProductTypeCriterion_diagonal P matrix h01 h10
    · exact binaryProductTypeCriterion_antidiagonal P matrix h00 h11
  · exact binaryProductTypeCriterion_of_member P matrix

/-- Over the fixed coefficient field, the outer-product branch is
equivalent to vanishing of the `2 × 2` determinant. This includes the
zero matrix and one-row or one-column supports. -/
theorem binaryOuterProduct_iff_detZero :
    (∃ (left right : Fin 2 → P.K),
        ∀ x y, matrix x y = left x * right y) ↔
      matrix 0 0 * matrix 1 1 = matrix 0 1 * matrix 1 0 := by
  constructor
  · rintro ⟨left, right, houter⟩
    rw [houter 0 0, houter 1 1, houter 0 1, houter 1 0]
    ring
  · intro hdet
    by_cases h00 : matrix 0 0 = 0
    · have hproduct : matrix 0 1 * matrix 1 0 = 0 := by
        calc
          matrix 0 1 * matrix 1 0 = matrix 0 0 * matrix 1 1 := hdet.symm
          _ = 0 := by simp [h00]
      rcases mul_eq_zero.mp hproduct with h01 | h10
      · refine ⟨(fun x => if x = 0 then 0 else 1), matrix 1, ?_⟩
        intro x y
        fin_cases x <;> fin_cases y <;> simp [h00, h01]
      · refine ⟨(fun x => matrix x 1), (fun y => if y = 0 then 0 else 1), ?_⟩
        intro x y
        fin_cases x <;> fin_cases y <;> simp [h00, h10]
    · refine ⟨(fun x => matrix x 0),
        (fun y => matrix 0 y / matrix 0 0), ?_⟩
      intro x y
      fin_cases x <;> fin_cases y
      · simp [h00]
      · change matrix 0 1 = matrix 0 0 * (matrix 0 1 / matrix 0 0)
        field_simp [h00]
      · simp [h00]
      · change matrix 1 1 = matrix 1 0 * (matrix 0 1 / matrix 0 0)
        calc
          matrix 1 1 =
              (matrix 1 0 * matrix 0 1) / matrix 0 0 := by
                apply (eq_div_iff h00).2
                calc
                  matrix 1 1 * matrix 0 0 =
                      matrix 0 0 * matrix 1 1 := by ring
                  _ = matrix 0 1 * matrix 1 0 := hdet
                  _ = matrix 1 0 * matrix 0 1 := by ring
          _ = matrix 1 0 * (matrix 0 1 / matrix 0 0) := by ring

/-- The entrywise criterion needs only one determinant equality and two
possible support tests. It is directly usable for fixed `2 × 2` orbit
blocks; no division or pivot choice appears in its statement. -/
theorem binaryProductType_iff_entrywise :
    FixedLanguageProductType P (matrixLanguage matrix) ↔
      (matrix 0 0 * matrix 1 1 = matrix 0 1 * matrix 1 0 ∨
        (matrix 0 1 = 0 ∧ matrix 1 0 = 0) ∨
        (matrix 0 0 = 0 ∧ matrix 1 1 = 0)) := by
  rw [← binaryProductTypeCriterion_iff]
  exact or_congr (binaryOuterProduct_iff_detZero P matrix) Iff.rfl

-- Examples with zero support, one-entry support, and a genuinely
-- non-product full-support matrix.
example : FixedLanguageProductType P
    (matrixLanguage (fun _ _ : Fin 2 => (0 : P.K))) := by
  apply (binaryProductType_iff_entrywise P _).2
  left
  simp

example (a : P.K) : FixedLanguageProductType P
    (matrixLanguage (fun x y : Fin 2 =>
      if x = 0 ∧ y = 0 then a else 0)) := by
  apply (binaryProductType_iff_entrywise P _).2
  right; left
  simp

example : ¬ FixedLanguageProductType P
    (matrixLanguage (fun x y : Fin 2 =>
      if x = 1 ∧ y = 1 then (2 : P.K) else 1)) := by
  rw [binaryProductType_iff_entrywise]
  norm_num
  intro h
  have hsub := congrArg (fun z : P.K => z - 1) h
  norm_num at hsub

end SymPlGH.Bridge
