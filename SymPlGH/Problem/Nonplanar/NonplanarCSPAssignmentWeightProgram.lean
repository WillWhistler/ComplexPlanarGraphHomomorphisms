module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentLocalWeight
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowRecurrence
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Exact source-paid original-language assignment weight

The checked public CSP code contributes the full physical constraint
list. A retained assignment word is passed to the fixed-language
local-weight client once per constraint, and the fixed-presentation
field product combines the resulting weights. On exact-length
assignments this computes the native original-language weight.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Expose the public constraint frames of a checked CSP code. The
well-formedness proof is erased from the source bytes. -/
noncomputable def checkedRawCSPConstraintListProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (CheckedRawCSP L) (List RawConstraint)
      (checkedRawCSPBitEncoding L)
      (listBitEncoding RawConstraint.bitEncoding) where
  run input := input.val.constraints
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : CheckedRawCSP L => input.val)
      (function := fun input : CheckedRawCSP L =>
        input.val.constraints)
      (raw := RawInstance.constraintListProgram.outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP L => input.val)
      (function := fun input : CheckedRawCSP L =>
        input.val.constraints)
      (raw := RawInstance.constraintListProgram.polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- Running `checkedRawCSPConstraintListProgram` on `input` returns `input.val.constraints`. -/
@[simp] theorem checkedRawCSPConstraintListProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L) :
    (checkedRawCSPConstraintListProgram P L).run input =
      input.val.constraints :=
  rfl

/-- Compute the exact product of all local original-language weights
for one physically framed assignment list. A nonempty domain supplies
the explicit fallback colour for malformed numeric scopes. -/
noncomputable def originalAssignmentWeightProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    Program (List (Fin d) × CheckedRawCSP L) P.K
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        (checkedRawCSPBitEncoding L))
      P.bitEncoding := by
  let A := listBitEncoding (finBitEncoding d)
  let C := checkedRawCSPBitEncoding L
  let assignment : Program
      (List (Fin d) × CheckedRawCSP L)
      (List (Fin d)) (prodBitEncoding A C) A :=
    projectFirst A C
  let code : Program
      (List (Fin d) × CheckedRawCSP L)
      (CheckedRawCSP L) (prodBitEncoding A C) C :=
    projectSecond A C
  let constraints :=
    (checkedRawCSPConstraintListProgram P L).comp code
  let weights :=
    (retainedWordRow
      (rawConstraintLocalWeightProgram P L default)).comp
        (assignment.fanout constraints)
  exact P.fieldListProduct.comp weights

/-- The assignment weight program returns the product of the local weights of all constraints under
    the given values. -/
@[simp] theorem originalAssignmentWeightProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (values : List (Fin d))
    (input : CheckedRawCSP L) :
    (originalAssignmentWeightProgram P L default).run
      (values, input) =
        (input.val.constraints.map fun item =>
          (rawConstraintLocalWeightProgram P L default).run
            (values, item)).prod := by
  simp [originalAssignmentWeightProgram]

/-- On a checked code and exact-length assignment, the source-paid
program computes the native weighted-CSP assignment product. -/
theorem originalAssignmentWeightProgram_checked
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (input : CheckedRawCSP L)
    (assignment : Fin input.val.variableCount → Fin d) :
    (originalAssignmentWeightProgram P L default).run
      (List.ofFn assignment, input) =
        (input.val.denoteWeighted L input.property).assignmentWeight
          assignment := by
  rw [originalAssignmentWeightProgram_run]
  have hmap :
      (input.val.constraints.map fun item =>
        (rawConstraintLocalWeightProgram P L default).run
          (List.ofFn assignment, item)) =
        input.val.constraints.map fun item =>
          item.weightAt L input.val.variableCount assignment := by
    apply List.map_congr_left
    intro item hmem
    apply rawConstraintLocalWeightProgram_checked
      P L default item
    exact input.property.constraintWellFormed item hmem
  rw [hmap]
  exact (RawInstance.assignmentWeight_eq_rawProduct
    L input.val input.property assignment).symm

end SymPlGH.Problem.CaiChen
