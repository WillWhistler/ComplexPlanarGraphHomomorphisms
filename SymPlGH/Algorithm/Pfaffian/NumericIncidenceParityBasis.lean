module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentPathSolver

/-!
# Boolean triangular basis for finite incidence parity equations

Rows are stored as coefficient bits followed by one target bit. An
optional basis row at position `j` has its pivot at `j` and stores only
the coefficient suffix. Inserting a row uses XOR elimination and is
exact over `ZMod 2`; the table never grows in either dimension.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Dot product over the two-element field, allowing total behaviour on
malformed lists by treating missing entries as zero. -/
def boolDot : List Bool → List Bool → Bool
  | first :: rest, value :: values =>
      (first && value) ^^ boolDot rest values
  | _, _ => false

/-- Componentwise XOR of two coefficient rows. -/
def boolRowXor (first second : List Bool) : List Bool :=
  List.zipWith Bool.xor first second

/-- The Boolean dot product with the empty list is `false`. -/
@[simp] theorem boolDot_nil_left (values : List Bool) :
    boolDot [] values = false := rfl

/-- The Boolean dot product with the empty list is `false`. -/
@[simp] theorem boolDot_nil_right (coeff : List Bool) :
    boolDot coeff [] = false := by cases coeff <;> rfl

/-- The Boolean dot product of two rows with heads is the product of the heads XOR the dot product
    of the tails. -/
@[simp] theorem boolDot_cons (first value : Bool)
    (rest values : List Bool) :
    boolDot (first :: rest) (value :: values) =
      ((first && value) ^^ boolDot rest values) := rfl

/-- A row equation consists of its coefficient list and its target bit. -/
abbrev BoolParityRow := List Bool × Bool

/-- A triangular basis has at most one pivot at each column. -/
abbrev BoolParityBasis := List (Option BoolParityRow)

/-- All stored suffixes have exactly the remaining column count. -/
def boolBasisWellShaped : BoolParityBasis → Prop
  | [] => True
  | none :: rest => boolBasisWellShaped rest
  | some row :: rest =>
      row.1.length = rest.length ∧ boolBasisWellShaped rest

/-- A bit vector satisfies one equation. -/
def BoolParityRow.Satisfied (row : BoolParityRow)
    (values : List Bool) : Prop :=
  boolDot row.1 values = row.2

/-- A bit vector satisfies every triangular pivot equation. -/
def boolBasisSatisfied : BoolParityBasis → List Bool → Prop
  | [], [] => True
  | none :: rest, _ :: values => boolBasisSatisfied rest values
  | some row :: rest, value :: values =>
      ((value ^^ boolDot row.1 values) = row.2) ∧
        boolBasisSatisfied rest values
  | _, _ => False

/-- Insert one exact-length equation into a triangular basis, returning
`none` only when a zero coefficient row has target one. -/
def boolBasisInsert :
    BoolParityBasis → BoolParityRow → Option BoolParityBasis
  | [], ([], rhs) => if rhs then none else some []
  | [], (_ :: _, _) => none
  | _ :: _, ([], _) => none
  | none :: rest, (false :: coeff, rhs) =>
      (boolBasisInsert rest (coeff, rhs)).map (none :: ·)
  | none :: rest, (true :: coeff, rhs) =>
      some (some (coeff, rhs) :: rest)
  | some pivot :: rest, (false :: coeff, rhs) =>
      (boolBasisInsert rest (coeff, rhs)).map (some pivot :: ·)
  | some pivot :: rest, (true :: coeff, rhs) =>
      (boolBasisInsert rest (boolRowXor coeff pivot.1,
        rhs ^^ pivot.2)).map (some pivot :: ·)

/-- Back-substitution with all free variables set to zero. -/
def boolBasisBackSubstitute : BoolParityBasis → List Bool
  | [] => []
  | none :: rest => false :: boolBasisBackSubstitute rest
  | some row :: rest =>
      (row.2 ^^ boolDot row.1 (boolBasisBackSubstitute rest)) ::
        boolBasisBackSubstitute rest

/-- Back substitution keeps the number of basis rows. -/
@[simp] theorem boolBasisBackSubstitute_length
    (basis : BoolParityBasis) :
    (boolBasisBackSubstitute basis).length = basis.length := by
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;> simp [boolBasisBackSubstitute, ih]

/-- Back-substitution satisfies every stored pivot equation. -/
theorem boolBasisBackSubstitute_satisfied
    (basis : BoolParityBasis) :
    boolBasisSatisfied basis (boolBasisBackSubstitute basis) := by
  induction basis with
  | nil => trivial
  | cons entry rest ih =>
      cases entry with
      | none => exact ih
      | some row =>
          change
            ((row.2 ^^ boolDot row.1 (boolBasisBackSubstitute rest)) ^^
                boolDot row.1 (boolBasisBackSubstitute rest)) = row.2 ∧
              boolBasisSatisfied rest (boolBasisBackSubstitute rest)
          constructor
          · cases row.2 <;>
              cases boolDot row.1 (boolBasisBackSubstitute rest) <;> decide
          · exact ih

end SymPlGH.Algorithm.Pfaffian
