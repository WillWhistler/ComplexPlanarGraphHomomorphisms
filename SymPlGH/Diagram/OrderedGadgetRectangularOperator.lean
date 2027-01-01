module

public import SymPlGH.Diagram.OrderedGadgetOperator

/-!
# Rectangular operator reading of ordered gadgets

The first `inputWidth` ports are the column assignment. The last
`outputWidth` ports are the row assignment in reverse order. Unlike the
square reading, the two widths can differ, including when either is zero.
The assignment equivalence proves that this matrix reading retains the
entire boundary tensor.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Flatten a rectangular operator entry into its ordered boundary ports. -/
def rectangularOperatorAssignment (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality) :
    Fin (inputWidth + outputWidth) → Domain domainCardinality :=
  Fin.append column (row ∘ Fin.revPerm)

/-- The rectangular operator assignment puts the column on the first `inputWidth` ports. -/
@[simp]
theorem rectangularOperatorAssignment_column (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality)
    (index : Fin inputWidth) :
    rectangularOperatorAssignment inputWidth outputWidth row column
      (Fin.castAdd outputWidth index) = column index := by
  simp [rectangularOperatorAssignment]

/-- The rectangular operator assignment puts the row, reversed, on the last `outputWidth` ports. -/
@[simp]
theorem rectangularOperatorAssignment_row (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality)
    (index : Fin outputWidth) :
    rectangularOperatorAssignment inputWidth outputWidth row column
      (Fin.natAdd inputWidth (Fin.revPerm index)) = row index := by
  rw [rectangularOperatorAssignment, Fin.append_right]
  simp

/-- Recover the input assignment from the first boundary block. -/
def rectangularOperatorColumn (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    Fin inputWidth → Domain domainCardinality :=
  assignment ∘ Fin.castAdd outputWidth

/-- Recover the output assignment from the reversed final boundary block. -/
def rectangularOperatorRow (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    Fin outputWidth → Domain domainCardinality :=
  assignment ∘ Fin.natAdd inputWidth ∘ Fin.revPerm

/-- Splitting then flattening a rectangular boundary assignment is the
identity, even for zero widths or an empty domain. -/
theorem rectangularOperatorAssignment_split (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    rectangularOperatorAssignment inputWidth outputWidth
      (rectangularOperatorRow inputWidth outputWidth assignment)
      (rectangularOperatorColumn inputWidth outputWidth assignment) =
        assignment := by
  calc
    rectangularOperatorAssignment inputWidth outputWidth
        (rectangularOperatorRow inputWidth outputWidth assignment)
        (rectangularOperatorColumn inputWidth outputWidth assignment) =
      Fin.append
        (fun index => assignment (Fin.castAdd outputWidth index))
        (fun index => assignment (Fin.natAdd inputWidth index)) := by
      unfold rectangularOperatorAssignment rectangularOperatorColumn
        rectangularOperatorRow
      congr 1
      funext index
      simp
    _ = assignment := Fin.append_castAdd_natAdd

/-- Read an `(inputWidth + outputWidth)`-port gadget as a rectangular
matrix from input assignments to output assignments. -/
def rectangularOperatorMatrix [CommSemiring R]
    {inputWidth outputWidth : ℕ}
    (gadget : OrderedGadget R domainCardinality
      (inputWidth + outputWidth)) :
    Matrix (Fin outputWidth → Domain domainCardinality)
      (Fin inputWidth → Domain domainCardinality) R :=
  fun row column => gadget.evaluate
    (rectangularOperatorAssignment inputWidth outputWidth row column)

/-- The rectangular operator matrix of a gadget at `(row, column)` is its value at the rectangular
    operator assignment. -/
@[simp]
theorem rectangularOperatorMatrix_apply [CommSemiring R]
    {inputWidth outputWidth : ℕ}
    (gadget : OrderedGadget R domainCardinality
      (inputWidth + outputWidth))
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality) :
    gadget.rectangularOperatorMatrix row column =
      gadget.evaluate
        (rectangularOperatorAssignment inputWidth outputWidth
          row column) := rfl

/-- The square operator reading is the equal-width case. -/
theorem rectangularOperatorMatrix_square [CommSemiring R]
    {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width)) :
    gadget.rectangularOperatorMatrix = gadget.operatorMatrix := rfl

end SymPlGH.Diagram.OrderedGadget
