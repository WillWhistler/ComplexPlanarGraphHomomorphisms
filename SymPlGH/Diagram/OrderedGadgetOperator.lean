module

public import SymPlGH.Diagram.OrderedGadgetRotation
public import SymPlGH.Diagram.OrderedGadgetStrand
public import SymPlGH.Diagram.OrderedGadgetBinary
public import Mathlib.Data.Matrix.Basic

/-!
# Operator reading and one-click bending

An ordered `2 * width`-port gadget is read as an operator with the first
`width` ports as columns and the last `width` ports as rows in reverse
order. Thus a boundary assignment is
`(column₀, …, column_{w-1}, row_{w-1}, …, row₀)`.

One cyclic rotation of the boundary is the concrete one-click bend. The
coordinate theorem below states exactly which row and column assignments
the rotated operator reads. It applies to every finite domain, including
the empty domain, and every commutative semiring.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Flatten operator column and row assignments into ordered boundary
ports, reversing the upper row block. -/
def operatorAssignment (width : ℕ)
    (row column : Fin width → Domain domainCardinality) :
    Fin (width + width) → Domain domainCardinality :=
  Fin.append column (row ∘ Fin.revPerm)

/-- The operator assignment puts the column on the first `width` ports. -/
@[simp]
theorem operatorAssignment_column (width : ℕ)
    (row column : Fin width → Domain domainCardinality)
    (index : Fin width) :
    operatorAssignment width row column
      (Fin.castAdd width index) = column index := by
  simp [operatorAssignment]

/-- The operator assignment puts the row, reversed, on the last `width` ports. -/
@[simp]
theorem operatorAssignment_row (width : ℕ)
    (row column : Fin width → Domain domainCardinality)
    (index : Fin width) :
    operatorAssignment width row column
      (Fin.natAdd width (Fin.revPerm index)) = row index := by
  rw [operatorAssignment, Fin.append_right]
  simp

/-- The column block extracted from a flat ordered boundary assignment. -/
def operatorColumn (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  assignment ∘ Fin.castAdd width

/-- The reversed upper row block extracted from a flat ordered boundary
assignment. -/
def operatorRow (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  assignment ∘ Fin.natAdd width ∘ Fin.revPerm

/-- Flattening the two operator indices recovers every boundary assignment.
There is no information loss in the operator reading, including width zero. -/
theorem operatorAssignment_split (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    operatorAssignment width
      (operatorRow width assignment)
      (operatorColumn width assignment) = assignment := by
  calc
    operatorAssignment width
        (operatorRow width assignment)
        (operatorColumn width assignment) =
      Fin.append
        (fun index => assignment (Fin.castAdd width index))
        (fun index => assignment (Fin.natAdd width index)) := by
      unfold operatorAssignment operatorColumn operatorRow
      congr 1
      funext index
      simp
    _ = assignment := Fin.append_castAdd_natAdd

/-- The operator matrix of a gadget in the ordered column/reversed-row
boundary convention. -/
def operatorMatrix [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width)) :
    Matrix (Fin width → Domain domainCardinality)
      (Fin width → Domain domainCardinality) R :=
  fun row column => gadget.evaluate (operatorAssignment width row column)

/-- The operator matrix of a gadget at `(row, column)` is its value at the operator assignment. -/
@[simp]
theorem operatorMatrix_apply [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width))
    (row column : Fin width → Domain domainCardinality) :
    gadget.operatorMatrix row column =
      gadget.evaluate (operatorAssignment width row column) := rfl

/-- The one-edge strand is the width-one identity operator in this
boundary convention. -/
theorem operatorMatrix_strand [CommSemiring R] :
    (strand R domainCardinality).operatorMatrix (width := 1) = 1 := by
  ext row column
  have hrows : row = column ↔ row 0 = column 0 := by
    constructor
    · rintro rfl
      rfl
    · intro hvalue
      funext index
      have hindex : index = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [hindex] using hvalue
  have hzero : operatorAssignment 1 row column (0 : Fin 2) =
      column 0 := by
    simpa using operatorAssignment_column 1 row column (0 : Fin 1)
  have hone : operatorAssignment 1 row column (1 : Fin 2) =
      row 0 := by
    have hindex : (Fin.natAdd 1 (Fin.revPerm (0 : Fin 1)) : Fin 2) = 1 :=
      by decide
    rw [← hindex]
    exact operatorAssignment_row 1 row column 0
  simp only [operatorMatrix_apply, evaluate_strand, Matrix.one_apply,
    hzero, hone]
  simp [hrows, eq_comm]

end SymPlGH.Diagram.OrderedGadget
