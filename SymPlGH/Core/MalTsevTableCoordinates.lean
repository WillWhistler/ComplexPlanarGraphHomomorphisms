module

public import SymPlGH.Core.Finite.FiniteCoordinatePartition
public import SymPlGH.Core.MalTsevSplice

/-!
# Finite coordinates of ternary operation tables

All triples of a finite domain form the coordinates of one finite
table. The Mal'tsev left coordinates and strict right coordinates
are disjoint visible blocks. Equality of a table's left block with
the third projection forces the first Mal'tsev identity; equality
of its right block with the first projection forces the second
identity away from the diagonal.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

variable (d : ℕ)

/-- The number of argument triples of a ternary operation on `Fin d`. -/
abbrev operationTableArity : ℕ :=
  Fintype.card (OperationTriple (Fin d))

/-- A numbering of the argument triples. -/
noncomputable def operationTripleEquiv :
    OperationTriple (Fin d) ≃ Fin (operationTableArity d) :=
  Fintype.equivFin _

/-- Encode a ternary operation as a finite table. -/
noncomputable def operationTable
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Fin (operationTableArity d) → Fin d :=
  fun i =>
    let triple := (operationTripleEquiv d).symm i
    operation triple.1 triple.2.1 triple.2.2

/-- Decode a finite table into a ternary operation. -/
noncomputable def operationFromTable
    (table : Fin (operationTableArity d) → Fin d) :
    Fin d → Fin d → Fin d → Fin d :=
  fun x y z => table (operationTripleEquiv d (x, y, z))

/-- The operation of the table of an operation is the operation. -/
@[simp] theorem operationFromTable_operationTable
    (operation : Fin d → Fin d → Fin d → Fin d) :
    operationFromTable d (operationTable d operation) =
      operation := by
  funext x y z
  simp [operationFromTable, operationTable]

/-- The table of the operation of a table is the table. -/
@[simp] theorem operationTable_operationFromTable
    (table : Fin (operationTableArity d) → Fin d) :
    operationTable d (operationFromTable d table) =
      table := by
  funext i
  simp [operationFromTable, operationTable]

/-- Left block: all triples with equal first and second entries.
Right block: triples with equal second and third entries but a
different first entry. The complement is hidden. -/
noncomputable def malTsevTablePartition :
    FiniteCoordinatePartition
      (Fin (operationTableArity d)) where
  left i :=
    let triple := (operationTripleEquiv d).symm i
    triple.1 = triple.2.1
  right i :=
    let triple := (operationTripleEquiv d).symm i
    triple.2.1 = triple.2.2 ∧
      triple.1 ≠ triple.2.1
  disjoint i := by
    rintro ⟨hleft, hright⟩
    exact hright.2 hleft

/-- The left block of an operation table in finite order. -/
noncomputable def malTsevLeftBlock
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Fin (Fintype.card (malTsevTablePartition d).Left) → Fin d :=
  (malTsevTablePartition d).leftValues
    (operationTable d operation)

/-- The strict right block of an operation table in finite order. -/
noncomputable def malTsevRightBlock
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Fin (Fintype.card (malTsevTablePartition d).Right) → Fin d :=
  (malTsevTablePartition d).rightValues
    (operationTable d operation)

/-- The left Mal'tsev block of the first projection agrees with that of the second. -/
theorem malTsevLeftBlock_first_eq_second :
    malTsevLeftBlock d (firstProjection (D := Fin d)) =
      malTsevLeftBlock d secondProjection := by
  funext i
  let entry :=
    (Fintype.equivFin (malTsevTablePartition d).Left).symm i
  have hleft := entry.property
  have hcoord :=
    (malTsevTablePartition d).orderedEquiv_left i
  simp only [malTsevLeftBlock,
    FiniteCoordinatePartition.leftValues] at *
  rw [hcoord]
  change ((operationTripleEquiv d).symm entry.1).1 =
    ((operationTripleEquiv d).symm entry.1).2.1
  exact hleft

/-- The right Mal'tsev block of the second projection agrees with that of the third. -/
theorem malTsevRightBlock_second_eq_third :
    malTsevRightBlock d (secondProjection (D := Fin d)) =
      malTsevRightBlock d thirdProjection := by
  funext i
  let entry :=
    (Fintype.equivFin (malTsevTablePartition d).Right).symm i
  have hright := entry.property.1
  have hcoord :=
    (malTsevTablePartition d).orderedEquiv_right i
  simp only [malTsevRightBlock,
    FiniteCoordinatePartition.rightValues] at *
  rw [hcoord]
  change ((operationTripleEquiv d).symm entry.1).2.1 =
    ((operationTripleEquiv d).symm entry.1).2.2
  exact hright

/-- The left Mal'tsev block at a left entry is the operation applied to the triple of that entry. -/
theorem malTsevLeftBlock_at
    (operation : Fin d → Fin d → Fin d → Fin d)
    (entry : (malTsevTablePartition d).Left) :
    malTsevLeftBlock d operation
        ((Fintype.equivFin _ ) entry) =
      let triple := (operationTripleEquiv d).symm entry.1
      operation triple.1 triple.2.1 triple.2.2 := by
  rw [malTsevLeftBlock,
    FiniteCoordinatePartition.leftValues,
    (malTsevTablePartition d).orderedEquiv_left]
  simp [operationTable]

/-- The right Mal'tsev block at a right entry is the operation applied to the triple of that entry. -/
theorem malTsevRightBlock_at
    (operation : Fin d → Fin d → Fin d → Fin d)
    (entry : (malTsevTablePartition d).Right) :
    malTsevRightBlock d operation
        ((Fintype.equivFin _) entry) =
      let triple := (operationTripleEquiv d).symm entry.1
      operation triple.1 triple.2.1 triple.2.2 := by
  rw [malTsevRightBlock,
    FiniteCoordinatePartition.rightValues,
    (malTsevTablePartition d).orderedEquiv_right]
  simp [operationTable]

/-- The left block detects the first Mal'tsev identity. -/
theorem malTsevLeftBlock_detect
    (operation : Fin d → Fin d → Fin d → Fin d)
    (heq : malTsevLeftBlock d operation =
      malTsevLeftBlock d thirdProjection)
    (x y : Fin d) : operation x x y = y := by
  let index := operationTripleEquiv d (x, x, y)
  have hleft : (malTsevTablePartition d).left index := by
    simp [index, malTsevTablePartition]
  let entry : (malTsevTablePartition d).Left :=
    ⟨index, hleft⟩
  have h := congrFun heq
    ((Fintype.equivFin _) entry)
  rw [malTsevLeftBlock_at,
    malTsevLeftBlock_at] at h
  simpa [entry, index, thirdProjection] using h

/-- The right block detects the second Mal'tsev identity. -/
theorem malTsevRightBlock_detect
    (operation : Fin d → Fin d → Fin d → Fin d)
    (heq : malTsevRightBlock d operation =
      malTsevRightBlock d firstProjection)
    (x y : Fin d) (hxy : x ≠ y) :
    operation x y y = x := by
  let index := operationTripleEquiv d (x, y, y)
  have hright : (malTsevTablePartition d).right index := by
    simp [index, malTsevTablePartition, hxy]
  let entry : (malTsevTablePartition d).Right :=
    ⟨index, hright⟩
  have h := congrFun heq
    ((Fintype.equivFin _) entry)
  rw [malTsevRightBlock_at,
    malTsevRightBlock_at] at h
  simpa [entry, index, firstProjection] using h

end SymPlGH
