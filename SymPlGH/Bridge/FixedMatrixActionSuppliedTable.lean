module

public import SymPlGH.Bridge.FixedMatrixActionGridTableProgram

/-!
# Certified bounded action table backed by the printed grid

The unary-bound grid printer is a standard-TM2 program. Its canonical
bounded cells define an exact matrix on the bounded feature type.
The resulting supplied generator-action table satisfies the
feature-action correctness interface.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X A : Type} [Fintype X] [DecidableEq X]

/-- Read the canonical bounded cells from the physical grid table.
The default zero makes the lookup total, while the cell theorem
proves that every bounded feature lookup actually succeeds. -/
noncomputable def printedBoundedMatrixActionTable
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) (n : ℕ) :
    Matrix (BoundedMonomialExponent (X × X) n)
      (BoundedMonomialExponent (X × X) n) P.K :=
  fun source target =>
    ((((fixedMatrixActionGridTableProgram P G coordinates).run n)[
      ((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
        (boundedExponentBinaryCoordinates n source)]?).bind
        (fun row => row[
          ((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
            (boundedExponentBinaryCoordinates n target)]?)).getD 0

/-- The matrix recovered from the standard-TM2 grid output is
pointwise identical to the direct algebraic bounded action table. -/
theorem printedBoundedMatrixActionTable_eq_direct
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) (n : ℕ) :
    printedBoundedMatrixActionTable P G coordinates n =
      directBoundedMatrixActionTable coordinates n G := by
  funext source target
  unfold printedBoundedMatrixActionTable
    directBoundedMatrixActionTable
  rw [fixedMatrixActionGridTableProgram_cell]
  rfl

/-- The printed grid provides the supplied action-table
resource for a fixed generator palette, under an explicitly certified
complete coordinate list. Each generator matrix is compiled into its
own fixed-presentation standard-TM2 grid program. -/
noncomputable def printedSuppliedBoundedMatrixActionTable
    {d : ℕ} (P : Presentation d)
    (coordinates : List (X × X))
    (hdistinct : coordinates.Nodup)
    (hcover : coordinates.toFinset = Finset.univ)
    (n : ℕ) (generators : A → Matrix X X P.K) :
    SuppliedBoundedMatrixActionTable n generators where
  entries a :=
    printedBoundedMatrixActionTable P (generators a)
      coordinates n
  correct a M := by
    rw [printedBoundedMatrixActionTable_eq_direct]
    exact directBoundedMatrixActionTable_correct
      coordinates hdistinct hcover n (generators a) M

end SymPlGH.Bridge
