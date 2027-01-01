module

public import SymPlGH.Bridge.FixedMatrixActionSuppliedTable
public import SymPlGH.Complexity.Structured.Constant

/-!
# Canonical fixed matrix-coordinate order

The finite matrix-coordinate type is fixed with the palette. The
`Fintype.equivFin` order supplies a complete, distinct list of
coordinates. A constant standard-TM2 prints its finite index list;
the coordinate decoding is fixed compiled data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Fixed canonical order of all matrix input coordinates. -/
noncomputable def canonicalMatrixCoordinates : List (X × X) :=
  (List.finRange (Fintype.card (X × X))).map
    (Fintype.equivFin (X × X)).symm

/-- The canonical matrix coordinates have no repetitions. -/
theorem canonicalMatrixCoordinates_nodup :
    (canonicalMatrixCoordinates (X := X)).Nodup := by
  exact (List.nodup_finRange _).map
    (Fintype.equivFin (X × X)).symm.injective

/-- Every matrix coordinate occurs in the canonical list. -/
theorem canonicalMatrixCoordinates_mem (ij : X × X) :
    ij ∈ canonicalMatrixCoordinates (X := X) := by
  rw [canonicalMatrixCoordinates, List.mem_map]
  exact ⟨(Fintype.equivFin (X × X)) ij,
    List.mem_finRange _,
    (Fintype.equivFin (X × X)).symm_apply_apply ij⟩

/-- The canonical matrix coordinates contain every coordinate. -/
theorem canonicalMatrixCoordinates_cover :
    (canonicalMatrixCoordinates (X := X)).toFinset =
      Finset.univ := by
  ext ij
  simp only [List.mem_toFinset, Finset.mem_univ,
    iff_true]
  exact canonicalMatrixCoordinates_mem ij

/-- The canonical list of matrix coordinates has one entry per coordinate. -/
@[simp] theorem canonicalMatrixCoordinates_length :
    (canonicalMatrixCoordinates (X := X)).length =
      Fintype.card (X × X) := by
  simp [canonicalMatrixCoordinates]

/-- Costed printer for the finite indices of the canonical fixed
matrix-coordinate order. Its entire output has constant size once
the palette coordinate type is fixed. -/
noncomputable def canonicalMatrixCoordinateIndexProgram :
    Program Unit (List (Fin (Fintype.card (X × X))))
      unitBitEncoding
      (listBitEncoding
        (finBitEncoding (Fintype.card (X × X)))) :=
  constant unitBitEncoding
    (listBitEncoding
      (finBitEncoding (Fintype.card (X × X))))
    (List.finRange (Fintype.card (X × X)))

/-- The coordinate index program lists the indices of the coordinates. -/
@[simp] theorem canonicalMatrixCoordinateIndexProgram_run :
    (canonicalMatrixCoordinateIndexProgram (X := X)).run () =
      List.finRange (Fintype.card (X × X)) := rfl

end SymPlGH.Bridge
