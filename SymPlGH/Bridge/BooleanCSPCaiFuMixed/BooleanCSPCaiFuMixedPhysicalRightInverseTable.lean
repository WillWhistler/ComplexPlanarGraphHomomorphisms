module

public import SymPlGH.Bridge.Numeric.NumericFixedBlockInverseRowTable
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalMixedCandidate

/-!
# Paid inverse table for the actual mixed physical right rows

The generic fixed-block inverse printer specializes to the actual
right-shore gadget order. The source-specific physical row count is
handled by the checked final-right length identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The physical-to-writer permutation of the right rows is a fixed block permutation. -/
theorem PaletteFormalBoundary.physicalToWriterRightRows_eq_fixedBlock
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (base blockCount : ℕ) :
    actual.physicalToWriterRightRows base blockCount =
      fixedBlockRowPerm base blockCount
        (Fintype.card actual.toOpenCSPWitness.Constraint)
        actual.physicalToWriterRightSlot := rfl

/-- The standard-TM2 fixed-block printer emits exactly the right
inverse-index list required by the actual physical row-reorder
machine. Its input counts are the source ordinary-row count and the
paid foreign-vertex count. -/
theorem actualCanonicalRightInverseTable_exact
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table])) :
    let raw := actualCanonicalFinalRaw Q table actual scalar hscalar
      htable source
    let base := Fintype.card (CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source)
    let blockCount := foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code
    (numericFixedBlockInverseRowTable
      (Fintype.card actual.toOpenCSPWitness.Constraint)
      actual.physicalToWriterRightSlot).run (base, blockCount) =
      List.ofFn (fun target : Fin raw.right.length =>
        ((actualCanonicalFinalRightPerm Q table actual scalar hscalar
          htable source).symm target).val) := by
  dsimp only
  let base := Fintype.card (CanonicalBaseRightIndex Q
    [caiFuActualTernarySignature table] source)
  let blockCount := foreignVertexCount Q.palette
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source).code
  let width := Fintype.card actual.toOpenCSPWitness.Constraint
  have hlength := actualCanonicalFinalRight_length Q table actual
    scalar hscalar htable source
  have hcast := numericFixedBlockInverseRowTable_cast base blockCount
    width (actualCanonicalFinalRaw Q table actual scalar hscalar htable
      source).right.length actual.physicalToWriterRightSlot hlength
  rw [← actual.physicalToWriterRightRows_eq_fixedBlock base blockCount]
    at hcast
  exact hcast

end SymPlGH.Bridge
