module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftWriterSlot
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalLeftIndexEquiv
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftCount

/-!
# Typed final physical left-row permutation

The physical final code places source variables first, then all
inserted gadget left vertices, then all free circles. The generic
OpenCSP writer interleaves circles with each gadget block and applies
one fixed internal-variable enumeration within each occurrence.
This permutation performs exactly those two steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)
  (source : PlaneInput
    (Q.extend [] [caiFuActualTernarySignature table]))
  (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
  (hcount : foreignVertexCount Q.palette
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source).code =
      selected.val.constraints.length)

/-- The final raw code after eliminating foreign labels. -/
noncomputable def actualCanonicalFinalRaw : RawCode :=
  (((eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
      ).recoveredInput Q).val

/-- The left rows of the padded final code. -/
noncomputable def actualCanonicalPaddedLeftRows :=
  (actual.padCopiedCircles selected
    (actualCanonicalFinalRaw Q table actual scalar hscalar htable source)).left

include hcount

/-- The padded left rows are the source's left rows, plus the gadget's left vertices per selected
    constraint, plus the gadget's closed circles per selected constraint. -/
theorem actualCanonicalPaddedLeftRows_length :
    (actualCanonicalPaddedLeftRows Q table actual scalar hscalar htable
      source selected).length =
      source.val.left.length +
        selected.val.constraints.length *
          Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} +
        selected.val.constraints.length * actual.gadget.shape.circles := by
  have hleft := actual_canonical_final_left_count Q table actual scalar
    hscalar htable source
  unfold actualCanonicalPaddedLeftRows
  rw [PaletteFormalBoundary.padCopiedCircles_left_length]
  unfold actualCanonicalFinalRaw
  rw [hleft, hcount]

/-- The padded left rows are the source's left rows plus, per selected constraint, the gadget's
    left vertices and closed circles. -/
theorem actualCanonicalPaddedLeftRows_interleaved_length :
    (actualCanonicalPaddedLeftRows Q table actual scalar hscalar htable
      source selected).length =
      source.val.left.length +
        selected.val.constraints.length *
          (Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} +
            actual.gadget.shape.circles) := by
  rw [actualCanonicalPaddedLeftRows_length Q table actual scalar hscalar
    htable source selected hcount, Nat.mul_add]
  omega

/-- Literal typed permutation of the padded physical left rows. -/
noncomputable def actualCanonicalPaddedLeftPerm :
    Equiv.Perm (Fin (actualCanonicalPaddedLeftRows Q table actual scalar
      hscalar htable source selected).length) := by
  let gadgetCount :=
    Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}
  let circleCount := actual.gadget.shape.circles
  let baseCount := source.val.left.length
  let occurrenceCount := selected.val.constraints.length
  let physicalLength := actualCanonicalPaddedLeftRows_length Q table actual
    scalar hscalar htable source selected hcount
  let interleavedLength :=
    actualCanonicalPaddedLeftRows_interleaved_length Q table actual scalar
      hscalar htable source selected hcount
  exact (Fin.castOrderIso physicalLength).toEquiv |>.trans
    ((separatedToInterleavedLeftIndex baseCount occurrenceCount
      gadgetCount circleCount).trans
      ((actual.physicalToWriterLeftRows baseCount occurrenceCount).trans
        (Fin.castOrderIso interleavedLength.symm).toEquiv))

/-- The complete padded-row permutation fixes each original source
variable row at its literal numeric index. -/
theorem actualCanonicalPaddedLeftPerm_base_val
    (index : Fin source.val.left.length)
    (row : Fin (actualCanonicalPaddedLeftRows Q table actual scalar
      hscalar htable source selected).length)
    (hrow : row.val = index.val) :
    (actualCanonicalPaddedLeftPerm Q table actual scalar hscalar htable
      source selected hcount row).val = index.val := by
  let baseCount := source.val.left.length
  let occurrenceCount := selected.val.constraints.length
  let gadgetCount :=
    Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}
  let circleCount := actual.gadget.shape.circles
  let physicalLength := actualCanonicalPaddedLeftRows_length Q table
    actual scalar hscalar htable source selected hcount
  let interleavedLength :=
    actualCanonicalPaddedLeftRows_interleaved_length Q table actual
      scalar hscalar htable source selected hcount
  have htyped :
      (Fin.castOrderIso physicalLength row) =
        separatedBaseLeftIndex baseCount occurrenceCount
          gadgetCount circleCount index := by
    apply Fin.ext
    simp only [Fin.castOrderIso_apply, Fin.val_cast,
      separatedBaseLeftIndex_val]
    exact hrow
  change ((Fin.castOrderIso interleavedLength.symm)
    (actual.physicalToWriterLeftRows baseCount occurrenceCount
      (separatedToInterleavedLeftIndex baseCount occurrenceCount
        gadgetCount circleCount
          (Fin.castOrderIso physicalLength row)))).val = _
  rw [htyped, separatedToInterleavedLeftIndex_base,
    finSumFinEquiv_apply_left,
    PaletteFormalBoundary.physicalToWriterLeftRows_base]
  simp

/-- A physical gadget left row is moved into its selected occurrence
block, then mapped by the fixed local writer permutation. -/
theorem actualCanonicalPaddedLeftPerm_gadget_val
    (occ : Fin selected.val.constraints.length)
    (slot : Fin (Fintype.card
      {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false}))
    (row : Fin (actualCanonicalPaddedLeftRows Q table actual scalar
      hscalar htable source selected).length)
    (hrow : row.val =
      source.val.left.length +
        occ.val * Fintype.card
          {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} + slot.val) :
    (actualCanonicalPaddedLeftPerm Q table actual scalar hscalar htable
      source selected hcount row).val =
      source.val.left.length +
        occ.val *
          (Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} +
            actual.gadget.shape.circles) +
        (actual.physicalToWriterInternalSlot
          (Fin.castAdd actual.gadget.shape.circles slot)).val := by
  let baseCount := source.val.left.length
  let occurrenceCount := selected.val.constraints.length
  let gadgetCount :=
    Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}
  let circleCount := actual.gadget.shape.circles
  let physicalLength := actualCanonicalPaddedLeftRows_length Q table
    actual scalar hscalar htable source selected hcount
  let interleavedLength :=
    actualCanonicalPaddedLeftRows_interleaved_length Q table actual
      scalar hscalar htable source selected hcount
  have htyped :
      (Fin.castOrderIso physicalLength row) =
        separatedGadgetLeftIndex baseCount occurrenceCount
          gadgetCount circleCount occ slot := by
    apply Fin.ext
    simp only [Fin.castOrderIso_apply, Fin.val_cast,
      separatedGadgetLeftIndex_val]
    exact hrow
  change ((Fin.castOrderIso interleavedLength.symm)
    (actual.physicalToWriterLeftRows baseCount occurrenceCount
      (separatedToInterleavedLeftIndex baseCount occurrenceCount
        gadgetCount circleCount
          (Fin.castOrderIso physicalLength row)))).val = _
  rw [htyped, separatedToInterleavedLeftIndex_gadget,
    finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
    PaletteFormalBoundary.physicalToWriterLeftRows_generated]
  simp only [Fin.castOrderIso_apply, Fin.val_cast,
    Fin.val_natAdd, finProdFinEquiv_apply_val]
  dsimp only [baseCount, occurrenceCount, gadgetCount, circleCount]
  rw [Nat.mul_comm (Fintype.card
    {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false} +
      actual.gadget.shape.circles) occ.val]
  omega

/-- A physical left gadget row at its exact occurrence and local
vertex slot is sent to the generic OpenCSP variable address. -/
theorem actualCanonicalPaddedLeftPerm_gadget_writer_val
    (hbase : source.val.left.length = selected.val.variableCount)
    (occ : Fin selected.val.constraints.length)
    (left : {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false})
    (row : Fin (actualCanonicalPaddedLeftRows Q table actual scalar
      hscalar htable source selected).length)
    (hrow : row.val = source.val.left.length +
      occ.val * Fintype.card
        {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} +
      (actual.physicalLeftOrderSlot left).val) :
    (actualCanonicalPaddedLeftPerm Q table actual scalar hscalar htable
      source selected hcount row).val =
      (openCSPSubstitutionVariable selected actual.toOpenCSPWitness occ
        (Sum.inr (Sum.inl left))).val := by
  rw [actualCanonicalPaddedLeftPerm_gadget_val Q table actual scalar
    hscalar htable source selected hcount occ
    (actual.physicalLeftOrderSlot left) row hrow]
  have hcard : Fintype.card actual.toOpenCSPWitness.Internal =
      Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false} +
        actual.gadget.shape.circles := by
    simpa using Fintype.card_congr actual.physicalInternalOrderSlot
  calc
    _ = selected.val.variableCount +
        occ.val * Fintype.card actual.toOpenCSPWitness.Internal +
        (actual.physicalToWriterInternalSlot
          (Fin.castAdd actual.gadget.shape.circles
            (actual.physicalLeftOrderSlot left))).val := by
          rw [hbase, hcard]
    _ = _ := (actual.openCSP_internalLeftSlot_val selected occ left).symm

/-- An inserted physical left row retains its index when the free
circle rows are appended after the complete recovered left shore. -/
noncomputable def actualCanonicalPaddedInsertedLeftIndex
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    Fin (actualCanonicalPaddedLeftRows Q table actual scalar hscalar
      htable source selected).length := by
  let original := canonicalFinalLeftRowEquiv Q
    [caiFuActualTernarySignature table] source
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable) (.inr origin)
  have hle : (actualCanonicalFinalRaw Q table actual scalar hscalar
      htable source).left.length ≤
      (actualCanonicalPaddedLeftRows Q table actual scalar hscalar
        htable source selected).length := by
    unfold actualCanonicalPaddedLeftRows
    rw [PaletteFormalBoundary.padCopiedCircles_left_length]
    omega
  exact Fin.castLE hle original

omit hcount in theorem actualCanonicalPaddedInsertedLeftIndex_val
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    (actualCanonicalPaddedInsertedLeftIndex Q table actual scalar
      hscalar htable source selected origin).val =
    (canonicalFinalLeftRowEquiv Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable) (.inr origin)).val := by
  simp only [actualCanonicalPaddedInsertedLeftIndex]
  rfl

/-- For each inserted physical left vertex, the complete typed row
permutation prints the same numeric variable ID as the generic
OpenCSP substitution writer. The theorem retains the exact selected
occurrence represented by its physical elimination depth. -/
theorem actualCanonicalPaddedInsertedLeft_writer_val
    (hbase : source.val.left.length = selected.val.variableCount)
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable)) :
    let roster := actualOriginLeftEquiv Q table actual scalar hscalar
      htable (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)
    let occ : Fin selected.val.constraints.length :=
      Fin.cast hcount (roster origin).1
    (actualCanonicalPaddedLeftPerm Q table actual scalar hscalar
      htable source selected hcount
        (actualCanonicalPaddedInsertedLeftIndex Q table actual scalar
          hscalar htable source selected origin)).val =
      (openCSPSubstitutionVariable selected actual.toOpenCSPWitness occ
        (Sum.inr (Sum.inl (roster origin).2))).val := by
  dsimp only
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let roster := actualOriginLeftEquiv Q table actual scalar hscalar
    htable host
  let occ : Fin selected.val.constraints.length :=
    Fin.cast hcount (roster origin).1
  have hdepth : occ.val = origin.1.depth := by
    change (roster origin).1.val = origin.1.depth
    exact actualOriginLeftEquiv_depth Q table actual scalar hscalar
      htable host origin
  have hrank := actualCanonicalInsertedLeft_physicalRank_orderSlot
    Q table actual scalar hscalar htable source origin
  have hrow :
      (actualCanonicalPaddedInsertedLeftIndex Q table actual scalar
        hscalar htable source selected origin).val =
      source.val.left.length +
        occ.val * Fintype.card
          {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} +
        (actual.physicalLeftOrderSlot (roster origin).2).val := by
    rw [actualCanonicalPaddedInsertedLeftIndex_val]
    dsimp only at hrank
    rw [hdepth]
    exact hrank
  exact actualCanonicalPaddedLeftPerm_gadget_writer_val Q table actual
    scalar hscalar htable source selected hcount hbase occ
    (roster origin).2 _ hrow

end SymPlGH.Bridge
