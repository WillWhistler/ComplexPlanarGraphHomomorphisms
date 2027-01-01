module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPaddedRightSlot
/-!
# Exact generated-row scope values after physical substitution

The source-base and inserted-gadget-left cases are placed at the
same occurrence-major generated right row as the numeric OpenCSP
writer.  The remaining source-specific bridge classifies each actual
gadget right port into these two physical pairing cases.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- If a port of an inserted right vertex is paired with a port of a source variable in the final
    code, then in the generated right row that port, at reversed position, has the source variable
    as its scope entry. -/
theorem actualCanonicalMixedRightMajor_generatedBaseScope
    (Q : Presentation 2)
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
    (rightOrigin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable))
    (sourceVariable : Fin source.val.left.length) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let right := canonicalFinalTrueVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr rightOrigin)
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family
      (.inl sourceVariable)
    ∀ (rightPort : Fin (final.code.shape.arity right.1))
      (leftPort : Fin (final.code.shape.arity left.1)),
      final.code.shape.pairing
        (final.code.shape.portFlag right.1 rightPort) =
        final.code.shape.portFlag left.1 leftPort →
      let roster := actualOriginConstraintProdEquiv Q table actual
        scalar hscalar htable host
      let occ := Fin.cast hcount rightOrigin.1.ordinal
      let finalCode := actualCanonicalMixedRightMajor Q table actual
        scalar hscalar htable source selected hcount
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
            (actual.openCSPRightSlot selected occ
              (roster rightOrigin).2).val ∧
        ∃ newRightPort : Fin (finalCode.right.get newRight).ports.length,
          newRightPort.val = (Fin.rev rightPort).val ∧
          ((caiFuReverseIncidence finalCode.toNumeric).constraints[
              newRight.val]?.map fun row =>
              row.scope[newRightPort.val]?) =
            some (some sourceVariable.val) := by
  dsimp only
  intro rightPort leftPort hpair
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let right := canonicalFinalTrueVertexEquiv Q
    [caiFuActualTernarySignature table] source family (.inr rightOrigin)
  obtain ⟨paddedRight, hrow, newRight, hnewRight,
      newRightPort, hnewPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_baseScope_of_pair
      Q table actual scalar hscalar htable source selected hcount
      sourceVariable right rightPort leftPort hpair
  have hslot := actualCanonicalPaddedRight_inserted_openCSPSlot
    Q table actual scalar hscalar htable source selected hcount
    rightOrigin paddedRight hrow
  exact ⟨newRight, hnewRight.trans hslot,
    newRightPort, hnewPort, hscope⟩

/-- A generated right port paired to an inserted same-occurrence
gadget-left vertex prints its exact OpenCSP internal-variable slot. -/
theorem actualCanonicalMixedRightMajor_generatedInsertedScope
    (Q : Presentation 2)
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
    (hbase : source.val.left.length = selected.val.variableCount)
    (rightOrigin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable))
    (leftOrigin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let right := canonicalFinalTrueVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr rightOrigin)
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr leftOrigin)
    ∀ (rightPort : Fin (final.code.shape.arity right.1))
      (leftPort : Fin (final.code.shape.arity left.1)),
      final.code.shape.pairing
        (final.code.shape.portFlag right.1 rightPort) =
        final.code.shape.portFlag left.1 leftPort →
      let roster := actualOriginConstraintProdEquiv Q table actual
        scalar hscalar htable host
      let occ := Fin.cast hcount rightOrigin.1.ordinal
      let leftRoster := actualOriginLeftEquiv Q table actual
        scalar hscalar htable host
      let leftOcc := Fin.cast hcount (leftRoster leftOrigin).1
      let finalCode := actualCanonicalMixedRightMajor Q table actual
        scalar hscalar htable source selected hcount
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
            (actual.openCSPRightSlot selected occ
              (roster rightOrigin).2).val ∧
        ∃ newRightPort : Fin (finalCode.right.get newRight).ports.length,
          newRightPort.val = (Fin.rev rightPort).val ∧
          ((caiFuReverseIncidence finalCode.toNumeric).constraints[
              newRight.val]?.map fun row =>
              row.scope[newRightPort.val]?) =
            some (some (openCSPSubstitutionVariable selected
              actual.toOpenCSPWitness leftOcc
              (Sum.inr (Sum.inl
                (leftRoster leftOrigin).2))).val) := by
  dsimp only
  intro rightPort leftPort hpair
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let right := canonicalFinalTrueVertexEquiv Q
    [caiFuActualTernarySignature table] source family (.inr rightOrigin)
  obtain ⟨paddedRight, hrow, newRight, hnewRight,
      newRightPort, hnewPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_insertedScope_of_pair
      Q table actual scalar hscalar htable source selected hcount hbase
      leftOrigin right rightPort leftPort hpair
  have hslot := actualCanonicalPaddedRight_inserted_openCSPSlot
    Q table actual scalar hscalar htable source selected hcount
    rightOrigin paddedRight hrow
  exact ⟨newRight, hnewRight.trans hslot,
    newRightPort, hnewPort, hscope⟩

end SymPlGH.Bridge
