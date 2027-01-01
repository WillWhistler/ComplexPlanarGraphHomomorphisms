module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalBaseScope
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOrdinaryRightMate
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryFields

/-!
# Ordinary right-port scope after actual substitution

For a persistent original-language right row, the final pairing
still reaches the same original left variable. Reverse incidence at
its permuted right row therefore prints that left-row number.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For a source right row with a base label and a stored port, the final right-major code has, at
    the permuted row and the same port, reverse incidence scope equal to the left vertex joined to
    that port. -/
theorem actualCanonicalMixedRightMajor_ordinaryScopeAt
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
    (index : Fin source.val.right.length)
    (hbase : (source.val.right.get index).label < Q.palette.right.length)
    (storedPort : Fin (source.val.right.get index).ports.length) :
    let code := source.val
    let left := (sidePortEquiv code.left source.property.1.2.2.1).symm
      (edgeAt code.right ⟨index, storedPort⟩)
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let finalCode := actualCanonicalMixedRightMajor Q table actual
      scalar hscalar htable source selected hcount
    let oldRow := canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family
      (.inl ⟨index, hbase⟩)
    ∃ newRight : Fin finalCode.right.length,
      newRight.val =
        (actualCanonicalFinalRightPerm Q table actual scalar hscalar
          htable source oldRow).val ∧
      ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
        newPort.val = storedPort.val ∧
        ((caiFuReverseIncidence finalCode.toNumeric).constraints[
          newRight.val]?.map fun row => row.scope[newPort.val]?) =
          some (some left.1.val) := by
  dsimp only
  let code := source.val
  let hleft := source.property.1.2.2.1
  let hright := source.property.1.2.2.2
  let left := (sidePortEquiv code.left hleft).symm
    (edgeAt code.right ⟨index, storedPort⟩)
  let family := caiFuActualTernaryPhysicalFamily Q table actual
    scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let oldRight := canonicalBaseRightVertex Q
    [caiFuActualTernarySignature table] source index hbase
  let oldLeft := (canonicalBaseLeftVertexEquiv Q
    [caiFuActualTernarySignature table] source left.1).1
  let physical_port : Fin (host.code.shape.arity oldRight.1) :=
    (canonicalTruePort code hleft hright ⟨index, storedPort⟩).2
  have hphysical : physical_port.val = (Fin.rev storedPort).val := rfl
  obtain ⟨oldLeftPort, hpair⟩ :=
    canonicalOrdinaryRightPort_finalBaseLeft Q
      [caiFuActualTernarySignature table] source family index hbase
      storedPort physical_port hphysical
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let finalRight := canonicalFinalTrueVertexEquiv Q
    [caiFuActualTernarySignature table] source family
    (.inl ⟨index, hbase⟩)
  let finalLeft := canonicalFinalFalseVertexEquiv Q
    [caiFuActualTernarySignature table] source family (.inl left.1)
  let finalRightPort : Fin (final.code.shape.arity finalRight.1) :=
    Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
      [caiFuActualTernarySignature table] family host oldRight).symm
      physical_port
  let finalLeftPort : Fin (final.code.shape.arity finalLeft.1) :=
    Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
      [caiFuActualTernarySignature table] family host oldLeft).symm
      oldLeftPort
  have hpaired : final.code.shape.pairing
      (final.code.shape.portFlag finalRight.1 finalRightPort) =
      final.code.shape.portFlag finalLeft.1 finalLeftPort := by
    exact hpair
  obtain ⟨paddedRight, hpadded, newRight, hnewRight,
      newPort, hnewPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_baseScope_of_pair Q table actual
      scalar hscalar htable source selected hcount left.1
      finalRight finalRightPort finalLeftPort hpaired
  refine ⟨newRight, ?_, newPort, ?_, hscope⟩
  · have hrow : paddedRight.val =
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inl ⟨index, hbase⟩)).val := by
      exact hpadded
    have hsame : paddedRight =
        canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inl ⟨index, hbase⟩) := Fin.ext hrow
    simpa only [hsame] using hnewRight
  · have hsize : final.code.shape.arity finalRight.1 =
        (source.val.right.get index).ports.length := by
      calc
        _ = host.code.shape.arity oldRight.1 := by
          exact (eliminateForeignLabelsBaseVertex_arity Q []
            [caiFuActualTernarySignature table] family host oldRight)
        _ = _ := canonicalBaseRightVertex_arity Q
          [caiFuActualTernarySignature table] source index hbase
    have hphysicalVal : (Fin.rev finalRightPort).val = storedPort.val := by
      simp only [Fin.val_rev]
      have hportVal : finalRightPort.val = physical_port.val := rfl
      have hstored : (Fin.rev storedPort).val =
          (source.val.right.get index).ports.length -
            (storedPort.val + 1) := by simp only [Fin.val_rev]
      omega
    exact hnewPort.trans hphysicalVal

end SymPlGH.Bridge
