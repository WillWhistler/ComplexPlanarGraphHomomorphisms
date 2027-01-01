module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalRightMajorRowFields
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalBaseRight

/-!
# Ordinary right-row fields after physical normalization

Every surviving original constraint keeps its label and ordered
port count through substitution, row permutation and right-major
edge renaming.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Each ordinary right row of the source is moved by the final row permutation to a right row of
    the final code with the same label and the same number of ports. -/
theorem actualCanonicalMixedRightMajor_ordinaryFields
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
    (index : CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let finalCode := actualCanonicalMixedRightMajor Q table actual
      scalar hscalar htable source selected hcount
    let oldRow := canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family (.inl index)
    ∃ newRight : Fin finalCode.right.length,
      newRight.val =
        (actualCanonicalFinalRightPerm Q table actual scalar hscalar
          htable source oldRow).val ∧
      (finalCode.right.get newRight).label =
        (source.val.right.get index.1).label ∧
      (finalCode.right.get newRight).ports.length =
        (source.val.right.get index.1).ports.length := by
  dsimp only
  obtain ⟨newRight, hnewRight, hlabel, hlen⟩ :=
    actualCanonicalMixedRightMajor_rightFields Q table actual scalar
      hscalar htable source selected hcount
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source
        (caiFuActualTernaryPhysicalFamily Q table actual scalar
          hscalar htable) (.inl index))
  have hbaseVertex :
      (canonicalBaseRightVertexEquiv Q
        [caiFuActualTernarySignature table] source index).1 =
      canonicalBaseRightVertex Q [caiFuActualTernarySignature table]
        source index.1 index.2 := rfl
  refine ⟨newRight, hnewRight, ?_, ?_⟩
  · exact hlabel.trans (by
      simpa only [canonicalFinalRightRowEquiv_base,
        actualCanonicalFinalRaw, hbaseVertex] using
        canonicalBaseRightVertex_final_label Q
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily Q table actual scalar
            hscalar htable) source index.1 index.2)
  · exact hlen.trans (by
      simpa only [canonicalFinalRightRowEquiv_base,
        actualCanonicalFinalRaw, hbaseVertex] using
        canonicalBaseRightVertex_final_ports_length Q
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily Q table actual scalar
            hscalar htable) source index.1 index.2)

end SymPlGH.Bridge
