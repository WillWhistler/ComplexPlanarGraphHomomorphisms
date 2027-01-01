module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginRowFields
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalMixedCandidate

/-!
# Label and arity of reordered physical right rows

Circle padding preserves the right shore. The typed row permutation
changes only its indices, and right-major edge renaming preserves each
row's label and number of ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Every right row of the canonical final raw code reappears in the final mixed right-major code
    at its permuted position, with the same label and the same number of ports. -/
theorem actualCanonicalMixedRightMajor_rightFields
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
    (row : Fin (actualCanonicalFinalRaw Q table actual scalar hscalar
      htable source).right.length) :
    let finalCode := actualCanonicalMixedRightMajor Q table actual
      scalar hscalar htable source selected hcount
    ∃ newRight : Fin finalCode.right.length,
      newRight.val =
        (actualCanonicalFinalRightPerm Q table actual scalar hscalar
          htable source row).val ∧
      (finalCode.right.get newRight).label =
        ((actualCanonicalFinalRaw Q table actual scalar hscalar
          htable source).right.get row).label ∧
      (finalCode.right.get newRight).ports.length =
        ((actualCanonicalFinalRaw Q table actual scalar hscalar
          htable source).right.get row).ports.length := by
  dsimp only
  let raw := actualCanonicalFinalRaw Q table actual scalar hscalar
    htable source
  let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
    htable source selected
  let left := actualCanonicalPaddedLeftPerm Q table actual scalar
    hscalar htable source selected hcount
  let right := actualCanonicalFinalRightPerm Q table actual scalar
    hscalar htable source
  have hpadded : padded.right = raw.right := by
    rfl
  let paddedRow : Fin padded.right.length :=
    Fin.cast (congrArg List.length hpadded.symm) row
  have hpaddedRow : paddedRow = row := by
    apply Fin.ext
    rfl
  let moved := padded.permuteWholeRows left right
  let movedRow : Fin moved.right.length :=
    Fin.cast (padded.permuteWholeRows_right_length left right).symm
      (right paddedRow)
  have hmoved : moved.right.get movedRow = padded.right.get paddedRow :=
    padded.permuteWholeRows_right_get left right paddedRow
  let renamed := rawCodeRightMajorPermutation moved
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount)
  let finalCode := moved.renameEdges renamed
  let newRight : Fin finalCode.right.length :=
    Fin.cast (by simp [finalCode]) movedRow
  have hnewRight : newRight.val = movedRow.val := by
    simp [newRight]
  have hrenamed : finalCode.right.get newRight =
      (moved.right.get movedRow).mapEdges renamed := by
    change (moved.right.map (Row.mapEdges renamed))[newRight.val] =
      (moved.right[movedRow.val]).mapEdges renamed
    simp only [List.getElem_map]
    exact congrArg (Row.mapEdges renamed)
      (getElem_congr_idx hnewRight)
  have hraw : padded.right.get paddedRow = raw.right.get row := by
    change raw.right.get paddedRow = raw.right.get row
    rw [hpaddedRow]
  refine ⟨newRight, ?_, ?_, ?_⟩
  · change newRight.val = (right row).val
    rw [hnewRight]
    change (right paddedRow).val = (right row).val
    rw [hpaddedRow]
  · change (finalCode.right.get newRight).label =
      (raw.right.get row).label
    rw [hrenamed, hmoved, hraw]
    rfl
  · change (finalCode.right.get newRight).ports.length =
      (raw.right.get row).ports.length
    rw [hrenamed, hmoved, hraw]
    exact Row.mapEdges_ports_length renamed _

/-- For an inserted origin, the final mixed right-major code has a right row at the permuted
    position of the origin's row whose label and port count are those of the open-CSP substitution
    constraint of the origin. -/
theorem actualCanonicalMixedRightMajor_generatedFields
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
    (origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable)) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let finalCode := actualCanonicalMixedRightMajor Q table actual
      scalar hscalar htable source selected hcount
    let row := canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family (.inr origin)
    let right := (actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host origin).2
    let target := openCSPSubstitutionConstraint selected
      actual.toOpenCSPWitness (Fin.cast hcount origin.1.ordinal) right
    ∃ newRight : Fin finalCode.right.length,
      newRight.val =
        (actualCanonicalFinalRightPerm Q table actual scalar hscalar
          htable source row).val ∧
      (finalCode.right.get newRight).label = target.label ∧
      (finalCode.right.get newRight).ports.length =
        target.scope.length := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily Q table actual
    scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let row := canonicalFinalRightRowEquiv Q
    [caiFuActualTernarySignature table] source family (.inr origin)
  let right := (actualOriginConstraintProdEquiv Q table actual
    scalar hscalar htable host origin).2
  let target := openCSPSubstitutionConstraint selected
    actual.toOpenCSPWitness (Fin.cast hcount origin.1.ordinal) right
  obtain ⟨newRight, hindex, hlabel, harity⟩ :=
    actualCanonicalMixedRightMajor_rightFields Q table actual scalar
      hscalar htable source selected hcount row
  have hfields := actualCanonicalInserted_recovered_vs_cspFields
    Q table actual scalar hscalar htable source selected hcount origin
  exact ⟨newRight, hindex, hlabel.trans hfields.1,
    harity.trans hfields.2⟩

end SymPlGH.Bridge
