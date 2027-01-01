module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalInsertedScope
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightPerm

/-!
# Copied-circle padding preserves generated physical right-row slots

Padding appends only isolated left rows.  A padded right-row index that
names an inserted origin is therefore sent by the canonical physical
permutation to the same occurrence-major OpenCSP writer slot.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The final right permutation sends the padded right row of an inserted vertex to the number of
    base right rows plus its open CSP right slot. -/
theorem actualCanonicalPaddedRight_inserted_openCSPSlot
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
        hscalar htable))
    (paddedRight : Fin
      (actualCanonicalPaddedRaw Q table actual scalar hscalar htable
        source selected).right.length)
    (hrow : paddedRight.val =
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source
        (caiFuActualTernaryPhysicalFamily Q table actual scalar
          hscalar htable) (.inr origin)).val) :
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let roster := actualOriginConstraintProdEquiv Q table actual scalar
      hscalar htable host
    let occ := Fin.cast hcount origin.1.ordinal
    (actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source paddedRight).val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      (actual.openCSPRightSlot selected occ (roster origin).2).val := by
  dsimp only
  have htyped : paddedRight =
      canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source
        (caiFuActualTernaryPhysicalFamily Q table actual scalar
          hscalar htable) (.inr origin) := Fin.ext hrow
  rw [htyped]
  exact actualCanonicalFinalRightPerm_inserted_openCSPSlot
    Q table actual scalar hscalar htable source selected hcount origin

end SymPlGH.Bridge
