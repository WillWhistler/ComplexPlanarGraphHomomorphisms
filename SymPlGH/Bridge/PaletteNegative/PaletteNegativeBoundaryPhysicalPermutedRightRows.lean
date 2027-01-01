module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightPerm
public import Mathlib.Data.List.FinRange

/-!
# Physical right rows in generic writer order

The exact final physical right-row permutation is a typed equivalence
of row indices. Applying its inverse to each target index gives a
literal reordered row list. The list is a permutation of the physical
rows and reads each original row at its mapped target address.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The physical right rows in the order of the generic writer. -/
noncomputable def actualCanonicalPermutedRightRows
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table])) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)).final
    let raw := (final.recoveredInput Q).val
    List (Row raw.edgeCount) := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  let raw := (final.recoveredInput Q).val
  let perm := actualCanonicalFinalRightPerm Q table actual
    scalar hscalar htable source
  exact List.ofFn fun target : Fin raw.right.length =>
    raw.right.get (perm.symm target)

/-- The permuted right rows have the right number of rows. -/
@[simp] theorem actualCanonicalPermutedRightRows_length
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table])) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)).final
    let raw := (final.recoveredInput Q).val
    (actualCanonicalPermutedRightRows Q table actual scalar
      hscalar htable source).length = raw.right.length := by
  simp [actualCanonicalPermutedRightRows]

end SymPlGH.Bridge
