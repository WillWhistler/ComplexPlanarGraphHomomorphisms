module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalLocalRank

/-!
# Typed right-row permutation of the actual physical output

The final physical right rows consist exactly of the ordinary source
rows and one fixed set of actual-gadget constraints per exceptional
occurrence. Their cardinality matches the occurrence-major generic
writer. A fixed local permutation converts physical gadget order to
the writer's selected `Fintype.equivFin` enumeration.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Exact cardinality of the final physical right shore after every
actual ternary occurrence has been replaced. -/
theorem actualCanonicalFinalRight_length
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table])) :
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    (((eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
        ).recoveredInput Q).val.right.length =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      foreignVertexCount Q.palette host.code *
        Fintype.card actual.toOpenCSPWitness.Constraint := by
  dsimp only
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  have hright := Fintype.card_congr
    (canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family)
  have hgenerated := Fintype.card_congr
    (actualOriginConstraintProdEquiv Q table actual scalar
      hscalar htable host)
  simp only [Fintype.card_sum, Fintype.card_fin,
    Fintype.card_prod] at hright hgenerated
  dsimp only [host, family] at hright hgenerated ⊢
  have hgenerated' :
      Fintype.card (CanonicalTrueInsertedOrigin Q
        [caiFuActualTernarySignature table] source
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable)) =
      foreignVertexCount Q.palette
        (canonicalExtendedHost Q []
          [caiFuActualTernarySignature table] source).code *
        Fintype.card actual.toOpenCSPWitness.Constraint := by
    convert hgenerated using 1
  omega

/-- The physical-to-writer right-row permutation, typed by the
actual recovered output length. Its fixed local table is applied to
every exceptional occurrence after the ordinary prefix. -/
noncomputable def actualCanonicalFinalRightPerm
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table])) :
    Equiv.Perm (Fin (((eliminateForeignLabels Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)).final
        ).recoveredInput Q).val.right.length) := by
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let ordinaryCount := Fintype.card (CanonicalBaseRightIndex Q
    [caiFuActualTernarySignature table] source)
  let occurrenceCount := foreignVertexCount Q.palette host.code
  let hlength := actualCanonicalFinalRight_length Q table actual
    scalar hscalar htable source
  exact (Fin.castOrderIso hlength).toEquiv.trans
    ((actual.physicalToWriterRightRows ordinaryCount occurrenceCount).trans
      (Fin.castOrderIso hlength.symm).toEquiv)

/-- The typed permutation sends each actual generated physical row to
the generic occurrence-major address with precisely the fixed local
physical-to-writer slot conversion. -/
theorem actualCanonicalFinalRightPerm_inserted_val
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let roster := actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host
    (actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin))).val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      origin.1.depth *
        Fintype.card actual.toOpenCSPWitness.Constraint +
      (actual.physicalToWriterRightSlot
        (actual.physicalRightOrderSlot (roster origin).2)).val := by
  dsimp only
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let ordinaryCount := Fintype.card (CanonicalBaseRightIndex Q
    [caiFuActualTernarySignature table] source)
  let occurrenceCount := foreignVertexCount Q.palette host.code
  let localSlot := actual.physicalRightOrderSlot
    (actualOriginConstraintProdEquiv Q table actual scalar hscalar
      htable host origin).2
  let hlength := actualCanonicalFinalRight_length Q table actual
    scalar hscalar htable source
  have hphysical := actualCanonicalInserted_physicalRank_orderSlot
    Q table actual scalar hscalar htable source origin
  have hp :
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin)).val =
      ordinaryCount + origin.1.depth *
        Fintype.card actual.toOpenCSPWitness.Constraint +
        localSlot.val := by
    simpa only [ordinaryCount, localSlot, host, family] using hphysical
  have htyped :
      (Fin.castOrderIso hlength)
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr origin)) =
        Fin.natAdd ordinaryCount
          (finProdFinEquiv (origin.1.ordinal, localSlot)) := by
    apply Fin.ext
    simp only [Fin.castOrderIso_apply, Fin.val_cast,
      Fin.val_natAdd, finProdFinEquiv_apply_val]
    rw [hp]
    simp only [PhysicalInsertedOrigin.ordinal]
    have hcomm :
        Fintype.card actual.toOpenCSPWitness.Constraint *
          origin.1.depth =
        origin.1.depth *
          Fintype.card actual.toOpenCSPWitness.Constraint :=
      Nat.mul_comm _ _
    omega
  let perm := ((Fin.castOrderIso hlength).toEquiv).trans
    ((actual.physicalToWriterRightRows ordinaryCount occurrenceCount).trans
      ((Fin.castOrderIso hlength.symm).toEquiv))
  change (perm (canonicalFinalRightRowEquiv Q
    [caiFuActualTernarySignature table] source family
    (.inr origin))).val = _
  dsimp only [perm, Equiv.trans_apply]
  have htyped' :
      ((Fin.castOrderIso hlength).toEquiv)
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr origin)) =
        Fin.natAdd ordinaryCount
          (finProdFinEquiv (origin.1.ordinal, localSlot)) := htyped
  rw [htyped']
  rw [actual.physicalToWriterRightRows_generated]
  change ((Fin.castOrderIso hlength.symm)
      (Fin.natAdd ordinaryCount
        (finProdFinEquiv (origin.1.ordinal,
          actual.physicalToWriterRightSlot localSlot)))).val = _
  simp only [Fin.castOrderIso_apply, Fin.val_cast,
    Fin.val_natAdd, finProdFinEquiv_apply_val]
  dsimp only [ordinaryCount, localSlot, host, family]
  simp only [PhysicalInsertedOrigin.ordinal]
  have hcomm : Fintype.card actual.toOpenCSPWitness.Constraint *
      origin.1.depth = origin.1.depth *
        Fintype.card actual.toOpenCSPWitness.Constraint :=
    Nat.mul_comm _ _
  omega

/-- Once the physical foreign-occurrence count is identified with a
checked source's selected-constraint count, the permuted final row
lands at the exact generic `openCSPRightSlot` for the same occurrence
and actual witness constraint. -/
theorem actualCanonicalFinalRightPerm_inserted_openCSPSlot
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
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let roster := actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host
    let occ := Fin.cast hcount origin.1.ordinal
    (actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin))).val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      (actual.openCSPRightSlot selected occ (roster origin).2).val := by
  dsimp only
  have hphysical := actualCanonicalFinalRightPerm_inserted_val
    Q table actual scalar hscalar htable source origin
  have hslot := actual.openCSPRightSlot_val_physical selected
    (Fin.cast hcount origin.1.ordinal)
    ((actualOriginConstraintProdEquiv Q table actual scalar hscalar
      htable (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)) origin).2
  rw [hslot]
  simpa only [Fin.val_cast, PhysicalInsertedOrigin.ordinal,
    Nat.add_assoc] using hphysical

end SymPlGH.Bridge
