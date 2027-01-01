module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginLocalIndex
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalInsertedRowFields
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightRoster

/-!
# Global inserted-origin labels and arities

The product roster selects one actual witness constraint per physical
insertion origin. Its source label and port count agree exactly with
that witness constraint, even after the later substitutions move the
vertex to its final recovered row.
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

/-- The label of a gadget origin row is the label of the corresponding constraint of the witness. -/
theorem actualOriginConstraintProdEquiv_label
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    origin.1.sourceLabel.2 =
      ((actual.toOpenCSPWitness).label
        (actualOriginConstraintProdEquiv Q table actual
          scalar hscalar htable host origin).2).val := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  have hpair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1
  change PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2 = origin.1 at hpair
  have hside : (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      pair.2).sourceLabel.1 = true := by
    rw [hpair]
    exact origin.2
  have hlabel := actualStage_sourceLabel
    Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2
  have hrightLabel := actual.rightCSPLabel_val
    (actualStageConstraintEquiv Q table actual scalar hscalar htable
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      ⟨pair.2, hside⟩)
  have hstage :
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1)
        pair.2).sourceLabel.2 =
      ((actual.toOpenCSPWitness).label
        (actualStageConstraintEquiv Q table actual scalar hscalar htable
          (PhysicalInsertionStage.atOrdinal Q []
            [caiFuActualTernarySignature table] family host pair.1)
          ⟨pair.2, hside⟩)).val := by
    exact (congrArg Prod.snd hlabel).trans hrightLabel.symm
  exact (congrArg (fun x => x.sourceLabel.2) hpair.symm).trans hstage

/-- The arity of a gadget origin row is the arity of the corresponding constraint of the witness. -/
theorem actualOriginConstraintProdEquiv_arity
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    origin.1.sourceArity =
      (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualOriginConstraintProdEquiv Q table actual
            scalar hscalar htable host origin).2) := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  have hpair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).apply_symm_apply origin.1
  change PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2 = origin.1 at hpair
  have hside : (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      pair.2).sourceLabel.1 = true := by
    rw [hpair]
    exact origin.2
  have harity := actualStage_sourceArity
    Q table actual scalar hscalar htable
    (PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host pair.1)
    pair.2
  have hrightArity := actual.rightCSPLabel_arity
    (actualStageConstraintEquiv Q table actual scalar hscalar htable
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      ⟨pair.2, hside⟩)
  have hstage :
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table] family host pair.1)
        pair.2).sourceArity =
      (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualStageConstraintEquiv Q table actual scalar hscalar htable
            (PhysicalInsertionStage.atOrdinal Q []
              [caiFuActualTernarySignature table] family host pair.1)
            ⟨pair.2, hside⟩)) := by
    exact harity.trans hrightArity.symm
  exact (congrArg (fun x => x.sourceArity) hpair.symm).trans hstage

/-- The actual final recovered physical row and the target witness
constraint have exactly the same numeric label and port count. -/
theorem actualCanonicalInserted_recoveredFields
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
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let raw := (final.recoveredInput Q).val
    let row := raw.right.get (canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family
      (.inr origin))
    let right := (actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host origin).2
    row.label = ((actual.toOpenCSPWitness).label right).val ∧
      row.ports.length =
        (languageOfList Q.palette.right).arity
          ((actual.toOpenCSPWitness).label right) := by
  dsimp only
  have hrow := origin.1.finalRecoveredRightRow_label Q []
    [caiFuActualTernarySignature table] origin.2
  have hports := origin.1.finalRecoveredRightRow_ports_length Q []
    [caiFuActualTernarySignature table] origin.2
  rw [canonicalFinalRightRowEquiv_inserted]
  exact ⟨hrow.trans (actualOriginConstraintProdEquiv_label
      Q table actual scalar hscalar htable _ origin),
    hports.trans (actualOriginConstraintProdEquiv_arity
      Q table actual scalar hscalar htable _ origin)⟩

/-- At the selected occurrence, the target copied CSP constraint has
the same label and number of ordered ports as the final recovered
physical gadget row. The scope entries are compared separately, since
they require the final edge and variable permutations. -/
theorem actualCanonicalInserted_recovered_vs_cspFields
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
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let raw := (final.recoveredInput Q).val
    let row := raw.right.get (canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family
      (.inr origin))
    let right := (actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host origin).2
    let target := openCSPSubstitutionConstraint selected
      actual.toOpenCSPWitness
      (Fin.cast hcount origin.1.ordinal) right
    row.label = target.label ∧
      row.ports.length = target.scope.length := by
  dsimp only
  have hfields := actualCanonicalInserted_recoveredFields
    Q table actual scalar hscalar htable source origin
  refine ⟨hfields.1, ?_⟩
  calc
    _ = (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualOriginConstraintProdEquiv Q table actual scalar hscalar
            htable (canonicalExtendedHost Q []
              [caiFuActualTernarySignature table] source) origin).2) :=
      hfields.2
    _ = _ := by
      simp [openCSPSubstitutionConstraint,
        openCSPSubstitutionScope]

end SymPlGH.Bridge
