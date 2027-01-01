module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetStageConstraint
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginConstraints
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRawGeometry
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalInsertedLexRank

/-!
# Exact cardinality of earlier occurrence fibers

The physical insertion roster is occurrence-major. Once its true-side
vertices are identified with an occurrence index and a fixed witness
constraint, the number of vertices from earlier occurrences is the
occurrence index times the witness-constraint count. This finite
equivalence keeps the arbitrary enumeration of witness constraints
separate from the physical local vertex order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A finite roster equivalent to `Fin n × Y` has exactly `d * |Y|`
elements whose occurrence coordinate precedes `d`. -/
theorem card_earlier_fibers_of_equiv
    {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (roster : X ≃ Fin n × Y)
    (depth : X → Fin n)
    (hdepth : ∀ x, (roster x).1 = depth x)
    (d : Fin n) :
    Fintype.card {x : X // (depth x).val < d.val} =
      d.val * Fintype.card Y := by
  let truncated : {x : X // (depth x).val < d.val} ≃
      Fin d.val × Y := {
    toFun := fun x =>
      (⟨(roster x.1).1.val, by
        rw [hdepth]
        exact x.2⟩, (roster x.1).2)
    invFun := fun pair =>
      ⟨roster.symm
        (⟨pair.1.val, lt_trans pair.1.isLt d.isLt⟩, pair.2), by
          rw [← hdepth]
          simp⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply roster.injective
      apply Prod.ext
      · simp
      · simp
    right_inv := by
      intro pair
      apply Prod.ext
      · apply Fin.ext
        simp
      · simp }
  calc
    Fintype.card {x : X // (depth x).val < d.val} =
        Fintype.card (Fin d.val × Y) := Fintype.card_congr truncated
    _ = d.val * Fintype.card Y := by simp

/-- The target generic writer's right-row slot is occurrence-major.
Its local factor uses the witness's fixed `Fintype.equivFin`
enumeration, which need not be physical vertex order. -/
theorem PaletteFormalBoundary.openCSPRightSlot_val
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (right : diagram.toOpenCSPWitness.Constraint) :
    (diagram.openCSPRightSlot source occ right).val =
      occ.val * Fintype.card diagram.toOpenCSPWitness.Constraint +
        ((Fintype.equivFin diagram.toOpenCSPWitness.Constraint)
          right).val := by
  simp only [PaletteFormalBoundary.openCSPRightSlot,
    finProdFinEquiv_apply_val]
  simp only [Nat.mul_comm, Nat.add_comm]

/-- The actual physical insertion trace has one complete fixed
right-gadget constraint roster at every earlier foreign occurrence. -/
theorem actualOriginConstraint_earlier_card
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (ordinal : Fin (foreignVertexCount Q.palette host.code)) :
    Fintype.card {origin :
        {origin : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          origin.sourceLabel.1 = true} //
      origin.1.depth < ordinal.val} =
        ordinal.val *
          Fintype.card actual.toOpenCSPWitness.Constraint := by
  let roster := actualOriginConstraintProdEquiv Q table actual
    scalar hscalar htable host
  have hdepth : ∀ origin, (roster origin).1 = origin.1.ordinal := by
    intro origin
    apply Fin.ext
    exact actualOriginConstraintProdEquiv_fst
      Q table actual scalar hscalar htable host origin
  have hcard := card_earlier_fibers_of_equiv roster
    (fun origin => origin.1.ordinal) hdepth ordinal
  exact (Fintype.card_congr
    ((Equiv.refl _).subtypeEquiv (by intro x; rfl))).trans hcard

/-- The actual final physical rank of an inserted right row has a
closed occurrence-major prefix. The last term is the physical order
within that occurrence's fixed gadget; it is kept separate because
the generic writer uses an arbitrary fixed `Fintype.equivFin`
enumeration of witness constraints. -/
theorem actualCanonicalInserted_physicalRank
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
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    (canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family
        (.inr origin)).val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      origin.1.depth *
        Fintype.card actual.toOpenCSPWitness.Constraint +
      Fintype.card {prior : CanonicalTrueInsertedOrigin Q
          [caiFuActualTernarySignature table] source family //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} := by
  dsimp only
  rw [canonicalFinalRightRowEquiv_inserted_lex_rank]
  have hcount :
      Fintype.card {prior : CanonicalTrueInsertedOrigin Q
          [caiFuActualTernarySignature table] source
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) //
        prior.1.depth < origin.1.depth} =
        origin.1.depth *
          Fintype.card actual.toOpenCSPWitness.Constraint := by
    convert (actualOriginConstraint_earlier_card Q table actual scalar
        hscalar htable
        (canonicalExtendedHost Q [] [caiFuActualTernarySignature table]
          source) origin.1.ordinal) using 1
    · exact Fintype.card_congr (Equiv.refl _)
    · rfl
  rw [hcount]

end SymPlGH.Bridge
