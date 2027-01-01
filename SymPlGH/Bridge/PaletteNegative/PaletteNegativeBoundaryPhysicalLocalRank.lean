module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginDepthCard
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginLocalIndex

/-!
# Physical order rank inside one fixed gadget

The generic CSP writer chooses an arbitrary fixed `Fintype.equivFin`
numbering of its constraints. The physical insertion trace instead
retains the actual gadget vertex order. We use the increasing finite
order equivalence to name the latter; their composition is a fixed
local row permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Count of elements before one point in a finite linear order,
expressed as the index of the increasing enumeration. -/
theorem finiteLinearOrder_earlier_card
    (Y : Type*) [LinearOrder Y] [Fintype Y]
    (y : Y) :
    Fintype.card {z : Y // z < y} =
      ((Fintype.orderIsoFinOfCardEq Y rfl).symm y).val := by
  let order := Fintype.orderIsoFinOfCardEq Y rfl
  let toFin : {z : Y // z < y} ≃
      {i : Fin (Fintype.card Y) // i < order.symm y} :=
    order.symm.toEquiv.subtypeEquiv (by
      intro z
      exact (order.symm.lt_iff_lt).symm)
  let truncate : {i : Fin (Fintype.card Y) //
      i < order.symm y} ≃ Fin (order.symm y).val := {
    toFun := fun i => ⟨i.1.val, i.2⟩
    invFun := fun i =>
      ⟨⟨i.val, lt_trans i.isLt (order.symm y).isLt⟩, i.isLt⟩
    left_inv := by intro i; apply Subtype.ext; apply Fin.ext; rfl
    right_inv := by intro i; apply Fin.ext; rfl }
  calc
    Fintype.card {z : Y // z < y} =
        Fintype.card (Fin (order.symm y).val) :=
      Fintype.card_congr (toFin.trans truncate)
    _ = (order.symm y).val := by simp

/-- The actual fixed gadget's right-vertex order gives a canonical
physical local index, independently of the generic writer's chosen
constraint enumeration. -/
noncomputable def PaletteFormalBoundary.physicalRightOrderSlot
    {F : Type} [Field F] {d n : ℕ}
    {palette : SymPlGH.Statement.Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) :
    diagram.toOpenCSPWitness.Constraint ≃
      Fin (Fintype.card diagram.toOpenCSPWitness.Constraint) := by
  letI : LinearOrder diagram.toOpenCSPWitness.Constraint := by
    change LinearOrder {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}
    infer_instance
  exact (Fintype.orderIsoFinOfCardEq
    diagram.toOpenCSPWitness.Constraint rfl).symm.toEquiv

/-- The fixed permutation from physical local order to the actual
generic writer's right-slot order. This permutation is independent
of source size and source occurrence. -/
noncomputable def PaletteFormalBoundary.physicalToWriterRightSlot
    {F : Type} [Field F] {d n : ℕ}
    {palette : SymPlGH.Statement.Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) :
    Equiv.Perm
      (Fin (Fintype.card diagram.toOpenCSPWitness.Constraint)) :=
  (diagram.physicalRightOrderSlot).symm.trans
    (Fintype.equivFin diagram.toOpenCSPWitness.Constraint)

/-- The target writer applies exactly the fixed local right-vertex
permutation after the occurrence-major block offset. -/
theorem PaletteFormalBoundary.openCSPRightSlot_val_physical
    {F : Type} [Field F] {d n : ℕ}
    {palette : SymPlGH.Statement.Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (right : diagram.toOpenCSPWitness.Constraint) :
    (diagram.openCSPRightSlot source occ right).val =
      occ.val * Fintype.card diagram.toOpenCSPWitness.Constraint +
        (diagram.physicalToWriterRightSlot
          (diagram.physicalRightOrderSlot right)).val := by
  rw [diagram.openCSPRightSlot_val source occ right]
  simp only [PaletteFormalBoundary.physicalToWriterRightSlot,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The complete fixed right-row permutation leaves the ordinary
prefix in place and applies the same physical-to-writer permutation
within each exceptional occurrence. Its table depends only on the
fixed actual gadget and the two block counts. -/
noncomputable def PaletteFormalBoundary.physicalToWriterRightRows
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (ordinaryCount occurrenceCount : ℕ) :
    Equiv.Perm (Fin (ordinaryCount + occurrenceCount *
      Fintype.card diagram.toOpenCSPWitness.Constraint)) := by
  let generated : Equiv.Perm
      (Fin (occurrenceCount *
        Fintype.card diagram.toOpenCSPWitness.Constraint)) :=
    finProdFinEquiv.symm |>.trans
      (Equiv.prodCongr (Equiv.refl _)
        diagram.physicalToWriterRightSlot) |>.trans
          finProdFinEquiv
  exact finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr (Equiv.refl _) generated) |>.trans
      finSumFinEquiv

/-- The complete permutation fixes every ordinary row address. -/
theorem PaletteFormalBoundary.physicalToWriterRightRows_ordinary
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (ordinaryCount occurrenceCount : ℕ)
    (index : Fin ordinaryCount) :
    diagram.physicalToWriterRightRows ordinaryCount occurrenceCount
        (Fin.castAdd _ index) = Fin.castAdd _ index := by
  simp [PaletteFormalBoundary.physicalToWriterRightRows,
    Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_left]

/-- On a generated row, the complete permutation changes only the
fixed local slot; the occurrence ordinal and ordinary prefix remain
literal. -/
theorem PaletteFormalBoundary.physicalToWriterRightRows_generated
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (ordinaryCount occurrenceCount : ℕ)
    (occ : Fin occurrenceCount)
    (localSlot : Fin (Fintype.card
      diagram.toOpenCSPWitness.Constraint)) :
    diagram.physicalToWriterRightRows ordinaryCount occurrenceCount
        (Fin.natAdd ordinaryCount (finProdFinEquiv (occ, localSlot))) =
      Fin.natAdd ordinaryCount
        (finProdFinEquiv
          (occ, diagram.physicalToWriterRightSlot localSlot)) := by
  simp [PaletteFormalBoundary.physicalToWriterRightRows,
    Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_apply_right]

/-- The fiber over one occurrence has exactly the requested number
of witness constraints, even when the ambient roster uses another
physical enumeration. -/
theorem card_fixed_fiber_filter_of_equiv
    {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (roster : X ≃ Fin n × Y) (ordinal : Fin n)
    (predicate : Y → Prop) [DecidablePred predicate] :
    Fintype.card {x : X //
      (roster x).1 = ordinal ∧ predicate (roster x).2} =
        Fintype.card {y : Y // predicate y} := by
  let selected :
      {x : X // (roster x).1 = ordinal ∧
        predicate (roster x).2} ≃
      {y : Y // predicate y} := {
    toFun := fun x => ⟨(roster x.1).2, x.2.2⟩
    invFun := fun y =>
      ⟨roster.symm (ordinal, y.1), by simp [y.2]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply roster.injective
      simpa only [Equiv.apply_symm_apply] using
        (Prod.ext x.2.1.symm rfl :
          (ordinal, (roster x.1).2) = roster x.1)
    right_inv := by
      intro y
      apply Subtype.ext
      simp }
  exact Fintype.card_congr selected

/-- Within one actual selected gadget, the physical earlier-vertex
count is the increasing-order slot of its witness constraint. -/
theorem actualOriginConstraint_sameDepth_localRank
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let roster := actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host
    Fintype.card {prior :
        {prior : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          prior.sourceLabel.1 = true} //
      prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex} =
      (actual.physicalRightOrderSlot (roster origin).2).val := by
  dsimp only
  letI : LinearOrder actual.toOpenCSPWitness.Constraint := by
    change LinearOrder {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = true}
    infer_instance
  let roster := actualOriginConstraintProdEquiv Q table actual
    scalar hscalar htable host
  have hproperties (prior :
      {prior : PhysicalInsertedOrigin Q []
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) host //
        prior.sourceLabel.1 = true}) :
      (prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex) ↔
      ((roster prior).1 = (roster origin).1 ∧
        (roster prior).2 < (roster origin).2) := by
    have hdepthPrior := actualOriginConstraintProdEquiv_fst
      Q table actual scalar hscalar htable host prior
    have hdepthOrigin := actualOriginConstraintProdEquiv_fst
      Q table actual scalar hscalar htable host origin
    have hlocalPrior := actualOriginConstraintProdEquiv_localVertexIndex
      Q table actual scalar hscalar htable host prior
    have hlocalOrigin := actualOriginConstraintProdEquiv_localVertexIndex
      Q table actual scalar hscalar htable host origin
    have hdepth : (roster prior).1 = (roster origin).1 ↔
        prior.1.depth = origin.1.depth := by
      rw [Fin.ext_iff, hdepthPrior, hdepthOrigin]
    have hlocal : (roster prior).2 < (roster origin).2 ↔
        prior.1.localVertexIndex < origin.1.localVertexIndex := by
      change ((roster prior).2.1).val < ((roster origin).2.1).val ↔ _
      rw [hlocalPrior, hlocalOrigin]
    exact (and_congr hdepth hlocal).symm
  let repack :
      {prior :
          {prior : PhysicalInsertedOrigin Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable) host //
            prior.sourceLabel.1 = true} //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} ≃
      {prior :
          {prior : PhysicalInsertedOrigin Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable) host //
            prior.sourceLabel.1 = true} //
        (roster prior).1 = (roster origin).1 ∧
          (roster prior).2 < (roster origin).2} :=
    (Equiv.refl _).subtypeEquiv hproperties
  calc
    Fintype.card {prior :
        {prior : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          prior.sourceLabel.1 = true} //
      prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex} =
        Fintype.card {prior :
          {prior : PhysicalInsertedOrigin Q []
              [caiFuActualTernarySignature table]
              (caiFuActualTernaryPhysicalFamily
                Q table actual scalar hscalar htable) host //
            prior.sourceLabel.1 = true} //
          (roster prior).1 = (roster origin).1 ∧
            (roster prior).2 < (roster origin).2} :=
      Fintype.card_congr repack
    _ = Fintype.card {right : actual.toOpenCSPWitness.Constraint //
          right < (roster origin).2} :=
      card_fixed_fiber_filter_of_equiv roster (roster origin).1
        (fun right => right < (roster origin).2)
    _ = (actual.physicalRightOrderSlot (roster origin).2).val := by
      exact finiteLinearOrder_earlier_card
        actual.toOpenCSPWitness.Constraint (roster origin).2

/-- The final physical generated row has the same occurrence-major
prefix as the generic CSP writer, with a fixed physical-order local
slot. A separate fixed permutation sends that local slot to the
writer's `Fintype.equivFin` slot. -/
theorem actualCanonicalInserted_physicalRank_orderSlot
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
    let roster := actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable
      (canonicalExtendedHost Q [] [caiFuActualTernarySignature table]
        source)
    (canonicalFinalRightRowEquiv Q
      [caiFuActualTernarySignature table] source family
        (.inr origin)).val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      origin.1.depth *
        Fintype.card actual.toOpenCSPWitness.Constraint +
      (actual.physicalRightOrderSlot (roster origin).2).val := by
  dsimp only
  rw [actualCanonicalInserted_physicalRank]
  have hlocal := actualOriginConstraint_sameDepth_localRank
    Q table actual scalar hscalar htable
    (canonicalExtendedHost Q [] [caiFuActualTernarySignature table]
      source) origin
  rw [hlocal]

end SymPlGH.Bridge
