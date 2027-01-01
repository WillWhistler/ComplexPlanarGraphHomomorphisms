module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftLocalRank
public import Mathlib.Data.List.Permutation
public import Mathlib.Tactic
/-!
# Fixed local left-variable order of the generic OpenCSP writer

Physical gadget left vertices use increasing gadget vertex order, then
free circles are appended. The generic writer uses an arbitrary but
fixed finite enumeration of the sum of those two internal-variable
types. Their difference is one fixed local permutation independent
of the input instance and occurrence count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d n : ℕ}
  {palette : Palette F d}
  (diagram : PaletteFormalBoundary palette
    (fun _ : Fin n => false))

/-- Physical order of left gadget vertices followed by its isolated
free circles. -/
noncomputable def PaletteFormalBoundary.physicalInternalOrderSlot :
    diagram.toOpenCSPWitness.Internal ≃
      Fin (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} +
        diagram.gadget.shape.circles) := by
  change diagram.cspInternal ≃ Fin
    (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false} +
      diagram.gadget.shape.circles)
  exact (Equiv.sumCongr diagram.physicalLeftOrderSlot
    (Equiv.refl _)).trans finSumFinEquiv

/-- The original physical left vertex occupies its local increasing
slot before the circle block. -/
theorem PaletteFormalBoundary.physicalInternalOrderSlot_left
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false}) :
    diagram.physicalInternalOrderSlot (Sum.inl left) =
      Fin.castAdd diagram.gadget.shape.circles
        (diagram.physicalLeftOrderSlot left) := by
  change finSumFinEquiv (Sum.inl
    (diagram.physicalLeftOrderSlot left)) = _
  exact finSumFinEquiv_apply_left _

/-- Fixed permutation from physical block order to the actual
enumeration used by the generic OpenCSP writer. -/
noncomputable def PaletteFormalBoundary.physicalToWriterInternalSlot :
    Equiv.Perm
      (Fin (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} +
        diagram.gadget.shape.circles)) := by
  let order := diagram.physicalInternalOrderSlot
  let hcard : Fintype.card diagram.toOpenCSPWitness.Internal =
      Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} +
        diagram.gadget.shape.circles :=
    by simpa using Fintype.card_congr order
  exact order.symm.trans
    ((Fintype.equivFin diagram.toOpenCSPWitness.Internal).trans
      (Fin.castOrderIso hcard).toEquiv)

/-- The fixed permutation sends an actual left vertex's physical
slot to the numeric writer's exact internal-variable slot. -/
theorem PaletteFormalBoundary.physicalToWriterInternalSlot_left_val
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false}) :
    (diagram.physicalToWriterInternalSlot
      (Fin.castAdd diagram.gadget.shape.circles
        (diagram.physicalLeftOrderSlot left))).val =
      ((Fintype.equivFin diagram.toOpenCSPWitness.Internal)
        (Sum.inl left)).val := by
  simp only [PaletteFormalBoundary.physicalToWriterInternalSlot,
    Equiv.trans_apply]
  rw [← diagram.physicalInternalOrderSlot_left left]
  exact congrArg (fun internal : diagram.toOpenCSPWitness.Internal =>
    ((Fintype.equivFin diagram.toOpenCSPWitness.Internal) internal).val)
      ((diagram.physicalInternalOrderSlot).symm_apply_apply (Sum.inl left))

/-- The generic numeric variable writer uses exactly the fixed local
permutation for a physical gadget left vertex. -/
theorem PaletteFormalBoundary.openCSP_internalLeftSlot_val
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false}) :
    (openCSPSubstitutionVariable source
      diagram.toOpenCSPWitness occ
      (Sum.inr (Sum.inl left))).val =
      source.val.variableCount +
        occ.val * Fintype.card diagram.toOpenCSPWitness.Internal +
          (diagram.physicalToWriterInternalSlot
            (Fin.castAdd diagram.gadget.shape.circles
              (diagram.physicalLeftOrderSlot left))).val := by
  change (Fin.natAdd source.val.variableCount
    (finProdFinEquiv
      (occ, (Fintype.equivFin
        diagram.toOpenCSPWitness.Internal) (Sum.inl left)))).val = _
  simp only [Fin.val_natAdd, finProdFinEquiv_apply_val]
  rw [diagram.physicalToWriterInternalSlot_left_val left]
  simp only [Nat.mul_comm]
  omega

/-- The fixed writer permutation on already interleaved left rows:
original source variables stay in place, and the same local
permutation is applied in every copied gadget block. -/
noncomputable def PaletteFormalBoundary.physicalToWriterLeftRows
    (baseCount occurrenceCount : ℕ) :
    Equiv.Perm
      (Fin (baseCount + occurrenceCount *
        (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false} +
          diagram.gadget.shape.circles))) := by
  let generated : Equiv.Perm
      (Fin (occurrenceCount *
        (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false} +
          diagram.gadget.shape.circles))) :=
    finProdFinEquiv.symm |>.trans
      (Equiv.prodCongr (Equiv.refl _)
        diagram.physicalToWriterInternalSlot) |>.trans
          finProdFinEquiv
  exact finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr (Equiv.refl _) generated) |>.trans
      finSumFinEquiv

/-- Every original variable address is fixed by the complete
left-row writer permutation. -/
theorem PaletteFormalBoundary.physicalToWriterLeftRows_base
    (baseCount occurrenceCount : ℕ) (index : Fin baseCount) :
    diagram.physicalToWriterLeftRows baseCount occurrenceCount
        (Fin.castAdd _ index) = Fin.castAdd _ index := by
  simp [PaletteFormalBoundary.physicalToWriterLeftRows,
    Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_left]

/-- On a copied internal-variable block, the complete permutation
changes only the fixed local slot and retains the occurrence index. -/
theorem PaletteFormalBoundary.physicalToWriterLeftRows_generated
    (baseCount occurrenceCount : ℕ)
    (occ : Fin occurrenceCount)
    (localSlot : Fin
      (Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} +
        diagram.gadget.shape.circles)) :
    diagram.physicalToWriterLeftRows baseCount occurrenceCount
        (Fin.natAdd baseCount (finProdFinEquiv (occ, localSlot))) =
      Fin.natAdd baseCount
        (finProdFinEquiv
          (occ, diagram.physicalToWriterInternalSlot localSlot)) := by
  simp [PaletteFormalBoundary.physicalToWriterLeftRows,
    Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_apply_right]

end SymPlGH.Bridge
