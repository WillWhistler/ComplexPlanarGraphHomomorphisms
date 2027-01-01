module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTrace
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedTrace

/-!
# The native wire trace on matrix units

On each original visit, the two left ports read the row and
column of that visit's matrix unit. Their exact pairing gives the
ordered numbered trace, with one normalization for each cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.TwoSorted
open scoped BigOperators

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (leaf : R.PortCurrent)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))

private theorem cast_matrixRowPort {n : ℕ} (j : Fin n) :
    Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (j,(0 : Fin 2))) = matrixRowPort j := by
  apply Fin.ext
  simp only [Fin.val_cast,finProdFinEquiv_apply_val,matrixRowPort,Fin.val_zero,zero_add]

private theorem cast_matrixColumnPort {n : ℕ} (j : Fin n) :
    Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (j,(1 : Fin 2))) = matrixColumnPort j := by
  apply Fin.ext
  simp only [Fin.val_cast,finProdFinEquiv_apply_val,matrixColumnPort,Fin.val_one]
  exact Nat.add_comm _ _

/-- This is the numbered matrix-unit table used by the old face
value comparison at the same visit addresses. -/
theorem table_nativeFaceWireTrace_matrixUnits (scale : P.field.K)
    (read : ∀ x y : Fin l,
      cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))
    (basis : Domain d ≃ Fin l × Fin l) (n : ℕ) (pins : Fin n → Domain d) :
    let row := Prod.fst ∘ basis ∘ pins
    let column := Prod.snd ∘ basis ∘ pins
    (nativeFaceWireTrace cap leaf compensated n).table Fin.elim0
      (Sum.inl ∘ (faceMatrixPins row column ∘ Fin.cast (Nat.mul_comm n 2))) =
      scale^n * numberedFaceTrace basis pins := by
  intro row column
  rw [table_nativeFaceWireTrace cap leaf compensated scale read]
  simp only [numberedFaceTrace,Function.comp_apply,cast_matrixRowPort,cast_matrixColumnPort,
    faceMatrixPins_row,faceMatrixPins_column]
  rfl

end SymPlGH.Record
