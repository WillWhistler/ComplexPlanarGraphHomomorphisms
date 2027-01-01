module

public import SymPlGH.Problem.Masked.MaskedReferenceFourCycle
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport

/-!
# Fine class projectors in the original charged mask

The source transports a fine class to one normalized line of the
reference Hadamard block on the mask. The same columns give a
unitary basis of that mask, with its original coordinate order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

local notation "D" => Fin (Fintype.card (Fin q) / S.card)
local notation "A" => F.columnFactor C.referenceClass

namespace MaskedHadamardClassNumbering

/-- The normalized source on the occupied right mask. -/
def maskedSource (C : MaskedHadamardClassNumbering H S) : Matrix (Fin q) S ℂ :=
  (MaskedDoubleHadamardForm.normalizedSource H).submatrix id (fun s => C.column.symm (C.referenceClass,s))

/-- Compression of the unphased left fine class to the original right mask. -/
def fineSourceCorner (C : MaskedHadamardClassNumbering H S) (l : S) : Matrix S S ℂ :=
  C.maskedSourceᴴ * Matrix.diagonal (fun x => if (C.row x).2 = l then (1 : ℂ) else 0) * C.maskedSource

end MaskedHadamardClassNumbering

namespace MaskedDoubleHadamardForm

/-- The reference block in the original charged mask coordinates,
with one column for each fine class. -/
def referenceSourceBasis : Matrix S S ℂ :=
  hadamardClassScale S • Aᴴ

/-- The reference source basis is unitary. -/
theorem referenceSourceBasis_unitary :
    F.referenceSourceBasisᴴ * F.referenceSourceBasis = 1 ∧
      F.referenceSourceBasis * F.referenceSourceBasisᴴ = 1 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  have live : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have iso : F.referenceSourceBasisᴴ * F.referenceSourceBasis = 1 := by
    rw [referenceSourceBasis,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
      hadamardClassScale_adjoint,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      hadamardClassScale_mul_self,(F.columnHadamard C.referenceClass).mul_conjTranspose,smul_smul,
      inv_mul_cancel₀ live,one_smul]
  exact ⟨iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp iso⟩

private theorem maskedSource_entry (x : Fin q) (s : S) :
    C.maskedSource x s = hadamardClassScale (Fin q) * (H x C.anchor.val * A (C.row x).2 s) := by
  change hadamardClassScale (Fin q) * H x (C.column.symm (C.referenceClass,s)) = _
  rw [F.exactValue,C.column.apply_symm_apply,F.anchor,one_mul]

/-- The transported fine projector is the literal projection on
one column of the reference block's orthonormal basis. -/
theorem fineSourceCorner_eq_line (hadamard : Matrix.IsHadamard H) (l : S) :
    let v := F.referenceSourceBasis.submatrix id (fun _ : Unit => l)
    C.fineSourceCorner l = v * vᴴ := by
  intro v
  let β := hadamardClassScale (Fin q)
  let α := hadamardClassScale S
  let _ : Nonempty D := ⟨C.referenceClass⟩
  have size : (Fintype.card (Fin q) : ℂ) = (Fintype.card D : ℂ) * (Fintype.card S : ℂ) := by
    exact_mod_cast ((Fintype.card_congr C.row).trans (Fintype.card_prod D S))
  have live : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have amount : (Fintype.card D : ℂ) * (β * β) = α * α := by
    dsimp only [β,α]
    rw [hadamardClassScale_mul_self,hadamardClassScale_mul_self,size,_root_.mul_inv_rev,mul_left_comm,
      mul_inv_cancel₀ live,mul_one]
  ext a b
  have weight (x : Fin q) : star (C.maskedSource x a) * C.maskedSource x b =
      (β * β) * (star (A (C.row x).2 a) * A (C.row x).2 b) := by
    rw [F.maskedSource_entry,F.maskedSource_entry]
    simp only [star_mul,hadamardClassScale_adjoint]
    calc
      _ = (star (H x C.anchor.val) * H x C.anchor.val) *
          ((β*β) * (star (A (C.row x).2 a) * A (C.row x).2 b)) := by ring
      _ = _ := by rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem _ _),one_mul]
  have total : C.fineSourceCorner l a b =
      ∑ x : Fin q, if (C.row x).2 = l then (β*β) * (star (A l a) * A l b) else 0 := by
    unfold MaskedHadamardClassNumbering.fineSourceCorner
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    by_cases h : (C.row x).2 = l
    · simpa only [h,ite_true,mul_one] using weight x
    · simp [h]
  rw [total]
  have reindex :
      (∑ x : Fin q, if (C.row x).2 = l then (β*β) * (star (A l a) * A l b) else 0) =
        (Fintype.card D : ℂ) * ((β*β) * (star (A l a) * A l b)) := by
    calc
      _ = ∑ x : D × S, if x.2 = l then (β*β) * (star (A l a) * A l b) else 0 :=
        Fintype.sum_equiv C.row _ _ (fun _ => rfl)
      _ = _ := by simp [Fintype.sum_prod_type,nsmul_eq_mul]
  rw [reindex,← mul_assoc,amount,Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]
  change α * α * (star (A l a) * A l b) = (α * star (A l a)) * star (α * star (A l b))
  simp only [star_mul,star_star,α,hadamardClassScale_adjoint]
  ring

end MaskedDoubleHadamardForm
end SymPlGH.TwoSorted
