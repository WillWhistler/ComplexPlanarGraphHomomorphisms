module

public import SymPlGH.Core.HadamardClassReaderBasis
public import SymPlGH.Problem.Masked.MaskedHadamardClassRefinement

/-!
# The class bank in original Hadamard coordinates

Transporting an outer column class to the row shore gives one line
in each fine row class. The vectors keep the original row gauge.
Every diagonal which is constant on the fine row classes commutes
with the entire transported bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} {C : MaskedHadamardClassNumbering H S}
  (F : MaskedDoubleHadamardForm C)

local notation "BSize" => Fin (Fintype.card I / S.card)

/-- The coordinate projection onto one outer column class. -/
def columnClassProjector (j : BSize) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if (C.column i).1 = j then 1 else 0

/-- The same projection on the row shore under the normalized source. -/
def transportedColumnClass (j : BSize) : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (H * columnClassProjector (C := C) j * Hᴴ)

theorem card_original_eq (C : MaskedHadamardClassNumbering H S) :
    Fintype.card I = Fintype.card BSize * Fintype.card S := by
  exact (Fintype.card_congr C.column).trans (Fintype.card_prod _ _)


include F

/-- A sum over one column class is the corresponding character pairing
in the row factor, with the full row gauges retained. -/
theorem columnClass_gram (a b : I) (j : BSize) :
    (∑ k : S, H a (C.column.symm (j,k)) * star (H b (C.column.symm (j,k)))) =
      if (C.row a).2 = (C.row b).2 then
        (S.card : ℂ) *
          (H a C.anchor.val * F.rowFactor (C.row a).2 (C.row a).1 j *
            star (H b C.anchor.val * F.rowFactor (C.row b).2 (C.row b).1 j))
      else 0 := by
  let z := H a C.anchor.val * F.rowFactor (C.row a).2 (C.row a).1 j *
    star (H b C.anchor.val * F.rowFactor (C.row b).2 (C.row b).1 j)
  have coeff (k : S) :
      H a (C.column.symm (j,k)) * star (H b (C.column.symm (j,k))) =
        z * (F.columnFactor j (C.row a).2 k * star (F.columnFactor j (C.row b).2 k)) := by
    rw [F.exactValue a (C.column.symm (j,k)),F.exactValue b (C.column.symm (j,k)),C.column.apply_symm_apply]
    simp only [star_mul,z]
    ring
  simp_rw [coeff]
  rw [← Finset.mul_sum]
  change z * (F.columnFactor j * (F.columnFactor j)ᴴ) (C.row a).2 (C.row b).2 = _
  rw [(F.columnHadamard j).mul_conjTranspose,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fintype.card_coe]
  split <;> simp [z,mul_comm]
theorem transportedColumnClass_entry (a b : I) (j : BSize) :
    transportedColumnClass (C := C) j a b =
      if (C.row a).2 = (C.row b).2 then
        (Fintype.card BSize : ℂ)⁻¹ *
          (H a C.anchor.val * F.rowFactor (C.row a).2 (C.row a).1 j *
            star (H b C.anchor.val * F.rowFactor (C.row b).2 (C.row b).1 j))
      else 0 := by
  have select :
      (H * columnClassProjector (C := C) j * Hᴴ) a b =
        ∑ k : S, H a (C.column.symm (j,k)) * star (H b (C.column.symm (j,k))) := by
    rw [Matrix.mul_apply]
    simp only [columnClassProjector,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp C.column.symm,Fintype.sum_prod_type,Finset.sum_eq_single j]
    · simp
    · intro d _ off
      simp [off]
    · simp
  have bLive : (S.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩).ne'
  have degree : (Fintype.card I : ℂ) = (Fintype.card BSize : ℂ) * (S.card : ℂ) := by
    simpa only [Nat.cast_mul,Fintype.card_coe] using
      congrArg (fun n : ℕ => (n : ℂ)) (card_original_eq C)
  have scale : (Fintype.card I : ℂ)⁻¹ * (S.card : ℂ) = (Fintype.card BSize : ℂ)⁻¹ := by
    calc
      _ = (Fintype.card BSize : ℂ)⁻¹ * ((S.card : ℂ)⁻¹ * (S.card : ℂ)) := by
        rw [degree,_root_.mul_inv_rev]
        ring
      _ = _ := by rw [inv_mul_cancel₀ bLive,mul_one]
  rw [transportedColumnClass,Matrix.smul_apply,smul_eq_mul,select,F.columnClass_gram]
  split
  · rw [← mul_assoc,scale]
  · rw [mul_zero]

/-- Every diagonal which is constant on a fine row class
commutes with the transported outer projections. -/
theorem transportedColumnClass_commutes_diagonal (g : I → ℂ)
    (constant : ∀ a b, (C.row a).2 = (C.row b).2 → g a = g b)
    (j : BSize) :
    Matrix.diagonal g * transportedColumnClass (C := C) j =
      transportedColumnClass (C := C) j * Matrix.diagonal g := by
  ext a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,F.transportedColumnClass_entry]
  split
  · rename_i same
    rw [constant a b same,mul_comm]
  · rw [mul_zero,zero_mul]


/-- In the reference column class the normalized row factor is one.
The raw masked Gram therefore reads the fine row class and its two
original phases. -/
theorem referenceMask_gram (a b : I) :
    (∑ j ∈ S, H a j * star (H b j)) =
      if (C.row a).2 = (C.row b).2 then
        (S.card : ℂ) * (H a C.anchor.val * star (H b C.anchor.val))
      else 0 := by
  let e : S ≃ S :=
    { toFun := fun j => (C.column j.val).2
      invFun := fun k => ⟨C.column.symm (C.referenceClass,k),
        (C.maskClass _).mp (by rw [C.column.apply_symm_apply])⟩
      left_inv := fun j => by
        apply Subtype.ext
        apply C.column.injective
        rw [C.column.apply_symm_apply]
        exact Prod.ext ((C.maskClass j.val).mpr j.property).symm rfl
      right_inv := fun k => by simp }
  have enumerate : (∑ j ∈ S, H a j * star (H b j)) =
      ∑ k : S, H a (C.column.symm (C.referenceClass,k)) * star (H b (C.column.symm (C.referenceClass,k))) := by
    rw [← Finset.sum_attach]
    exact Fintype.sum_equiv e _ _ (fun j => by
      have pin : C.column.symm (C.referenceClass,e j) = j.val := congrArg Subtype.val (e.left_inv j)
      rw [pin])
  rw [enumerate,F.columnClass_gram]
  simp only [F.anchor,mul_one]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
