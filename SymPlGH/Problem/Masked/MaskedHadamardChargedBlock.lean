module

public import SymPlGH.Problem.Masked.MaskedDoubleHadamardForm
public import SymPlGH.Core.DoubleHadamardPairedStars

/-!
# The charged kernel in the two Hadamard factors

All contractions use the original matrix. The exact row gauge
cancels in each balanced star. Reindexing the literal mask
then gives the charged block of the factored presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} {S : Finset I} {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C)

private theorem starCorrelation_chart (hadamard : H.IsHadamard) (i k j a : I) :
    balancedCorrelation H i k j a =
      balancedStarCorrelation (doubleHadamardTable F.rowFactor F.columnFactor)
        (C.column i) (C.column k) (C.column j) (C.column a) := by
  let G := doubleHadamardTable F.rowFactor F.columnFactor
  let u (x : I) := H x C.anchor.val
  unfold balancedCorrelation balancedStarCorrelation
  rw [← Fintype.card_congr C.row]
  apply congrArg ((Fintype.card I : ℂ)⁻¹ * ·)
  apply Fintype.sum_equiv C.row
  intro x
  have entry (c : I) : H x c = u x * G (C.row x) (C.column c) := F.exactValue x c
  have unit : u x * star (u x) = 1 := Unitary.mul_star_self_of_mem (hadamard.apply_mem x C.anchor.val)
  simp only [entry i,entry k,entry j,entry a,star_mul]
  calc
    _ = (u x * star (u x))^2 *
        (G (C.row x) (C.column i) * G (C.row x) (C.column k) *
          star (G (C.row x) (C.column j)) * star (G (C.row x) (C.column a))) := by ring
    _ = _ := by rw [unit,one_pow,one_mul]

private def maskCoordinate : S ≃ S where
  toFun k := (C.column k.val).2
  invFun s := ⟨C.column.symm (C.referenceClass,s), (C.maskClass _).mp (by rw [C.column.apply_symm_apply])⟩
  left_inv k := by
    apply Subtype.ext
    have h := (C.maskClass k.val).mpr k.property
    change C.column.symm (C.referenceClass,(C.column k.val).2) = k.val
    rw [← h,Prod.eta,Equiv.symm_apply_apply]
  right_inv s := by
    change (C.column (C.column.symm (C.referenceClass,s))).2 = s
    rw [Equiv.apply_symm_apply]

/-- The balanced Gram kernel on the original colour coordinates
is the factored charged block, constant in the two code fibres. -/
theorem maskedCorrelation_eq_chargedBlock (hadamard : H.IsHadamard) (a b i j : I) :
    maskedCorrelation H S a b i j =
      doubleHadamardChargedBlock F.rowFactor F.columnFactor
        (C.column i).1 (C.column j).1 (C.column a) (C.column b) := by
  let G := doubleHadamardTable F.rowFactor F.columnFactor
  let B := balancedStarClassMatrix G C.referenceClass (C.column i) (C.column j)
  have gram : maskedCorrelation H S a b i j = (B * Bᴴ) (C.column a) (C.column b) := by
    simp only [maskedCorrelation,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      B,balancedStarClassMatrix]
    apply Fintype.sum_equiv (maskCoordinate (C := C))
    intro k
    have coordinate : C.column k.val = (C.referenceClass,maskCoordinate (C := C) k) :=
      Prod.ext ((C.maskClass k.val).mpr k.property) rfl
    rw [F.starCorrelation_chart hadamard i k.val j a,F.starCorrelation_chart hadamard i k.val j b,
      coordinate]
  rw [gram]
  exact congrFun (congrFun
    (balancedStarClassMatrix_gram_eq_chargedBlock F.rowFactor F.columnFactor F.columnHadamard
      C.referenceClass F.anchor (C.column i) (C.column j)) (C.column a)) (C.column b)

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
