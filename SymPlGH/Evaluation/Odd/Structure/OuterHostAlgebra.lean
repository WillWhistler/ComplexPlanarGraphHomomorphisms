module

public import SymPlGH.Evaluation.Odd.Structure.OuterTransit
public import SymPlGH.Evaluation.Odd.Fine.NaturalLetter
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# The product of the S-host in the chart `G_L` (Lemma 15.16)

Lemma 15.16 (composition reads, in the chart `G_L`, as `a^(1/2) m` with
`m := (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)` and unit `η ⊗ η`; the product naturality of `T` on both strands and the sums
of the `P_λ` and of the `Q_y` give its unit flips).

The transition `T` of `OuterTransit` has both unit flips (`transitS_unitFine`, `transitS_unitOuter`)
and the product naturality on both strands in the forms of the opened algebra, so the product
`hostMul = (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)` with the unit of ones is a special dagger Frobenius
algebra on `D_L ⊗ A_R` (`hostMul_specialDaggerFrobenius`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Positions
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The unit flip of `T` on the fine strand**: the unit of `D_L` passes `A_R`. -/
theorem transitS_unitFine :
    MatrixPassNatural unitCarrierPassage (transitS C F hadamard) (onesCol S) := by
  rw [matrixPassNatural_unitPoint_iff]
  intro a
  ext y' y
  have h := (sFlat C F hadamard).transit_unit_left (C.column y') (C.column y) a
  simp only [onesCol, of_apply, one_smul, Matrix.sum_apply, Matrix.one_apply, passageBlock,
    transitS_apply]
  rw [h]
  simp only [C.column.injective.eq_iff]

/-- **The unit flip of `T` on the outer strand**: the unit of `A_R` passes `D_L` through the
inverse passage. -/
theorem transitS_unitOuter :
    MatrixPassNatural unitCarrierPassage (transitS C F hadamard)ᴴ (onesCol I) := by
  set T := transitS C F hadamard
  let X : Matrix (S × I) S ℂ := Matrix.of fun p t => if p.1 = t then 1 else 0
  let Yv : Matrix (I × S) S ℂ := Matrix.of fun p t => if p.2 = t then 1 else 0
  have hTX : T * X = Yv := by
    ext ⟨z, κ⟩ t
    have h := (sFlat C F hadamard).transit_unit_right (C.column z) κ t
    rw [← C.column.sum_comp] at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single t (fun b _ hb => Finset.sum_eq_zero fun y _ => by
        simp [X, hb]) (by simp)]
    simp only [X, Yv, of_apply, ite_true, mul_one]
    rw [← h]
    rfl
  have hTY : Tᴴ * Yv = X := by
    rw [← hTX, ← Matrix.mul_assoc, transitS_isometry, Matrix.one_mul]
  rw [matrixPassNatural_unitPoint_iff]
  intro a
  ext κ' κ
  have e := congrFun (congrFun hTY (κ', a)) κ
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Yv, X, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  simp only [onesCol, of_apply, one_smul, Matrix.sum_apply, Matrix.one_apply, passageBlock]
  rw [← e]

/-- The product naturality of `T` on the fine strand in the coproduct form of the opened algebra. -/
theorem transitS_natFine :
    MatrixPassNatural (transitS C F hadamard)
      (successiveCablePassage (transitS C F hadamard) (transitS C F hadamard))
      ((coordinateCopy (C := S))ᴴ)ᴴ := by
  have PN := (matrixPassNatural_copyProduct_iff (transitS C F hadamard)).mpr
    (transitS_mul_fine C F hadamard)
  have hc := successiveCablePassage_unitary _ _ (transitS_isometry C F hadamard)
    (transitS_coisometry C F hadamard) (transitS_isometry C F hadamard)
    (transitS_coisometry C F hadamard)
  exact PN.adjoint hc.2 (transitS_isometry C F hadamard)

/-- The product naturality of `T` on the outer strand in the coproduct form of the opened
algebra. -/
theorem transitS_natOuter :
    MatrixPassNatural (transitS C F hadamard)ᴴ
      (successiveCablePassage (transitS C F hadamard)ᴴ (transitS C F hadamard)ᴴ)
      ((coordinateCopy (C := I))ᴴ)ᴴ := by
  have h := congrArg conjTranspose (transitS_mul_outer C F hadamard)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
  rw [successiveCarrierPassage] at h
  unfold MatrixPassNatural
  simp only [conjTranspose_conjTranspose] at h ⊢
  exact h.symm

/-- **The product of the S-host in the chart `G_L`**: `(μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`. -/
def hostMul : Matrix (S × I) ((S × I) × (S × I)) ℂ :=
  Structure.openedMul (coordinateCopy (C := S))ᴴ (transitS C F hadamard)ᴴ (coordinateCopy (C := I))ᴴ

/-- **The S-host is a special dagger Frobenius algebra** with the unit of ones. -/
theorem hostMul_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (hostMul C F hadamard) (onesCol (S × I)) 1 := by
  rw [onesCol_eq_columnTensor]
  exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ coordinateCopy_specialDaggerFrobenius
    coordinateCopy_specialDaggerFrobenius (transitS_isometry C F hadamard)
    (transitS_coisometry C F hadamard) (transitS_natFine C F hadamard)
    (transitS_natOuter C F hadamard) (transitS_unitFine C F hadamard)
    (transitS_unitOuter C F hadamard)

end SymPlGH.Evaluation.Odd
