module

public import SymPlGH.Paper.Section15StepsLiftsCarryScaled
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Section 15.11, Lemma 15.48 ((10d)): a passage on a range from its columns and its rows (Lemma 13.4)

A map `K : D ⊗ Z → Z ⊗ D` that is a partial isometry from `D ⊗ Π` onto `Π ⊗ D` (`Π` an orthogonal projection),
whose blocks along each column are orthogonal idempotents (it respects the coproduct of `D`) and whose rows sum to
`Π` (it carries `𝟙` across), is a passage on the range of `Π`: its columns sum to `Π` as well. Compressed by an
isometry onto the range of `Π` it is a unitary that respects the coproduct, hence the product of `D`, and carries
`𝟙` across; so its blocks are a magic array.

* `passageBlock_mul_kron_one`, `passageBlock_kron_one_mul`: the blocks of `K (1 ⊗ Π)` and `(Π ⊗ 1) K`.
* `passageOnRange_of_columns`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]

theorem passageBlock_mul_kron_one (K : Matrix (Z × D) (D × Z) ℂ) (P : Matrix Z Z ℂ) (a x : D) :
    passageBlock (K * ((1 : Matrix D D ℂ) ⊗ₖ P)) a x = passageBlock K a x * P := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem passageBlock_kron_one_mul (K : Matrix (Z × D) (D × Z) ℂ) (P : Matrix Z Z ℂ) (a x : D) :
    passageBlock ((P ⊗ₖ (1 : Matrix D D ℂ)) * K) a x = P * passageBlock K a x := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **Lemma 13.4 on a range**: a partial isometry from `D ⊗ Π` onto `Π ⊗ D` whose columns are orthogonal
idempotents and whose rows sum to `Π` is a passage on the range of `Π`. -/
theorem passageOnRange_of_columns (P : Matrix Z Z ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) (K : Matrix (Z × D) (D × Z) ℂ)
    (h1 : Kᴴ * K = (1 : Matrix D D ℂ) ⊗ₖ P) (h2 : K * Kᴴ = P ⊗ₖ (1 : Matrix D D ℂ))
    (hr : K * ((1 : Matrix D D ℂ) ⊗ₖ P) = K) (hl : (P ⊗ₖ (1 : Matrix D D ℂ)) * K = K)
    (hcol : ∀ x a c, passageBlock K a x * passageBlock K c x = if a = c then passageBlock K a x else 0)
    (hrow : ∀ a, ∑ x, passageBlock K a x = P) : PassageOnRange P K := by
  obtain ⟨hJ, hJJ⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hPh hPP
  set J := SymPlGH.Decision.Spaces.Pair.isoMat P
  have hBP : ∀ a x, passageBlock K a x * P = passageBlock K a x := fun a x => by
    rw [← passageBlock_mul_kron_one, hr]
  have hPB : ∀ a x, P * passageBlock K a x = passageBlock K a x := fun a x => by
    rw [← passageBlock_kron_one_mul, hl]
  set c₀ := (1 : ℂ) • ((Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * K * ((1 : Matrix D D ℂ) ⊗ₖ Jᴴᴴ)) with hc₀
  have blk : ∀ a x, passageBlock c₀ a x = Jᴴ * passageBlock K a x * J := fun a x => by
    rw [hc₀, passageBlock_scaled_carry, one_smul, conjTranspose_conjTranspose]
  have hc₀' : c₀ = (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * K * ((1 : Matrix D D ℂ) ⊗ₖ J) := by
    rw [hc₀, one_smul, conjTranspose_conjTranspose]
  have e1 : c₀ᴴ * c₀ = ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) * (Kᴴ * (((J * Jᴴ) ⊗ₖ (1 : Matrix D D ℂ)) * K)) *
      ((1 : Matrix D D ℂ) ⊗ₖ J) := by
    rw [show (J * Jᴴ) ⊗ₖ (1 : Matrix D D ℂ) = (J ⊗ₖ (1 : Matrix D D ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    simp only [hc₀', conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have e2 : c₀ * c₀ᴴ = (Jᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((K * ((1 : Matrix D D ℂ) ⊗ₖ (J * Jᴴ))) * Kᴴ) *
      (J ⊗ₖ (1 : Matrix D D ℂ)) := by
    rw [show (1 : Matrix D D ℂ) ⊗ₖ (J * Jᴴ) = ((1 : Matrix D D ℂ) ⊗ₖ J) * ((1 : Matrix D D ℂ) ⊗ₖ Jᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    simp only [hc₀', conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hJPJ : Jᴴ * P * J = 1 := by
    calc Jᴴ * P * J = Jᴴ * (J * Jᴴ) * J := by rw [hJJ]
      _ = 1 := by rw [← Matrix.mul_assoc, hJ, Matrix.one_mul, hJ]
  have iso : c₀ᴴ * c₀ = 1 := by
    rw [e1, hJJ, hl, h1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      hJPJ, Matrix.one_kronecker_one]
  have coiso : c₀ * c₀ᴴ = 1 := by
    rw [e2, hJJ, hr, h2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      hJPJ, Matrix.one_kronecker_one]
  have col₀ : ∀ x a c, passageBlock c₀ a x * passageBlock c₀ c x = if a = c then passageBlock c₀ a x else 0 := by
    intro x a c
    rw [blk, blk, show Jᴴ * passageBlock K a x * J * (Jᴴ * passageBlock K c x * J) =
        Jᴴ * (passageBlock K a x * (J * Jᴴ)) * passageBlock K c x * J by simp only [Matrix.mul_assoc], hJJ, hBP,
      show Jᴴ * passageBlock K a x * passageBlock K c x * J = Jᴴ * (passageBlock K a x * passageBlock K c x) * J by
        simp only [Matrix.mul_assoc], hcol x a c]
    split_ifs <;> simp
  have row₀ : ∀ a, ∑ x, passageBlock c₀ a x = 1 := by
    intro a
    simp only [blk]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hrow, hJPJ]
  -- the coproduct, hence the product, of `D` is respected
  have cop : MatrixPassNatural c₀ (successiveCablePassage c₀ c₀) (coordinateCopy (C := D)) := by
    rw [matrixPassNatural_iff_block]
    rintro ⟨v₁, v₂⟩ u
    simp only [coordinateCopy, Fintype.sum_prod_type, Prod.mk.injEq, ite_smul, one_smul, zero_smul,
      passageBlock_successiveCablePassage]
    simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [col₀ u v₁ v₂]
    by_cases h : v₁ = v₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have ⟨siso, scoiso⟩ := successiveCablePassage_unitary c₀ c₀ iso coiso iso coiso
  have copy : MatrixPassNatural (successiveCablePassage c₀ c₀) c₀ (coordinateCopy (C := D))ᴴ := by
    unfold MatrixPassNatural at cop ⊢
    have k := congrArg conjTranspose cop
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one] at k
    calc c₀ * ((coordinateCopy (C := D))ᴴ ⊗ₖ (1 : Matrix (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) ℂ))
        = c₀ * (((coordinateCopy (C := D))ᴴ ⊗ₖ (1 : Matrix (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) ℂ)) * (successiveCablePassage c₀ c₀)ᴴ) *
            successiveCablePassage c₀ c₀ := by
          simp only [Matrix.mul_assoc, siso, Matrix.mul_one]
      _ = (c₀ * c₀ᴴ) * ((1 : Matrix (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) ℂ) ⊗ₖ (coordinateCopy (C := D))ᴴ) * successiveCablePassage c₀ c₀ := by
          rw [k]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [coiso, Matrix.one_mul]
  have mag := checkerboardBlockProjections_of_copyNatural c₀ iso coiso copy row₀
  refine ⟨h1, h2, fun a b => ⟨hBP a b, hPB a b⟩, hcol, hrow, fun x => ?_⟩
  have e : ∀ a, passageBlock K a x = J * passageBlock c₀ a x * Jᴴ := fun a => by
    rw [blk, show J * (Jᴴ * passageBlock K a x * J) * Jᴴ = (J * Jᴴ) * passageBlock K a x * (J * Jᴴ) by
      simp only [Matrix.mul_assoc], hJJ, hPB, hBP]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, mag.columnSum, Matrix.mul_one, hJJ]

end SymPlGH.Paper.Section15Steps
