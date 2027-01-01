module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftWordTable
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Actual positive and negative words in an odd-prime cube

A positive corner repeats an original placement. The negative word
repeats this placement at the complementary exponent. A zero entry
stays zero, while the negative grade and value follow in the same
palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical ComplexConjugate

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Repetition keeps literal base marks and multiplies their exact
natural degree sum. -/
theorem rightWordGrade_repeat (R : ResiduePalette P) (word : List (Fin P.rightFields.length)) (k : ℕ) :
    ((repeatMarkWord word k).map R.right_grade).sum = k * (word.map R.right_grade).sum := by
  induction k with
  | zero => simp [repeatMarkWord]
  | succ k ih =>
    rw [show repeatMarkWord word (k+1) = word ++ repeatMarkWord word k by
      simp [repeatMarkWord,List.replicate_succ],List.map_append,List.sum_append,ih,Nat.succ_mul,Nat.add_comm]

/-- Repeating the positive word `period - 1` times gives its literal
conjugate at the negative shore grade. -/
theorem rightWord_conjugateRepeat (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (period : ℕ) (wide : 2 ≤ period) (divides : R.rightOrder ∣ period)
    (roots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ period = 1)
    (word : List (Fin P.rightFields.length)) :
    let neg := repeatMarkWord word (period-1)
    (((neg.map R.right_grade).sum + (word.map R.right_grade).sum) ≡ 0 [MOD R.rightOrder]) ∧
      ∀ y, embed (gradedProductTable P.rightFields neg y) = conj (embed (gradedProductTable P.rightFields word y)) := by
  dsimp only
  constructor
  · rw [rightWordGrade_repeat,← Nat.succ_mul]
    change ((period-1)+1) * (word.map R.right_grade).sum ≡ 0 [MOD R.rightOrder]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ period),Nat.modEq_zero_iff_dvd]
    exact divides.trans (dvd_mul_right _ _)
  · intro y
    rw [gradedProductTable_repeatMarkWord,Pi.pow_apply,map_pow]
    rcases gradedProductTable_rootOrZero P.rightFields period roots word y with zero | live
    · rw [zero,map_zero,zero_pow (by omega),map_zero]
    · symm
      exact finiteOrderPhase_conjugate_eq_power _ period (by omega) (by rw [← map_pow,live,map_one])

/-- The actual positive and negative placements match the two signed
physical gauge powers of the derivative cube. -/
theorem poweredSignedWords_read (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (period : ℕ) (wide : 2 ≤ period) (divides : R.rightOrder ∣ period)
    (roots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ period = 1)
    (gauge : Fin r → ℂ) (gaugeRoot : ∀ y, gauge y ^ period = 1)
    (word : List (Fin P.rightFields.length)) (power degree : ℕ)
    (legal : (word.map R.right_grade).sum ≡ degree [MOD R.rightOrder]) :
    let pos := repeatMarkWord word power
    let neg := repeatMarkWord pos (period-1)
    let stamp := power * degree
    ((pos.map R.right_grade).sum ≡ stamp [MOD R.rightOrder]) ∧
    ((neg.map R.right_grade).sum + stamp ≡ 0 [MOD R.rightOrder]) ∧
      ∀ y,
        embed (gradedProductTable P.rightFields pos y) * gauge y ^ stamp =
          (embed (gradedProductTable P.rightFields word y) * gauge y ^ degree)^power ∧
        embed (gradedProductTable P.rightFields neg y) * (gauge y ^ stamp)⁻¹ =
          conj ((embed (gradedProductTable P.rightFields word y) * gauge y ^ degree)^power) := by
  dsimp only
  let pos := repeatMarkWord word power
  let stamp := power * degree
  have posGrade : (pos.map R.right_grade).sum ≡ stamp [MOD R.rightOrder] := by
    rw [rightWordGrade_repeat]
    exact legal.mul_left power
  obtain ⟨negative, conjugate⟩ := rightWord_conjugateRepeat R embed period wide divides roots pos
  refine ⟨posGrade,?_,fun y => ?_⟩
  · exact ((Nat.ModEq.refl _).add posGrade.symm).trans negative
  have positiveRead : embed (gradedProductTable P.rightFields pos y) * gauge y ^ stamp =
      (embed (gradedProductTable P.rightFields word y) * gauge y ^ degree)^power := by
    dsimp only [stamp]
    rw [gradedProductTable_repeatMarkWord,Pi.pow_apply,map_pow,mul_pow,← pow_mul,Nat.mul_comm power degree]
  refine ⟨positiveRead,?_⟩
  rw [conjugate y,← positiveRead,map_mul]
  exact congrArg (conj (embed (gradedProductTable P.rightFields pos y)) * ·)
    (Complex.inv_eq_conj (by simp [norm_pow,Complex.norm_eq_one_of_pow_eq_one (gaugeRoot y) (by omega : period ≠ 0)]))

end SymPlGH.TwoSorted.DerivativeCube.Tied
