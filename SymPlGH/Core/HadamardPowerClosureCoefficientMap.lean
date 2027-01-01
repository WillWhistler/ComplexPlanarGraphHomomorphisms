module

public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import SymPlGH.Core.MonoidCharacterClassTransfer

/-!
# Coefficient maps on the closure of Hadamard powers

Evaluating a polynomial along the positive powers groups its
monomials by their multiplicative base. A coefficient endomorphism
preserves equality of each group's bases and the zero base, so
the transformed table satisfies every vanishing relation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {I K : Type} [Fintype I] [Field K]

/-- Applying a ring endomorphism to a tuple stays in the positive Hadamard power closure. -/
theorem coefficientMap_mem_positiveHadamardPowerClosure
    (A : I → K) (f : K →+* K) :
    (fun i => f (A i)) ∈ polynomialClosure (positiveHadamardPowers A) := by
  intro P vanishes
  let base (m : P.support) : K := ∏ i, A i ^ m.val i
  let char (m : P.support) : Multiplicative ℕ →* K :=
    { toFun := fun n => base m ^ (Multiplicative.toAdd n)
      map_one' := pow_zero _
      map_mul' := by
        intro a b
        change base m ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
        rw [pow_add] }
  let coefficient (m : P.support) := P.coeff m.val * base m
  let recovered (m : P.support) := f (base m) / base m
  have same (m n : P.support) (eq : char m = char n) : recovered m = recovered n := by
    have read := DFunLike.congr_fun eq (Multiplicative.ofAdd (1 : ℕ))
    change base m ^ (1 : ℕ) = base n ^ (1 : ℕ) at read
    simp only [pow_one] at read
    simp only [recovered, read]
  have zero (n : Multiplicative ℕ) : (∑ m : P.support, coefficient m * char m n) = 0 := by
    let k := Multiplicative.toAdd n
    let x (i : I) := A i ^ (k+1)
    have hx := vanishes x ⟨k,rfl⟩
    rw [MvPolynomial.eval_eq', ← P.support.sum_coe_sort] at hx
    calc
      _ = ∑ m : P.support, P.coeff m.val * ∏ i, x i ^ m.val i := by
        apply Finset.sum_congr rfl
        intro m _
        change (P.coeff m.val * base m) * base m ^ k =
          P.coeff m.val * ∏ i, (A i ^ (k+1)) ^ m.val i
        rw [mul_assoc, ← pow_succ', ← Finset.prod_pow]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 0 := hx
  have result := Problem.CaiChen.characterSum_zero_of_class_constant_values
    char coefficient recovered same zero
  rw [MvPolynomial.eval_eq', ← P.support.sum_coe_sort]
  rw [← result]
  apply Finset.sum_congr rfl
  intro m _
  have mapped : (∏ i, f (A i) ^ m.val i) = f (base m) := by
    simp only [base, map_prod, map_pow]
  rw [mapped]
  by_cases live : base m = 0
  · simp [coefficient, recovered, live]
  · simp only [coefficient, recovered, mul_assoc]
    rw [mul_comm (base m), div_mul_cancel₀ _ live]

end SymPlGH
