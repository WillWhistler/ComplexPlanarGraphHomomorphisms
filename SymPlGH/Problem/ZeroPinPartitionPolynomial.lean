module

public import SymPlGH.Core.PolynomialPowerPrefix
public import SymPlGH.Problem.CSP

/-!
# A univariate partition polynomial from zero Fourier pins

Each original leg is cut at the constraint end. Its connecting edge
has Hadamard weights `(1,u)` with the same parameter on every leg.
At one this restores the original instance. At zero the independent
port colours read the constant Fourier coefficient of each constraint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Problem.CSP Polynomial
open scoped BigOperators Classical Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- The exact Boolean zero-field kernel with Fourier weights `(1,u)`. -/
def zeroPinKernel (u : K) : Matrix (Fin 2) (Fin 2) K :=
  fun x y => if x = y then (1+u)/2 else (1-u)/2

omit [CharZero K] in
/-- The zero pin kernel at zero is one half. -/
@[simp] theorem zeroPinKernel_zero (x y : Fin 2) : zeroPinKernel (0 : K) x y = 2⁻¹ := by
  simp [zeroPinKernel, one_div]

/-- The zero-pin kernel at 1 is the identity matrix. -/
@[simp] theorem zeroPinKernel_one (x y : Fin 2) : zeroPinKernel (1 : K) x y = if x = y then 1 else 0 := by
  simp [zeroPinKernel]

/-- The kernel with a formal argument in the polynomial ring. -/
def zeroPinKernelPolynomial (x y : Fin 2) : Polynomial K :=
  if x = y then C (2⁻¹) * (1+X) else C (2⁻¹) * (1-X)

omit [CharZero K] in
/-- The zero pin kernel polynomial at `(x, y)` evaluated at `u` is the zero pin kernel at `u`. -/
theorem zeroPinKernelPolynomial_eval (u : K) (x y : Fin 2) :
    (zeroPinKernelPolynomial (K := K) x y).eval u = zeroPinKernel u x y := by
  by_cases same : x = y <;> simp [zeroPinKernelPolynomial, zeroPinKernel, same,div_eq_mul_inv,mul_comm]

omit [CharZero K] in
private theorem zeroPinKernelPolynomial_degree (x y : Fin 2) :
    (zeroPinKernelPolynomial (K := K) x y).natDegree ≤ 1 := by
  unfold zeroPinKernelPolynomial
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) (by simp))
  · rw [sub_eq_add_neg]
    exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) (by simp))

/-- After the leg cuts, each gate has its own ordered port colours. -/
def zeroPinnedValue (I : WeightedInstance K 2) (u : K) : K :=
  ∑ σ : I.Variable → Fin 2, ∏ c : I.Constraint,
    ∑ bits : Fin (I.arity c) → Fin 2,
      I.signature c bits * ∏ p : Fin (I.arity c), zeroPinKernel u (σ (I.variableAt c p)) (bits p)

/-- The same expression over polynomials records the common parameter
without adjoining anything to the field of the original signature. -/
def zeroPinnedPolynomial (I : WeightedInstance K 2) : Polynomial K :=
  ∑ σ : I.Variable → Fin 2, ∏ c : I.Constraint,
    ∑ bits : Fin (I.arity c) → Fin 2,
      C (I.signature c bits) * ∏ p : Fin (I.arity c), zeroPinKernelPolynomial (σ (I.variableAt c p)) (bits p)

omit [CharZero K] in
/-- The zero-pinned polynomial of `I` evaluated at `u` is the zero-pinned value of `I` at `u`. -/
theorem zeroPinnedPolynomial_eval (I : WeightedInstance K 2) (u : K) :
    (zeroPinnedPolynomial I).eval u = zeroPinnedValue I u := by
  change evalRingHom u (zeroPinnedPolynomial I) = _
  simp only [zeroPinnedPolynomial,zeroPinnedValue,map_sum,map_prod,map_mul,coe_evalRingHom,
    eval_C,zeroPinKernelPolynomial_eval]

omit [CharZero K] in
/-- The degree bound counts the actual leg occurrences, including
repeated variables occupying different ports. -/
theorem zeroPinnedPolynomial_degree (I : WeightedInstance K 2) :
    (zeroPinnedPolynomial I).natDegree ≤ ∑ c, I.arity c := by
  unfold zeroPinnedPolynomial
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  apply natDegree_sum_le_of_forall_le
  intro bits _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun p _ => zeroPinKernelPolynomial_degree (K := K) (σ (I.variableAt c p))
    (bits p)).trans (by simp)

/-- Restoring each edge to the identity identifies the port with its
original variable. Repeated variables are allowed. -/
theorem zeroPinnedValue_one (I : WeightedInstance K 2) : zeroPinnedValue I 1 = I.partitionFunction := by
  unfold zeroPinnedValue WeightedInstance.partitionFunction WeightedInstance.assignmentWeight
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro c _
  let localWord := I.localAssignment σ c
  rw [Finset.sum_eq_single localWord]
  · have same (p : Fin (I.arity c)) : σ (I.variableAt c p) = localWord p := rfl
    simpa [same] using (show I.signature c localWord = I.signature c (I.localAssignment σ c) from rfl)
  · intro bits _ different
    obtain ⟨p, hp⟩ := Function.ne_iff.mp different
    rw [Finset.prod_eq_zero (Finset.mem_univ p)]
    · exact mul_zero _
    · have diff : σ (I.variableAt c p) ≠ bits p := hp.symm
      simp [diff]
  · simp

/-- The prescribed constant is a product of the literal zero Fourier
reads. The independent old variables contribute one factor two each. -/
def zeroPinConstant (I : WeightedInstance K 2) : K :=
  (2 : K)^Fintype.card I.Variable * ((2 : K)⁻¹)^(∑ c, I.arity c) *
    ∏ c : I.Constraint, ∑ bits : Fin (I.arity c) → Fin 2, I.signature c bits

omit [CharZero K] in
/-- The zero-pinned value at 0 is the zero-pin constant. -/
theorem zeroPinnedValue_zero (I : WeightedInstance K 2) : zeroPinnedValue I 0 = zeroPinConstant I := by
  simp only [zeroPinnedValue,zeroPinKernel_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [← Finset.sum_mul,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold zeroPinConstant
  ac_rfl

omit [CharZero K] in
/-- The constant coefficient of the zero-pinned polynomial is the zero-pin constant. -/
theorem zeroPinnedPolynomial_coeff_zero (I : WeightedInstance K 2) :
    (zeroPinnedPolynomial I).coeff 0 = zeroPinConstant I := by
  rw [coeff_zero_eq_eval_zero,zeroPinnedPolynomial_eval,zeroPinnedValue_zero]

/-- With all signature sums nonzero, the zero-pin constant is nonzero. -/
theorem zeroPinConstant_ne_zero (I : WeightedInstance K 2)
    (live : ∀ c, (∑ bits : Fin (I.arity c) → Fin 2, I.signature c bits) ≠ 0) :
    zeroPinConstant I ≠ 0 := by
  unfold zeroPinConstant
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (inv_ne_zero (by norm_num)))) (Finset.prod_ne_zero_iff.mpr fun c _ => live c)

end SymPlGH.SheetSelector
