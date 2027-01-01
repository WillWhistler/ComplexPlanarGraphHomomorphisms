module

public import SymPlGH.Problem.TriangleZigzagValue
public import SymPlGH.Problem.SignedBundlePowers
public import SymPlGH.Problem.Odd.OddStarHadamard

/-!
# Exact normalization of the triangle-zigzag columns

Divide the three actual column tables by the common block order.
The middle phase is the universal star of the entrywise square.
The other phases conjugate the original star at permuted arguments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q q}

/-- The physical column table divided by the common shore size. -/
def normalizedColumnTable (P : Presentation q q) (period : ℕ) (i : Fin 3) (a b c : Fin q) : P.field.K :=
  (q : P.field.K)⁻¹ * columnTable P period i a b c

/-- The column table is `q` times the normalized column table. -/
theorem columnTable_eq_order_mul_normalized (embed : P.field.K →+* ℂ) (period : ℕ) (i : Fin 3) (a b c : Fin q) :
    columnTable P period i a b c = (q : P.field.K) * normalizedColumnTable P period i a b c := by
  have orderLive : (q : P.field.K) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr a.isLt.pos.ne'
  rw [normalizedColumnTable, mul_inv_cancel_left₀ orderLive]

private theorem embed_normalizedColumnTable_signed (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin q) (Fin q) ℂ) (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (torsion : ∀ i j, H i j ^ period = 1)
    (i : Fin 3) (a b c : Fin q) :
    embed (normalizedColumnTable P period i a b c) = (q : ℂ)⁻¹ *
      ∑ j, ∏ k : Fin 3, H (![a, b, c] k) j ^ triangleZigzagArms i k := by
  simp only [normalizedColumnTable, columnTable, map_mul, map_inv₀, map_natCast, map_sum, map_prod, map_pow,
    entry, triangleZigzagCopies, pow_residue_eq_zpow _ period positive (torsion _ _)]

/-- The first phase reads the conjugated star with the successor as hub. -/
theorem embed_normalizedColumnTable_zero (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin q) (Fin q) ℂ) (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) :
    embed (normalizedColumnTable P period 0 a b c) = conj (universalStar H a c b) := by
  have inv (i j : Fin q) : (H i j)⁻¹ = conj (H i j) :=
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne')
  rw [embed_normalizedColumnTable_signed embed H entry period positive torsion]
  simp only [universalStar, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_pow, starRingEnd_self_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_three]
  change H a j ^ (1 : ℤ) * H b j ^ (1 : ℤ) * H c j ^ (-2 : ℤ) = _
  rw [zpow_one, zpow_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, ← inv_pow, inv]
  ring

/-- The double middle phase is the star of the entrywise square. -/
theorem embed_normalizedColumnTable_one (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin q) (Fin q) ℂ) (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) :
    embed (normalizedColumnTable P period 1 a b c) = universalStar (Matrix.of fun i j => H i j ^ 2) a b c := by
  have inv (i j : Fin q) : (H i j)⁻¹ = conj (H i j) :=
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne')
  rw [embed_normalizedColumnTable_signed embed H entry period positive torsion, universalStar]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_three]
  change H a j ^ (-2 : ℤ) * H b j ^ (4 : ℤ) * H c j ^ (-2 : ℤ) =
    conj (H a j ^ 2) * (H b j ^ 2) ^ 2 * conj (H c j ^ 2)
  simp only [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
    zpow_neg, zpow_natCast, ← inv_pow, inv, map_pow]
  ring

/-- The last phase reads the conjugated star with the predecessor as hub. -/
theorem embed_normalizedColumnTable_two (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin q) (Fin q) ℂ) (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) :
    embed (normalizedColumnTable P period 2 a b c) = conj (universalStar H b a c) := by
  have inv (i j : Fin q) : (H i j)⁻¹ = conj (H i j) :=
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne')
  rw [embed_normalizedColumnTable_signed embed H entry period positive torsion]
  simp only [universalStar, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_pow, starRingEnd_self_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_three]
  change H a j ^ (-2 : ℤ) * H b j ^ (1 : ℤ) * H c j ^ (1 : ℤ) = _
  rw [zpow_one, zpow_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, ← inv_pow, inv]
  ring

/-- All phases fix the third colour at the equal-row input. -/
theorem normalizedColumnTable_same_first_middle (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin q) (Fin q) ℂ) (entry : ∀ i j, embed (P.block i j) = H i j)
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) (i : Fin 3) (a c : Fin q) :
    normalizedColumnTable P period i a a c = if c = a then 1 else 0 := by
  apply embed.injective
  have equalRows : universalStar H a a c = if c = a then 1 else 0 := universalStar_same_first_middle H hadamard a c
  have equalOuter : universalStar H a c a = if c = a then 1 else 0 :=
    universalStar_same_outer H hadamard period odd torsion a c
  have square := hadamard_entrywisePower_of_coprime H hadamard a.isLt.pos period 2 odd.pos odd.coprime_two_left torsion
  fin_cases i
  · change embed (normalizedColumnTable P period 0 a a c) = _
    rw [embed_normalizedColumnTable_zero embed H entry period odd.pos torsion, equalOuter]
    by_cases eq : c = a <;> simp [eq]
  · change embed (normalizedColumnTable P period 1 a a c) = _
    rw [embed_normalizedColumnTable_one embed H entry period odd.pos torsion, universalStar_same_first_middle _ square]
    by_cases eq : c = a <;> simp [eq]
  · change embed (normalizedColumnTable P period 2 a a c) = _
    rw [embed_normalizedColumnTable_two embed H entry period odd.pos torsion, equalRows]
    by_cases eq : c = a <;> simp [eq]

end SymPlGH.TwoSorted.TriangleZigzag
