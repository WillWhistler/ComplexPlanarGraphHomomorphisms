module

public import SymPlGH.Problem.CyclotomicWeightActions
public import SymPlGH.Problem.Odd.OddFieldKernelBlocks
public import SymPlGH.Problem.NormalizedKernelFieldAction

/-!
# Odd-field blocks over the combined cyclotomic field

The two coprime actions give the transpose and square support laws
of the weighted kernel. All normalized class entries remain in the
same exact field, with the combined root order as a period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- The exact conjugate of a table of two-power roots is read by
raising each entry to one less than its root order. -/
def twoPowerConjugateTable (L : Matrix I I K) (t : ℕ) : Matrix I I K :=
  fun i j => L i j ^ (2 ^ t - 1)

private theorem mul_star_eq_one_of_root {z : ℂ} {n : ℕ} (positive : 0 < n)
    (root : z ^ n = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj',
    Complex.norm_eq_one_of_pow_eq_one root positive.ne', Complex.ofReal_one, one_pow]

/-- A root of unity reads complex conjugation as its inverse power. -/
theorem complex_pow_pred_eq_star_of_root {z : ℂ} {n : ℕ} (positive : 0 < n)
    (root : z ^ n = 1) : z ^ (n - 1) = star z := by
  have live : z ≠ 0 := by
    intro h
    rw [h, zero_pow positive.ne'] at root
    exact zero_ne_one root
  apply mul_right_cancel₀ live
  rw [← pow_succ, Nat.sub_add_cancel positive, root, mul_comm (star z),
    mul_star_eq_one_of_root positive root]

omit [Fintype I] [DecidableEq I] in
/-- If every entry of `L` is a `2^t`-th root of unity, the embedded two-power conjugate table is
    the complex conjugate of the embedded table. -/
theorem twoPowerConjugateTable_embed
    (L : Matrix I I K) (e : K →+* ℂ) (t : ℕ)
    (roots : ∀ x y, L x y ^ (2 ^ t : ℕ) = 1) (x y : I) :
    e (twoPowerConjugateTable L t x y) = star (e (L x y)) := by
  unfold twoPowerConjugateTable
  rw [map_pow]
  apply complex_pow_pred_eq_star_of_root (pow_pos (by omega) _)
  rw [← map_pow, roots, map_one]

omit [Fintype I] [DecidableEq I] in
/-- If all entries are `2^t`-th roots of unity, so are all entries of the two-power conjugate
    table. -/
theorem twoPowerConjugateTable_root
    (L : Matrix I I K) (t : ℕ)
    (roots : ∀ x y, L x y ^ (2 ^ t : ℕ) = 1) (x y : I) :
    twoPowerConjugateTable L t x y ^ (2 ^ t : ℕ) = 1 := by
  unfold twoPowerConjugateTable
  rw [← pow_mul, Nat.mul_comm, pow_mul, roots, one_pow]

private theorem twoPowerPositive_of_nonconstant
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (t : ℕ)
    (roots : ∀ x y, W x y ^ (2 ^ t : ℕ) = 1) {x y : I} (different : x ≠ y) :
    0 < t := by
  let _ : Nonempty I := ⟨x⟩
  by_contra! impossible
  have zero : t = 0 := Nat.eq_zero_of_le_zero impossible
  have ones (x y : I) : W x y = 1 := by simpa only [zero, pow_zero, pow_one] using roots x y
  have h := congrFun (congrFun hadamard.mul_conjTranspose x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ones, star_one, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ite_eq_right different, mul_zero] at h
  have cardNe : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact cardNe h

/-- A nonconstant odd-prime weight on a two-primary Hadamard
matrix gives complete equal even classes and normalized
unit-diagonal Hadamard blocks in the combined cyclotomic field. -/
theorem oddCyclotomicWeightedKernel_columnBlocks
    [NumberField K] (e : K →+* ℂ) (t p : ℕ) [IsCyclotomicExtension {2 ^ t * p} ℚ K]
    (prime : p.Prime) (odd : Odd p)
    (L : Matrix I I K) (roots : ∀ x y, L x y ^ (2 ^ t : ℕ) = 1)
    (v : I → K) (vRoots : ∀ x, v x ^ p = 1) (nonconstant : ∃ x y, v x ≠ v y)
    (hadamard : Matrix.IsHadamard (fun x y => e (L x y) : Matrix I I ℂ))
    (ratio : let B := fieldWeightedHadamardKernel L (twoPowerConjugateTable L t) v
      ∀ i j k l, B i j ≠ 0 → B k l ≠ 0 → IsOfFinOrder (B i j / B k l))
    (fourCycleRatio :
      let W : Matrix I I ℂ := fun x y => e (L x y)
      let S := matrixSquaredModulus (weightedHadamardKernel W (fun x => e (v x)))
      ∀ i j k l, (S * S) i j ≠ 0 → (S * S) k l ≠ 0 →
        IsOfFinOrder ((S * S) i j / (S * S) k l)) :
    let W : Matrix I I ℂ := fun x y => e (L x y)
    let w : I → ℂ := fun x => e (v x)
    let T := weightedHadamardKernel W w
    ∃ k : ℕ, 0 < k ∧ Even k ∧ (∑ x, w x) ≠ 0 ∧
      (∀ i, (matrixRowSupport T i).card = k) ∧
      (∀ i j, T i j ≠ 0 ↔ matrixRowSupport T i = matrixRowSupport T j) ∧
      ∀ i, (normalizedWeightedKernelClass W w (matrixRowSupport T i)).IsHadamard ∧
        (∀ x : matrixRowSupport T i, normalizedWeightedKernelClass W w (matrixRowSupport T i) x x = 1) ∧
        ∀ x y : matrixRowSupport T i,
          normalizedWeightedKernelClass W w (matrixRowSupport T i) x y ^ (2 ^ t * p : ℕ) = 1 := by
  intro W w T
  obtain ⟨x₀, y₀, difference⟩ := nonconstant
  let _ : Nonempty I := ⟨x₀⟩
  have complexDifference : w x₀ ≠ w y₀ := fun h => difference (e.injective h)
  have complexRoot (x y : I) : W x y ^ (2 ^ t : ℕ) = 1 := by
    change e (L x y) ^ (2 ^ t : ℕ) = 1
    rw [← map_pow, roots, map_one]
  have tPos : 0 < t := twoPowerPositive_of_nonconstant W hadamard t complexRoot
    (fun h : x₀ = y₀ => difference (congrArg v h))
  have evenOrder : Even (2 ^ t * p : ℕ) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero tPos.ne'
    exact ⟨2 ^ t' * p, by rw [pow_succ]; ring⟩
  have wRoot (x : I) : w x ^ p = 1 := by
    change e (v x) ^ p = 1
    rw [← map_pow, vRoots, map_one]
  have wUnit (x : I) : w x * star (w x) = 1 := mul_star_eq_one_of_root prime.pos (wRoot x)
  let R := twoPowerConjugateTable L t
  let B := fieldWeightedHadamardKernel L R v
  have readB (i j : I) : e (B i j) = T i j :=
    fieldWeightedHadamardKernel_embed L R e W (fun _ _ => rfl)
      (twoPowerConjugateTable_embed L e t roots) v i j
  have nonzero (i j : I) : T i j ≠ 0 ↔ B i j ≠ 0 := by
    rw [← readB, map_ne_zero]
  have copTwo : (2 : ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  have co : (2 ^ t : ℕ).Coprime p := copTwo.pow_left t
  obtain ⟨σ₂, fix₂, action₂⟩ := exists_cyclotomic_weight_action K (2 ^ t) p 2
    (pow_pos Nat.zero_lt_two _) prime.pos co copTwo
  obtain ⟨σₙ, fixₙ, actionₙ⟩ := exists_cyclotomic_weight_action K (2 ^ t) p (p - 1)
    (pow_pos Nat.zero_lt_two _) prime.pos co
    ((Nat.coprime_self_sub_left prime.one_le).mpr (Nat.coprime_one_left p))
  have squareRead (x : I) : e (σ₂ (v x)) = w x ^ 2 := by
    rw [action₂ (v x) (vRoots x), map_pow]
  have conjRead (x : I) : e (σₙ (v x)) = star (w x) := by
    rw [actionₙ (v x) (vRoots x), map_pow]
    exact complex_pow_pred_eq_star_of_root prime.pos (wRoot x)
  have symmetric : ∀ i j, T i j ≠ 0 ↔ T j i ≠ 0 :=
    weightedHadamardKernel_symmetricSupport_of_fieldAction L R e W (fun _ _ => rfl)
      (twoPowerConjugateTable_embed L e t roots) σₙ.toRingHom
      (fun x y => fixₙ _ (roots x y)) (fun x y => fixₙ _ (twoPowerConjugateTable_root L t roots x y))
      v conjRead
  have squareSupport : ∀ i j, (T * T) i j ≠ 0 ↔ T i j ≠ 0 :=
    weightedHadamardKernel_squareSupport_of_fieldAction L R e W hadamard (fun _ _ => rfl)
      (twoPowerConjugateTable_embed L e t roots) σ₂.toRingHom
      (fun x y => fix₂ _ (roots x y)) (fun x y => fix₂ _ (twoPowerConjugateTable_root L t roots x y))
      v squareRead
  have ratioC (i j k l : I) (a : T i j ≠ 0) (b : T k l ≠ 0) :
      IsOfFinOrder (T i j / T k l) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    obtain ⟨m, mPos, h⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (ratio i j k l ((nonzero i j).mp a) ((nonzero k l).mp b))
    refine ⟨m, mPos, ?_⟩
    rw [← readB, ← readB, ← map_div₀, ← map_pow, h, map_one]
  obtain ⟨k, kPos, even, sumLive, sizes, support, normal⟩ :=
    weightedHadamardKernel_columnBlocks W hadamard t complexRoot w wUnit
      ⟨x₀, y₀, complexDifference⟩ symmetric squareSupport ratioC fourCycleRatio
  refine ⟨k, kPos, even, sumLive, sizes, support, fun i => ⟨(normal i).1, (normal i).2, ?_⟩⟩
  intro x y
  have xClass := (support i x.val).mp ((mem_matrixRowSupport T i x.val).mp x.property)
  have yClass := (support i y.val).mp ((mem_matrixRowSupport T i y.val).mp y.property)
  have liveness : T x.val y.val ≠ 0 := (support _ _).mpr (xClass.symm.trans yClass)
  have diagLive : T x.val x.val ≠ 0 := (support _ _).mpr rfl
  have root := pow_eq_one_of_evenCyclotomic
    (Nat.mul_pos (pow_pos Nat.zero_lt_two _) prime.pos) evenOrder
    (ratio x.val y.val x.val x.val ((nonzero _ _).mp liveness) ((nonzero _ _).mp diagLive))
  change (T x.val y.val / ∑ z, w z) ^ (2 ^ t * p : ℕ) = 1
  rw [← weightedHadamardKernel_diagonal W hadamard w x.val]
  change (T x.val y.val / T x.val x.val) ^ (2 ^ t * p : ℕ) = 1
  rw [← readB, ← readB, ← map_div₀, ← map_pow, root, map_one]

end SymPlGH.TwoSorted
