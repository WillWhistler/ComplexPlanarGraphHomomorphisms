module

public import SymPlGH.Paper.OrderEight.Assembly
public import SymPlGH.Paper.OrderEight.PlanarValuesGraphs

/-!
# A matrix with the values of the matrix of order eight on plane multigraphs is Hadamard

Let `N` be a symmetric complex matrix with `Z_N(G) = Z_C(G)` for every plane multigraph `G`, where
`C` is the matrix of order eight. Then `N` is a symmetric Hadamard matrix of order eight with
entries in `{±1, ±i}`; this is part (a) of Lemma 46.4 of the paper.

One vertex counts the colours. Bundles of parallel edges, some carrying the conjugate entries,
give the sums `S(p, q) = ∑ N(x,y)^p conj(N(x,y))^q` of `C`, and
`∑ |N(x,y)^4 - 1|² = S(4,4) - S(0,4) - S(4,0) + S(0,0)` vanishes because it vanishes for `C`.
The cycle of length four with its edges alternately conjugate gives `∑_{a,b} |P(a,b)|² = 512`
for `P = N Nᴴ`, as for `C`; the diagonal of `P` is `8`, so `P` vanishes off the diagonal.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-- The matrix of order eight with complex entries. -/
noncomputable def orderEightComplex : Matrix (Fin 8) (Fin 8) ℂ := fun a b => toComplex (orderEight a b)

theorem orderEightComplex_pow_four (a b : Fin 8) : orderEightComplex a b ^ 4 = 1 := by
  simp only [orderEightComplex, ← map_pow, orderEight_pow_four, map_one]

theorem orderEightComplex_symm (a b : Fin 8) : orderEightComplex a b = orderEightComplex b a := by
  simp only [orderEightComplex, orderEight_symm a b]

/-- A fourth root of unity has the conjugate `z³`. -/
theorem conj_eq_pow_three {z : ℂ} (hz : z ^ 4 = 1) : starRingEnd ℂ z = z ^ 3 :=
  complexConj_eq_pow (N := 4) (by norm_num) (Or.inr hz)

theorem mul_conj_eq_one {z : ℂ} (hz : z ^ 4 = 1) : z * starRingEnd ℂ z = 1 := by
  rw [conj_eq_pow_three hz, ← pow_succ', hz]

/-- The fourth roots of unity are `±1` and `±i`. -/
theorem eq_of_pow_four_eq_one {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz - (z ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))

section Hadamard

variable {C : Type} [Fintype C]

/-- The sums `∑ M(x,y)^p conj(M(x,y))^q` of the entries. -/
noncomputable def entrySum {C : Type} [Fintype C] (M : Matrix C C ℂ) (p q : ℕ) : ℂ :=
  ∑ x, ∑ y, M x y ^ p * starRingEnd ℂ (M x y) ^ q

theorem HasPlanarValuesOf.entrySum_eq {C' : Type} [Fintype C'] {N : Matrix C C ℂ}
    {M : Matrix C' C' ℂ} (h : HasPlanarValuesOf N M) (p q : ℕ) :
    entrySum N p q = entrySum M p q := by
  have := h.conjEdgeValue_eq (bundleGraph (p + q)) (bundleGraph_isPlane _) (lastEdges p q)
  rwa [conjEdgeValue_bundleGraph, conjEdgeValue_bundleGraph] at this

theorem sum_normSq_pow_four_sub_one (M : Matrix C C ℂ) :
    ∑ x, ∑ y, starRingEnd ℂ (M x y ^ 4 - 1) * (M x y ^ 4 - 1) =
      entrySum M 4 4 - entrySum M 0 4 - entrySum M 4 0 + entrySum M 0 0 := by
  unfold entrySum
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [map_sub, map_pow, map_one]
  ring

/-- **The number of colours.** -/
theorem card_eq_eight_of_hasPlanarValuesOf {N : Matrix C C ℂ}
    (h : HasPlanarValuesOf N orderEightComplex) : Fintype.card C = 8 := by
  have := h Unit Empty pointGraph pointGraph_isPlane
  rw [partitionFunction_pointGraph, partitionFunction_pointGraph, Fintype.card_fin] at this
  exact_mod_cast this

/-- **The entries are fourth roots of unity.** -/
theorem pow_four_eq_one_of_hasPlanarValuesOf {N : Matrix C C ℂ}
    (h : HasPlanarValuesOf N orderEightComplex) (x y : C) : N x y ^ 4 = 1 := by
  have hC : ∑ x, ∑ y, starRingEnd ℂ (orderEightComplex x y ^ 4 - 1) *
      (orderEightComplex x y ^ 4 - 1) = 0 := by
    simp [orderEightComplex_pow_four]
  rw [sum_normSq_pow_four_sub_one, ← h.entrySum_eq, ← h.entrySum_eq, ← h.entrySum_eq,
    ← h.entrySum_eq, ← sum_normSq_pow_four_sub_one] at hC
  have hv := isAnisotropic_complexConj (C × C) (fun p => N p.1 p.2 ^ 4 - 1)
    (by rw [Fintype.sum_prod_type]; exact hC)
  exact sub_eq_zero.mp (congrFun hv (x, y))

/-- The product `P(a,b) = ∑_c M(a,c) conj(M(c,b))`. -/
noncomputable def conjProduct {C : Type} [Fintype C] (M : Matrix C C ℂ) (a b : C) : ℂ :=
  ∑ c, M a c * starRingEnd ℂ (M c b)

theorem HasPlanarValuesOf.sum_conjProduct_eq {C' : Type} [Fintype C'] {N : Matrix C C ℂ}
    {M : Matrix C' C' ℂ} (h : HasPlanarValuesOf N M) :
    ∑ a, ∑ b, conjProduct N a b * starRingEnd ℂ (conjProduct N a b) =
      ∑ a, ∑ b, conjProduct M a b * starRingEnd ℂ (conjProduct M a b) := by
  have := h.conjEdgeValue_eq squareGraph squareGraph_isPlane alternateEdges
  rwa [conjEdgeValue_squareGraph, conjEdgeValue_squareGraph] at this

theorem conjProduct_orderEightComplex (a b : Fin 8) :
    conjProduct orderEightComplex a b = if a = b then 8 else 0 := by
  have h : conjProduct orderEightComplex a b =
      toComplex (∑ k, orderEight a k * (orderEight b k)⁻¹) := by
    simp only [conjProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [orderEightComplex, orderEightComplex, orderEight_symm k b]
    congr 1
    rw [show orderEight b k = ipow (exponent b k) from rfl, ipow_inv, ipow_neg, toComplex_star]
    rfl
  rw [h, orderEight_orthogonal]
  split_ifs
  · exact map_ofNat toComplex 8
  · exact map_zero toComplex

/-- **The rows are orthogonal**: `N Nᴴ = 8 I`. -/
theorem mul_conjTranspose_of_hasPlanarValuesOf [DecidableEq C] {N : Matrix C C ℂ} (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) : N * N.conjTranspose = (8 : ℂ) • 1 := by
  have hcard := card_eq_eight_of_hasPlanarValuesOf h
  have hdiag : ∀ a, conjProduct N a a = 8 := by
    intro a
    simp only [conjProduct]
    rw [Finset.sum_congr rfl fun c _ => by
      rw [hN.apply a c, mul_conj_eq_one (pow_four_eq_one_of_hasPlanarValuesOf h a c)]]
    simp [hcard]
  have htotal := h.sum_conjProduct_eq
  simp only [conjProduct_orderEightComplex] at htotal
  have h512 : ∑ a, ∑ b, conjProduct N a b * starRingEnd ℂ (conjProduct N a b) = 512 := by
    rw [htotal]
    simp only [apply_ite (starRingEnd ℂ), map_ofNat, map_zero, mul_ite, ite_mul, mul_zero,
      zero_mul]
    simp
    norm_num
  have hoff : ∀ a b, a ≠ b → conjProduct N a b = 0 := by
    let v : C × C → ℂ := fun p => if p.1 = p.2 then 0 else conjProduct N p.1 p.2
    have hv : ∑ p, starRingEnd ℂ (v p) * v p = 0 := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a b, starRingEnd ℂ (v (a, b)) * v (a, b) =
          conjProduct N a b * starRingEnd ℂ (conjProduct N a b) -
            if a = b then conjProduct N a b * starRingEnd ℂ (conjProduct N a b) else 0 := by
        intro a b
        simp only [v]
        split_ifs <;> simp [mul_comm]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        hdiag, h512]
      simp only [Finset.sum_const, Finset.card_univ, hcard, map_ofNat]
      norm_num
    intro a b hab
    have := congrFun (isAnisotropic_complexConj (C × C) v hv) (a, b)
    simpa [v, hab] using this
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hP : ∑ c, N a c * N.conjTranspose c b = conjProduct N a b := by
    simp only [conjProduct, Matrix.conjTranspose_apply, hN.apply b]
    rfl
  rw [hP]
  by_cases hab : a = b
  · subst hab; simp [hdiag]
  · simp [hab, hoff a b hab]

/-- **Lemma 46.4(a)**: a symmetric complex matrix with the values of the matrix of order eight
on every plane multigraph is a symmetric Hadamard matrix of order eight with entries in
`{±1, ±i}`. -/
theorem hadamard_of_hasPlanarValuesOf_orderEight [DecidableEq C] (N : Matrix C C ℂ)
    (hN : N.IsSymm) (h : HasPlanarValuesOf N orderEightComplex) :
    Fintype.card C = 8 ∧
      (∀ x y, N x y = 1 ∨ N x y = -1 ∨ N x y = Complex.I ∨ N x y = -Complex.I) ∧
      N * N.conjTranspose = (8 : ℂ) • 1 :=
  ⟨card_eq_eight_of_hasPlanarValuesOf h,
    fun x y => eq_of_pow_four_eq_one (pow_four_eq_one_of_hasPlanarValuesOf h x y),
    mul_conjTranspose_of_hasPlanarValuesOf hN h⟩

end Hadamard

end SymPlGH.Paper.OrderEight
