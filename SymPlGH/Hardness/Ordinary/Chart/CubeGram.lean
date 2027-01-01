module

public import SymPlGH.Hardness.Ordinary.Chart.CubeCoef
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Gram test on the cube

See Lemma 35.6. With `B = T^{∘k} ∘ G` and the
Ising product `T = ⊗_c W(ρ_c)`, the entries of `B B^*` are

  `M_k(x, x') = Σ_y ∏_c ρ_c^{k([x_c ≠ y_c] + [x'_c ≠ y_c])} G(x, y) conj G(x', y)`

(`testGram`). Two facts about them decide the test:

* **exact zeros**: the weight does not depend on the coordinates where `x`
  and `x'` differ, so `M_k(x, x') = 0` for every `k` when the Walsh
  coefficients of `G(x, ·) conj G(x', ·)` vanish at every `v` disjoint from
  those coordinates;
* **leading order**: dividing by `∏_{x_c ≠ x'_c} ρ_c^k`, `M_k(x, x')` tends to
  `L(x, x') = Σ_{y = x off D} G(x, y) conj G(x', y)` (`lead`), so `M_k(x, x') ≠ 0`
  for all large `k` when `L(x, x') ≠ 0`.

If the nonzero entries of every `M_k` form a transitive relation (complete
support components), two leading edges `b ~ a ~ c` and an exact zero at
`(b, c)` are contradictory (`false_of_triangle`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary Filter Topology
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-- `[a ≠ b]`. -/
def nd (a b : ZMod 2) : ℕ := if a = b then 0 else 1

/-- The weight `∏_c ρ_c^{k([x_c ≠ y_c] + [x'_c ≠ y_c])}`. -/
def testWeight (ρ : Fin e → ℝ) (k : ℕ) (x x' y : Cube e) : ℂ :=
  ∏ c, ((ρ c : ℂ)) ^ (k * (nd (x c) (y c) + nd (x' c) (y c)))

/-- **The Gram entry** `(B B^*)(x, x')` of `B = T^{∘k} ∘ G` Lemma 35.6. -/
def testGram (ρ : Fin e → ℝ) (k : ℕ) (G : Matrix (Cube e) (Cube e) ℂ) (x x' : Cube e) : ℂ :=
  ∑ y, testWeight ρ k x x' y * (G x y * star (G x' y))

/-- The leading coefficient `Σ_{y = x off D} G(x, y) conj G(x', y)`. -/
def lead (G : Matrix (Cube e) (Cube e) ℂ) (x x' : Cube e) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : Cube e => ∀ c, x c = x' c → y c = x c),
    G x y * star (G x' y)

/-- For distinct bits `a, a'`, exactly one of them differs from `b`. -/
theorem nd_add_nd_of_ne {a a' : ZMod 2} (h : a ≠ a') (b : ZMod 2) : nd a b + nd a' b = 1 := by
  revert a a' b; decide

/-- The sum of two disagreement indicators is symmetric. -/
theorem nd_comm_add (a a' b : ZMod 2) : nd a b + nd a' b = nd a' b + nd a b := Nat.add_comm _ _

/-- The test weight is symmetric in its first two points. -/
theorem testWeight_comm (ρ : Fin e → ℝ) (k : ℕ) (x x' y : Cube e) :
    testWeight ρ k x' x y = testWeight ρ k x x' y := by
  unfold testWeight
  exact Finset.prod_congr rfl fun c _ => by rw [nd_comm_add]

/-- The test weight is real. -/
theorem star_testWeight (ρ : Fin e → ℝ) (k : ℕ) (x x' y : Cube e) :
    star (testWeight ρ k x x' y) = testWeight ρ k x x' y := by
  unfold testWeight
  rw [star_prod]
  exact Finset.prod_congr rfl fun c _ => by
    rw [star_pow]; congr 1; exact Complex.conj_ofReal _

/-- The test Gram matrix is conjugate symmetric. -/
theorem testGram_swap (ρ : Fin e → ℝ) (k : ℕ) (G : Matrix (Cube e) (Cube e) ℂ) (x x' : Cube e) :
    testGram ρ k G x' x = star (testGram ρ k G x x') := by
  unfold testGram
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', star_testWeight, testWeight_comm, star_mul', star_star]
  ring

/-- **Exact zero** (Lemma 35.6). -/
theorem testGram_eq_zero (ρ : Fin e → ℝ) (k : ℕ) (G : Matrix (Cube e) (Cube e) ℂ) {x x' : Cube e}
    (hg : ∀ v, (∀ c, x c ≠ x' c → v c = 0) → wcoef (fun y => G x y * star (G x' y)) v = 0) :
    testGram ρ k G x x' = 0 := by
  unfold testGram
  apply sum_mul_eq_zero (Finset.univ.filter fun c => x c ≠ x' c)
  · intro c hc y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    unfold testWeight
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [add_unitVec_apply]
    by_cases hd : d = c
    · subst hd
      rw [ite_eq_left rfl, nd_add_nd_of_ne hc, nd_add_nd_of_ne hc]
    · rw [ite_eq_right hd]
  · intro v hv
    exact hg v fun c hc => hv c (by simpa using hc)

/-- The test weight splits into a factor over the coordinates where the two points differ and one
    over those where they agree. -/
theorem testWeight_split (ρ : Fin e → ℝ) (k : ℕ) (x x' y : Cube e) :
    testWeight ρ k x x' y =
      (∏ c, if x c = x' c then (1 : ℂ) else (ρ c : ℂ) ^ k) *
        ∏ c, (if x c = x' c then (if y c = x c then (1 : ℂ) else ((ρ c : ℂ) ^ 2) ^ k) else 1) := by
  unfold testWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hx : x c = x' c
  · rw [ite_eq_left hx, ite_eq_left hx, one_mul, ← hx]
    by_cases hy : y c = x c
    · rw [ite_eq_left hy]; simp [nd, hy]
    · rw [ite_eq_right hy]
      have : nd (x c) (y c) = 1 := by simp [nd, Ne.symm hy]
      rw [this, ← pow_mul]; ring_nf
  · rw [ite_eq_right hx, ite_eq_right hx, mul_one, nd_add_nd_of_ne hx, mul_one]

/-- The limit of the agreement factor is the indicator that `y` agrees with `x` wherever `x` and
    `x'` agree. -/
theorem limit_indicator (x x' y : Cube e) :
    (∏ c, if x c = x' c then (if y c = x c then (1 : ℂ) else 0) else 1) =
      if (∀ c, x c = x' c → y c = x c) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun c _ => by
      by_cases hx : x c = x' c
      · rw [ite_eq_left hx, ite_eq_left (h c hx)]
      · rw [ite_eq_right hx]
  · push Not at h
    obtain ⟨c, hx, hy⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [ite_eq_left hx, ite_eq_right hy])

/-- **Leading order** (Lemma 35.6): a nonzero leading coefficient makes the
Gram entry nonzero for all large `k`. -/
theorem eventually_testGram_ne {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1)
    (G : Matrix (Cube e) (Cube e) ℂ) {x x' : Cube e} (hL : lead G x x' ≠ 0) :
    ∀ᶠ k in atTop, testGram ρ k G x x' ≠ 0 := by
  set g : Cube e → ℂ := fun y => G x y * star (G x' y)
  set V : ℕ → Cube e → ℂ := fun k y =>
    ∏ c, (if x c = x' c then (if y c = x c then (1 : ℂ) else ((ρ c : ℂ) ^ 2) ^ k) else 1)
  have hlim : Tendsto (fun k => ∑ y, V k y * g y) atTop (𝓝 (lead G x x')) := by
    have hsum : lead G x x' = ∑ y,
        (∏ c, if x c = x' c then (if y c = x c then (1 : ℂ) else 0) else 1) * g y := by
      unfold lead
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [limit_indicator]; split_ifs <;> simp [g]
    rw [hsum]
    refine tendsto_finsetSum _ fun y _ => Tendsto.mul ?_ tendsto_const_nhds
    refine tendsto_finsetProd _ fun c _ => ?_
    by_cases hx : x c = x' c
    · simp only [ite_eq_left hx]
      by_cases hy : y c = x c
      · simp only [ite_eq_left hy]; exact tendsto_const_nhds
      · simp only [ite_eq_right hy]
        apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h0 c)]
        nlinarith [h0 c, h1 c]
    · simp only [ite_eq_right hx]; exact tendsto_const_nhds
  filter_upwards [hlim.eventually_ne hL] with k hk
  have hP : (∏ c, if x c = x' c then (1 : ℂ) else (ρ c : ℂ) ^ k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun c _ => ?_
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h0 c).ne')
  have : testGram ρ k G x x' = (∏ c, if x c = x' c then (1 : ℂ) else (ρ c : ℂ) ^ k) *
      ∑ y, V k y * g y := by
    unfold testGram
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [testWeight_split]; simp only [V, g]; ring
  rw [this]
  exact mul_ne_zero hP hk

/-- Complete support components of every Gram matrix of the test. -/
def GramTransitive (ρ : Fin e → ℝ) (G : Matrix (Cube e) (Cube e) ℂ) : Prop :=
  ∀ k, 1 ≤ k → ∀ a b c, testGram ρ k G a b ≠ 0 → testGram ρ k G b c ≠ 0 → testGram ρ k G a c ≠ 0

/-- **The triangle**: leading edges `b ~ a ~ c` and an exact zero at `(b, c)`
contradict complete support components. -/
theorem false_of_triangle {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1)
    {G : Matrix (Cube e) (Cube e) ℂ} (htest : GramTransitive ρ G) {a b c : Cube e}
    (hab : lead G a b ≠ 0) (hac : lead G a c ≠ 0) (hbc : ∀ k, testGram ρ k G b c = 0) : False := by
  obtain ⟨k, hk1, hk2, hk3⟩ := ((eventually_ge_atTop 1).and ((eventually_testGram_ne h0 h1 G hab).and
    (eventually_testGram_ne h0 h1 G hac))).exists
  have hba : testGram ρ k G b a ≠ 0 := by
    rw [testGram_swap]; exact (star_ne_zero).mpr hk2
  exact htest k hk1 b a c hba hk3 (hbc k)

end SymPlGH.Hardness.Ordinary.Chart
