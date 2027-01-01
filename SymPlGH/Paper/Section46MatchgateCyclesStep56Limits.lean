module

public import SymPlGH.Paper.Section46MatchgateCyclesDefs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Lemma 46.7, the passage to limits

Step 6 of the proof of Lemma 46.7: the product form of a spectrum passes to limits.

* `productFormPoly c t = ∏_{S ⊆ {1, …, m}} (X - c ∏_{i ∈ S} t_i)`, with no condition on `c, t`.
* `productFormPoly_normalize`: with `c` and all `t_i` nonzero, replacing `(c, t_i)` by
  `(c t_i, t_i⁻¹)` where `|t_i| > 1` keeps the polynomial and gives `|t_i| ≤ 1`.
* `norm_le_of_isRoot_charpoly`: an eigenvalue is bounded by the sum of the moduli of the entries.
* `productFormSpectrum_of_charpoly_eq`: `X^k ∏_S (X - c ∏_{i∈S} t_i)` with arbitrary `c, t` is of
  the product form (the factors with `c ∏_{i∈S} t_i = 0` are powers of `X`).
* `productFormSpectrum_of_tendsto`: a limit of matrices with the product form has the product form.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial Filter Topology
open scoped symmDiff

/-- `∏_{S ⊆ {1, …, m}} (X - c ∏_{i ∈ S} t_i)`. -/
noncomputable def productFormPoly {m : ℕ} (c : ℂ) (t : Fin m → ℂ) : ℂ[X] :=
  ∏ S : Finset (Fin m), (X - C (c * ∏ i ∈ S, t i))

theorem eval_productFormPoly {m : ℕ} (c : ℂ) (t : Fin m → ℂ) (x : ℂ) :
    (productFormPoly c t).eval x = ∏ S : Finset (Fin m), (x - c * ∏ i ∈ S, t i) := by
  simp [productFormPoly, eval_prod]

theorem continuous_eval_productFormPoly {m : ℕ} (x : ℂ) :
    Continuous fun p : ℂ × (Fin m → ℂ) => (productFormPoly p.1 p.2).eval x := by
  simp only [eval_productFormPoly]
  exact continuous_finsetProd _ fun S _ => continuous_const.sub
    (continuous_fst.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp continuous_snd))

/-- `∏_{i ∈ S} t'_i · ∏_{i ∈ J} t_i = ∏_{i ∈ S ∆ J} t_i` for `t'_i = t_i⁻¹` on `J`. -/
private theorem prod_flip {m : ℕ} (t : Fin m → ℂ) (ht : ∀ i, t i ≠ 0) (J S : Finset (Fin m)) :
    (∏ i ∈ S, (if i ∈ J then (t i)⁻¹ else t i)) * ∏ i ∈ J, t i = ∏ i ∈ S ∆ J, t i := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ J),
    ← Finset.prod_filter_mul_prod_filter_not J (· ∈ S),
    ← Finset.prod_filter_mul_prod_filter_not (S ∆ J) (· ∈ J)]
  have h1 : (S ∆ J).filter (· ∈ J) = J.filter (· ∉ S) := by
    ext x; simp only [mem_filter, mem_symmDiff]; tauto
  have h2 : (S ∆ J).filter (· ∉ J) = S.filter (· ∉ J) := by
    ext x; simp only [mem_filter, mem_symmDiff]; tauto
  have h3 : J.filter (· ∈ S) = S.filter (· ∈ J) := by
    ext x; simp only [mem_filter]; tauto
  rw [h1, h2, h3]
  have e1 : ∏ i ∈ S.filter (· ∈ J), (if i ∈ J then (t i)⁻¹ else t i) =
      ∏ i ∈ S.filter (· ∈ J), (t i)⁻¹ :=
    Finset.prod_congr rfl fun i hi => by simp [(mem_filter.1 hi).2]
  have e2 : ∏ i ∈ S.filter (· ∉ J), (if i ∈ J then (t i)⁻¹ else t i) =
      ∏ i ∈ S.filter (· ∉ J), t i :=
    Finset.prod_congr rfl fun i hi => by simp [(mem_filter.1 hi).2]
  rw [e1, e2, Finset.prod_inv_distrib]
  have hne : ∏ i ∈ S.filter (· ∈ J), t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ht i
  field_simp

/-- Normalisation: `|t_i| ≤ 1` without changing the polynomial. -/
theorem productFormPoly_normalize {m : ℕ} (c : ℂ) (t : Fin m → ℂ) (hc : c ≠ 0)
    (ht : ∀ i, t i ≠ 0) :
    ∃ c' : ℂ, ∃ t' : Fin m → ℂ, c' ≠ 0 ∧ (∀ i, t' i ≠ 0) ∧ (∀ i, ‖t' i‖ ≤ 1) ∧
      productFormPoly c' t' = productFormPoly c t := by
  classical
  let J : Finset (Fin m) := univ.filter fun i => 1 < ‖t i‖
  refine ⟨c * ∏ i ∈ J, t i, fun i => if i ∈ J then (t i)⁻¹ else t i, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i _ => ht i)
  · intro i; dsimp only; split_ifs <;> simp [ht i]
  · intro i
    dsimp only
    by_cases hi : i ∈ J
    · have h1 : 1 < ‖t i‖ := (mem_filter.1 hi).2
      simp only [hi, ↓reduceIte, norm_inv]
      exact inv_le_one_of_one_le₀ h1.le
    · simp only [hi, ↓reduceIte]
      simpa [J] using hi
  · unfold productFormPoly
    let e : Finset (Fin m) ≃ Finset (Fin m) :=
      ⟨fun S => S ∆ J, fun S => S ∆ J, fun S => by simp, fun S => by simp⟩
    refine Fintype.prod_equiv e _ _ fun S => ?_
    congr 2
    show (c * ∏ i ∈ J, t i) * ∏ i ∈ S, (if i ∈ J then (t i)⁻¹ else t i) = c * ∏ i ∈ S ∆ J, t i
    rw [← prod_flip t ht J S]
    ring

/-- An eigenvalue is bounded by the sum of the moduli of the entries. -/
theorem norm_le_of_isRoot_charpoly {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (x : ℂ) (hx : M.charpoly.IsRoot x) : ‖x‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  rw [IsRoot, eval_charpoly] at hx
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hx
  have hne : Nonempty ι := by
    by_contra h
    exact hv (funext fun i => (h ⟨i⟩).elim)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have hvi : 0 < ‖v i‖ := by
    by_contra h
    push Not at h
    exact hv (funext fun j => norm_le_zero_iff.1 ((hi j).trans h))
  have hrow : x * v i = ∑ j, M i j * v j := by
    have := congrFun hMv i
    simp only [mulVec, dotProduct, Matrix.sub_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib] at this
    rw [sub_eq_zero] at this
    rw [← this]
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  have h1 : ‖x‖ * ‖v i‖ ≤ (∑ j, ‖M i j‖) * ‖v i‖ := by
    rw [← norm_mul, hrow, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)
  have h2 := le_of_mul_le_mul_right h1 hvi
  exact h2.trans (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (mem_univ i))

/-- If `B_n → B` and the values of the characteristic polynomials of `B_n` converge pointwise to
those of `Q`, then `Q` is the characteristic polynomial of `B`. -/
theorem charpoly_eq_of_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ → Matrix ι ι ℂ}
    {B₀ : Matrix ι ι ℂ} (hB : Tendsto B atTop (𝓝 B₀)) (Q : ℂ[X])
    (hQ : ∀ x, Tendsto (fun n => (B n).charpoly.eval x) atTop (𝓝 (Q.eval x))) :
    B₀.charpoly = Q := by
  refine Polynomial.funext fun x => ?_
  have hdet : Tendsto (fun n => (B n).charpoly.eval x) atTop (𝓝 (B₀.charpoly.eval x)) := by
    simp only [eval_charpoly]
    exact ((continuous_const.sub continuous_id).matrix_det.tendsto B₀).comp hB
  exact tendsto_nhds_unique hdet (hQ x)

/-- The core of Step 6, for fixed exponents `k` and `m`. -/
theorem charpoly_productFormPoly_of_tendsto {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : ℕ → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ} (hB : Tendsto B atTop (𝓝 B₀)) (k m : ℕ)
    (c : ℕ → ℂ) (t : ℕ → Fin m → ℂ) (hc : ∀ n, c n ≠ 0) (ht : ∀ n i, t n i ≠ 0)
    (hspec : ∀ n, (B n).charpoly = X ^ k * productFormPoly (c n) (t n)) :
    ∃ c₀ : ℂ, ∃ t₀ : Fin m → ℂ, B₀.charpoly = X ^ k * productFormPoly c₀ t₀ := by
  choose c' t' _ _ ht'1 hpoly using fun n => productFormPoly_normalize (c n) (t n) (hc n) (ht n)
  let R : ℝ := ∑ i, ∑ j, ‖B₀ i j‖ + 1
  have hcont : Continuous fun M : Matrix ι ι ℂ => ∑ i, ∑ j, ‖M i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply_apply i j).norm
  have hev : ∀ᶠ n in atTop, ∑ i, ∑ j, ‖B n i j‖ < R :=
    ((hcont.tendsto B₀).comp hB).eventually (gt_mem_nhds (by simp [R]))
  have hbound : ∀ n, ‖c' n‖ ≤ ∑ i, ∑ j, ‖B n i j‖ := by
    intro n
    apply norm_le_of_isRoot_charpoly
    rw [IsRoot, hspec n, ← hpoly n, eval_mul, eval_productFormPoly]
    rw [Finset.prod_eq_zero (mem_univ ∅) (by simp), mul_zero]
  let s : Set (ℂ × (Fin m → ℂ)) := Metric.closedBall 0 (max R 1)
  have hs : IsCompact s := isCompact_closedBall 0 _
  have hfreq : ∃ᶠ n in atTop, (c' n, t' n) ∈ s := by
    refine (hev.mono fun n hn => ?_).frequently
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ((hbound n).trans (hn.le.trans (le_max_left _ _))) ?_
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (ht'1 n) |>.trans (le_max_right _ _)
  obtain ⟨⟨c₀, t₀⟩, -, φ, hφ, hlim⟩ := hs.tendsto_subseq' hfreq
  refine ⟨c₀, t₀, charpoly_eq_of_tendsto (hB.comp hφ.tendsto_atTop) _ fun x => ?_⟩
  have := ((continuous_eval_productFormPoly (m := m) x).tendsto _).comp hlim
  simp only [Function.comp_def, hspec, ← hpoly, eval_mul] at this ⊢
  exact tendsto_const_nhds.mul this

/-- `X^k ∏_S (X - c ∏_{i∈S} t_i)` with arbitrary `c, t` and `m ≤ l` is of the product form. -/
theorem productFormSpectrum_of_charpoly_eq {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (B : Matrix ι ι ℂ) (k m : ℕ) (hm : m ≤ l) (c : ℂ) (t : Fin m → ℂ)
    (h : B.charpoly = X ^ k * productFormPoly c t) : ProductFormSpectrum l B := by
  classical
  by_cases hc : c = 0
  · left
    refine ⟨k + Fintype.card (Finset (Fin m)), ?_⟩
    rw [h, productFormPoly, pow_add]
    simp [hc]
  right
  let J : Finset (Fin m) := univ.filter fun i => t i ≠ 0
  let e := J.orderEmbOfFin rfl
  refine ⟨J.card, (card_le_univ J).trans (by simpa using hm), c, hc, fun i => t (e i),
    fun i => (mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2,
    k + (univ.filter fun S : Finset (Fin m) => ¬ S ⊆ J).card, ?_⟩
  rw [h, productFormPoly, ← Finset.prod_filter_mul_prod_filter_not univ (· ⊆ J)]
  have hP2 : ∏ S ∈ univ with ¬ S ⊆ J, (X - C (c * ∏ i ∈ S, t i)) =
      X ^ (univ.filter fun S : Finset (Fin m) => ¬ S ⊆ J).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun S hS => ?_
    have hS : ¬ S ⊆ J := (mem_filter.1 hS).2
    obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.1 hS
    have : t i = 0 := by simpa [J] using hiJ
    rw [Finset.prod_eq_zero hiS this]
    simp
  have hP1 : ∏ S ∈ univ with S ⊆ J, (X - C (c * ∏ i ∈ S, t i)) =
      ∏ S : Finset (Fin J.card), (X - C (c * ∏ i ∈ S, t (e i))) := by
    symm
    refine Finset.prod_nbij (fun S => S.map e.toEmbedding) (fun S _ => ?_) ?_ ?_ ?_
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact J.orderEmbOfFin_mem rfl y
    · intro S _ S' _ hSS'
      exact Finset.map_injective _ hSS'
    · intro S hS
      have hS : S ⊆ J := (mem_filter.1 hS).2
      rw [← J.map_orderEmbOfFin_univ rfl, Finset.subset_map_iff] at hS
      obtain ⟨u, -, rfl⟩ := hS
      exact ⟨u, mem_coe.2 (mem_univ _), rfl⟩
    · intro S _
      rw [Finset.prod_map]
      rfl
  rw [hP1, hP2, pow_add]
  ring

/-- Step 6: a limit of matrices of the product form is of the product form. -/
theorem productFormSpectrum_of_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    {B : ℕ → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ} (hB : Tendsto B atTop (𝓝 B₀))
    (hspec : ∀ n, ProductFormSpectrum l (B n)) : ProductFormSpectrum l B₀ := by
  classical
  have hdeg : ∀ n, (∃ k, k ≤ Fintype.card ι ∧ (B n).charpoly = X ^ k) ∨
      ∃ k ≤ Fintype.card ι, ∃ m ≤ l, ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin m → ℂ, (∀ i, t i ≠ 0) ∧
        (B n).charpoly = X ^ k * productFormPoly c t := by
    intro n
    rcases hspec n with ⟨k, hk⟩ | ⟨m, hm, c, hc, t, ht, k, hk⟩
    · left
      refine ⟨k, ?_, hk⟩
      have := congrArg natDegree hk
      rw [charpoly_natDegree_eq_dim, natDegree_X_pow] at this
      omega
    · right
      refine ⟨k, ?_, m, hm, c, hc, t, ht, hk⟩
      have hmon : (productFormPoly c t).Monic :=
        monic_prod_of_monic _ _ fun S _ => monic_X_sub_C _
      have := congrArg natDegree hk
      rw [charpoly_natDegree_eq_dim, ← productFormPoly, natDegree_mul (pow_ne_zero _ X_ne_zero)
        hmon.ne_zero, natDegree_X_pow] at this
      omega
  by_contra hcon
  have key : ∀ k ∈ Finset.range (Fintype.card ι + 1), ∀ m ∈ Finset.range (l + 1),
      (∀ᶠ n in atTop, ¬ (B n).charpoly = X ^ k) ∧
      ∀ᶠ n in atTop, ¬ ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin m → ℂ, (∀ i, t i ≠ 0) ∧
        (B n).charpoly = X ^ k * productFormPoly c t := by
    intro k _ m hm
    constructor
    · rw [← not_frequently]
      intro hf
      obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hf
      apply hcon
      left
      refine ⟨k, charpoly_eq_of_tendsto (hB.comp hφ.tendsto_atTop) _ fun x => ?_⟩
      simp only [Function.comp_def, hP]
      exact tendsto_const_nhds
    · rw [← not_frequently]
      intro hf
      obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hf
      choose c hc t ht hP using hP
      obtain ⟨c₀, t₀, h⟩ :=
        charpoly_productFormPoly_of_tendsto (hB.comp hφ.tendsto_atTop) k m c t hc ht hP
      exact hcon (productFormSpectrum_of_charpoly_eq B₀ k m
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) c₀ t₀ h)
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (Fintype.card ι + 1),
      ∀ m ∈ Finset.range (l + 1), ¬ (B n).charpoly = X ^ k ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin m → ℂ, (∀ i, t i ≠ 0) ∧
        (B n).charpoly = X ^ k * productFormPoly c t := by
    simp only [eventually_all_finset, eventually_and]
    exact fun k hk m hm => key k hk m hm
  obtain ⟨n, hn⟩ := hall.exists
  rcases hdeg n with ⟨k, hk, h⟩ | ⟨k, hk, m, hm, c, hc, t, ht, h⟩
  · exact (hn k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) 0 (by simp)).1 h
  · exact (hn k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) m
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).2 ⟨c, hc, t, ht, h⟩

end SymPlGH.Paper.MatchgateCycles
