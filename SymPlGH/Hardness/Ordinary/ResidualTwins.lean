module

public import SymPlGH.Hardness.Ordinary.ResidualDominance
public import SymPlGH.Hardness.Ordinary.Chart.EndpointPump

@[expose] public section

attribute [local simp] Function.swap

/-!
# Twin classes of a normalised residual binary and its Schur powers (Lemma 36.3)

See Lemma 36.3: `R` real, nonnegative and
positive semidefinite with diagonal entries `0` or `1`. Two colours with a
nonzero diagonal are twins exactly when their entry is one; the Schur power
`R^{∘n}` has diagonal one and non-twin entries `n`-th powers of numbers
below one, so for `n` large the Gram square `W_n = (R^{∘n} (R^{∘n})ᵀ)^{∘2}`
restricted to a block dominates `½ 1_τ 1_τᵀ` for every twin class `τ`
(`gram_dominate`): this is the positive definite twin quotient in the form the
count of Lemma 36.3 consumes.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.NoPump

open scoped BigOperators Matrix
open Filter Topology

variable {ι : Type} [Fintype ι]

/-- A normalised nonnegative positive semidefinite binary. -/
structure Normalised (R : Matrix ι ι ℝ) : Prop where
  psd : R.PosSemidef
  nn : ∀ a b, 0 ≤ R a b
  diag : ∀ a, R a a = 0 ∨ R a a = 1

namespace Normalised

variable {R : Matrix ι ι ℝ} (hR : Normalised R)
include hR

/-- Every entry of the normalized residual binary is at most one. -/
theorem le_one (a b : ι) : R a b ≤ 1 :=
  psd_entry_le hR.psd zero_le_one hR.diag a b

set_option linter.unusedSectionVars false in
/-- The normalized residual binary is symmetric. -/
theorem symm (a b : ι) : R b a = R a b := psd_symm hR.psd a b

/-- A row with zero diagonal entry vanishes. -/
theorem row_zero {a : ι} (ha : R a a = 0) (b : ι) : R a b = 0 := psd_eq_zero_of_diag hR.psd ha b

/-- An entry equal to one forces the diagonal entry of its column to be one. -/
theorem diag_one_of_entry_one {a b : ι} (hab : R a b = 1) : R b b = 1 := by
  rcases hR.diag b with h | h
  · exfalso
    have h0 := hR.row_zero h a
    rw [hR.symm a b] at h0
    rw [h0] at hab
    exact zero_ne_one hab
  · exact h

/-- **Twins are the pairs of entry one.** -/
theorem rows_eq {a b : ι} (hab : R a b = 1) : R a = R b := by
  classical
  have ha : R a a = 1 := hR.diag_one_of_entry_one ((hR.symm a b).trans hab)
  have hb : R b b = 1 := hR.diag_one_of_entry_one hab
  let S := {t : ι // R t t = 1}
  let Y : Matrix S S ℝ := R.submatrix Subtype.val Subtype.val
  have hY : Y.PosSemidef := hR.psd.submatrix _
  have hrow := (sameRow_iff_entry_eq hY (c := 1) (fun t => t.2) ⟨a, ha⟩ ⟨b, hb⟩).mpr hab
  funext t
  rcases hR.diag t with ht | ht
  · have h1 : R a t = 0 := by rw [hR.symm t a]; exact hR.row_zero ht a
    have h2 : R b t = 0 := by rw [hR.symm t b]; exact hR.row_zero ht b
    rw [h1, h2]
  · exact congrFun hrow ⟨t, ht⟩

end Normalised

/-- The largest entry of `R` below one, or zero. -/
def subOne (R : Matrix ι ι ℝ) : ℝ :=
  if h : (Finset.univ.filter fun p : ι × ι => R p.1 p.2 < 1).Nonempty then
    (Finset.univ.filter fun p : ι × ι => R p.1 p.2 < 1).sup' h fun p => R p.1 p.2
  else 0

/-- The largest subunit entry is below one. -/
theorem subOne_lt_one (R : Matrix ι ι ℝ) : subOne R < 1 := by
  unfold subOne
  split_ifs with h
  · obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' h (fun p : ι × ι => R p.1 p.2)
    rw [hpmax]; exact (Finset.mem_filter.mp hp).2
  · norm_num

/-- Every entry below one is at most the largest subunit entry. -/
theorem le_subOne {R : Matrix ι ι ℝ} {a b : ι} (h : R a b < 1) : R a b ≤ subOne R := by
  have hmem : (a, b) ∈ Finset.univ.filter fun p : ι × ι => R p.1 p.2 < 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  unfold subOne
  rw [dite_eq_left ⟨_, hmem⟩]
  exact Finset.le_sup' (fun p : ι × ι => R p.1 p.2) hmem

/-- For a nonnegative matrix, the largest subunit entry is nonnegative. -/
theorem subOne_nonneg {R : Matrix ι ι ℝ} (nn : ∀ a b, 0 ≤ R a b) : 0 ≤ subOne R := by
  unfold subOne
  split_ifs with h
  · obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' h (fun p : ι × ι => R p.1 p.2)
    rw [hpmax]; exact nn _ _
  · exact le_rfl

/-- The Gram square of the Schur power: `(R^{∘n} (R^{∘n})ᵀ)^{∘2}`. -/
def gramSq (R : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  fun s t => (∑ r, R s r ^ n * R t r ^ n) ^ 2

/-- The twin class of a colour. -/
def twinClass (R : Matrix ι ι ℝ) (s : ι) : Finset ι := Finset.univ.filter fun t => R s t = 1

namespace Normalised

variable {R : Matrix ι ι ℝ} (hR : Normalised R)
include hR

/-- For a pair with entry below one, each product of their `n`-th powers against a third colour is
    at most the `n`-th power of the largest subunit entry. -/
theorem term_le (n : ℕ) {s t : ι} (hst : R s t < 1) (r : ι) :
    R s r ^ n * R t r ^ n ≤ subOne R ^ n := by
  have hδ := subOne_nonneg hR.nn
  by_cases hsr : R s r < 1
  · calc R s r ^ n * R t r ^ n ≤ subOne R ^ n * 1 := by
          refine mul_le_mul (pow_le_pow_left₀ (hR.nn s r) (le_subOne hsr) n)
            (pow_le_one₀ (hR.nn t r) (hR.le_one t r)) (pow_nonneg (hR.nn t r) _)
            (pow_nonneg hδ _)
      _ = subOne R ^ n := mul_one _
  · have h1 : R s r = 1 := le_antisymm (hR.le_one s r) (not_lt.mp hsr)
    have hrow := hR.rows_eq h1
    have htr : R t r = R s t := by rw [hR.symm r t]; exact (congrFun hrow t).symm
    calc R s r ^ n * R t r ^ n = 1 * R s t ^ n := by rw [h1, htr, one_pow]
      _ ≤ subOne R ^ n := by
          rw [one_mul]; exact pow_le_pow_left₀ (hR.nn s t) (le_subOne hst) n

/-- For `R t t = 1`, the twin classes of `s` and `t` agree exactly when `R s t = 1`. -/
theorem twinClass_eq_iff {s t : ι} (ht : R t t = 1) :
    twinClass R s = twinClass R t ↔ R s t = 1 := by
  constructor
  · intro h
    have : t ∈ twinClass R s := by rw [h]; simp [twinClass, ht]
    simpa [twinClass] using this
  · intro h
    have hrow := hR.rows_eq h
    ext x
    simp [twinClass, hrow]

variable [DecidableEq ι] in
/-- **Domination by the Gram square on a block** (Lemma 36.3): for `n`
large, the Gram square of `R^{∘n}` read along `emb` dominates
`½ 1_τ 1_τᵀ`, `τ` the colours `p` with `R(a, emb p) = 1`. -/
theorem gram_dominate {κ : Type} [Fintype κ] [DecidableEq κ] (emb : κ → ι) {a : ι}
    (ha : R a a = 1) :
    ∃ n : ℕ, 0 < n ∧
      ((Matrix.of fun p p' => gramSq R n (emb p) (emb p')) -
        (1 / 2 : ℝ) • boxInd (fun p => R a (emb p) = 1)).PosSemidef := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := (Fintype.card (Finset ι) : ℝ)
  have hδ0 := subOne_nonneg hR.nn
  have hδ1 := subOne_lt_one R
  have hlim : Tendsto (fun n : ℕ => K * (N * subOne R ^ n) ^ 2) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1
    have h2 := ((tendsto_const_nhds (x := N)).mul this).pow 2
    simpa using (tendsto_const_nhds (x := K)).mul h2
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨n0 + 1, Nat.succ_pos _, ?_⟩
  set n := n0 + 1
  have hK : K * (N * subOne R ^ n) ^ 2 ≤ 1 / 2 := (hn0 n (by omega)).le
  have hone : ∀ s, R s s ≠ 0 → R s s = 1 := fun s hs => (hR.diag s).resolve_left hs
  have hrow0 : ∀ s, R s s = 0 → ∀ t, gramSq R n s t = 0 := by
    intro s hs t
    simp only [gramSq]
    rw [Finset.sum_eq_zero fun r _ => by rw [hR.row_zero hs r, zero_pow (by omega), zero_mul]]
    simp
  have hrowsW : ∀ s s', R s = R s' → gramSq R n s = gramSq R n s' := by
    intro s s' h; funext t; simp only [gramSq, h]
  have hsymmW : ∀ s t, gramSq R n t s = gramSq R n s t := by
    intro s t; simp only [gramSq, mul_comm]
  have hoff : ∀ s t, R s t < 1 → |gramSq R n s t| ≤ (N * subOne R ^ n) ^ 2 := by
    intro s t hst
    simp only [gramSq]
    have hsum : 0 ≤ ∑ r, R s r ^ n * R t r ^ n :=
      Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (hR.nn s r) _) (pow_nonneg (hR.nn t r) _)
    have hle : ∑ r, R s r ^ n * R t r ^ n ≤ N * subOne R ^ n := by
      calc ∑ r, R s r ^ n * R t r ^ n ≤ ∑ _r : ι, subOne R ^ n :=
            Finset.sum_le_sum fun r _ => hR.term_le n hst r
        _ = N * subOne R ^ n := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hsum hle 2
  let cls : κ → Option (Finset ι) := fun p =>
    if R (emb p) (emb p) ≠ 0 then some (twinClass R (emb p)) else none
  have hpi : ∀ p, cls p = some (twinClass R a) ↔ R a (emb p) = 1 := by
    intro p
    simp only [cls]
    by_cases hp : R (emb p) (emb p) ≠ 0
    · rw [ite_eq_left hp, Option.some_inj, hR.twinClass_eq_iff ha, hR.symm]
    · rw [ite_eq_right hp]
      push Not at hp
      simp only [reduceCtorEq, false_iff]
      intro h
      have h0 : R a (emb p) = 0 := by rw [hR.symm (emb p) a]; exact hR.row_zero hp a
      rw [h0] at h
      exact zero_ne_one h
  have e : boxInd (fun p => R a (emb p) = 1) = boxInd (fun p => cls p = some (twinClass R a)) := by
    ext p q
    simp only [boxInd, Matrix.of_apply, hpi]
  rw [e]
  refine dominate_of_classes (η := (N * subOne R ^ n) ^ 2) _ cls (fun p p' => ?_) (fun p p' hp => ?_)
    (fun p q p' q' hp hq => ?_) (fun p hp => ?_) (sq_nonneg _) (fun p q hpq => ?_) ?_ _
  · simp only [Matrix.of_apply, hsymmW]
  · simp only [cls] at hp
    simp only [Matrix.of_apply]
    have : R (emb p) (emb p) = 0 := by
      by_contra h0; rw [ite_eq_left h0] at hp; exact absurd hp (by simp)
    exact hrow0 _ this _
  · simp only [Matrix.of_apply]
    have rowsEq : ∀ x x', cls x = cls x' → gramSq R n (emb x) = gramSq R n (emb x') := by
      intro x x' hx
      simp only [cls] at hx
      by_cases h1 : R (emb x) (emb x) ≠ 0 <;> by_cases h2 : R (emb x') (emb x') ≠ 0
      · rw [ite_eq_left h1, ite_eq_left h2, Option.some_inj,
          hR.twinClass_eq_iff (hone _ h2)] at hx
        exact hrowsW _ _ (hR.rows_eq hx)
      · rw [ite_eq_left h1, ite_eq_right h2] at hx; exact absurd hx (by simp)
      · rw [ite_eq_right h1, ite_eq_left h2] at hx; exact absurd hx (by simp)
      · push Not at h1 h2
        funext t
        rw [hrow0 _ h1, hrow0 _ h2]
    rw [congrFun (rowsEq p p' hp) (emb q), hsymmW, congrFun (rowsEq q q' hq) (emb p'), hsymmW]
  · simp only [cls] at hp
    have h1 : R (emb p) (emb p) ≠ 0 := by
      by_contra h0; rw [ite_eq_right (not_not.mpr h0)] at hp; exact hp rfl
    have h2 := hone _ h1
    simp only [Matrix.of_apply, gramSq]
    have hge : 1 ≤ ∑ r, R (emb p) r ^ n * R (emb p) r ^ n := by
      have := Finset.single_le_sum (f := fun r => R (emb p) r ^ n * R (emb p) r ^ n)
        (fun r _ => mul_nonneg (pow_nonneg (hR.nn _ r) _) (pow_nonneg (hR.nn _ r) _))
        (Finset.mem_univ (emb p))
      simpa [h2] using this
    nlinarith
  · simp only [Matrix.of_apply]
    by_cases h1 : R (emb p) (emb p) = 0
    · rw [hrow0 _ h1, abs_zero]; positivity
    by_cases h2 : R (emb q) (emb q) = 0
    · rw [hsymmW, hrow0 _ h2, abs_zero]; positivity
    have hlt : R (emb p) (emb q) < 1 := by
      refine lt_of_le_of_ne (hR.le_one _ _) fun h => hpq ?_
      simp only [cls, ite_eq_left h1, ite_eq_left h2, Option.some_inj]
      exact (hR.twinClass_eq_iff (hone _ h2)).mpr h
    exact hoff _ _ hlt
  · have hcard : (Fintype.card (Finset ι) : ℝ) = K := rfl
    rw [hcard]
    linarith

end Normalised

end SymPlGH.Hardness.Ordinary.NoPump
