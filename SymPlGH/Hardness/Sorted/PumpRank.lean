module

public import SymPlGH.Hardness.Sorted.PumpChannel
public import SymPlGH.FiniteType.PumpArrays
public import Mathlib.Analysis.Matrix.Order
public import SymPlGH.Util.SharedFacts

/-!
# A pump in the fixed space

Section 28, from the normalization of `Y` by its positive diagonal to
the native pump in the fixed space with full positive
diagonal.

* `not_isPump_of_zeroOne`: a positive semidefinite matrix with entries in
  `{0,1}`, unit diagonal on its nonzero rows and constant row sum on its
  support is a direct sum of equal all-ones blocks and is no pump. Hence a
  normalized pump has an entry strictly between zero and one.
* `trace_eq_mul_nat`: a Hermitian `P` with `P² = c P` has trace in
  `c ℕ` (its eigenvalues are `0` and `c`).
* `exists_not_nat`: a strictly increasing bounded real sequence is not
  integral at every index (a strictly increasing bounded quantity cannot
  be an integer for every positive integer `l`).
* `exists_fixedPump`: for the normalized pump `Y` and `X_l = Π(Y^{∘l})`,
  some `l ≥ 1` makes `X_l` a pump (`IsPump` of its real part), with
  diagonal `s/q` and row sums `q⁻¹ ∑_{ij} Y_ij^l`, and `X_l` is fixed by
  `Φ` (diagonal in every ratio basis).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset SymPlGH.FiniteType
open scoped ComplexOrder BigOperators ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Real and complex positivity -/

/-- A real positive semidefinite matrix stays positive semidefinite over
`ℂ`. -/
theorem posSemidef_map_ofReal {P : Matrix ι ι ℝ} (h : P.PosSemidef) :
    (P.map ((↑) : ℝ → ℂ)).PosSemidef := by
  have hsym : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun h.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym]
  · let a : ι → ℝ := fun i => (x i).re
    let b : ι → ℝ := fun i => (x i).im
    have ha := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 a
    have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 b
    set S := star x ⬝ᵥ (P.map ((↑) : ℝ → ℂ) *ᵥ x) with hS
    have hSsum : S = ∑ i, ∑ j, conj (x i) * ((P i j : ℂ) * x j) := by
      simp only [hS, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, Pi.star_apply,
        RCLike.star_def]
    have hconj : conj S = S := by
      rw [hSsum, map_sum]
      simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym]; ring
    have him : S.im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hre : S.re = star a ⬝ᵥ (P *ᵥ a) + star b ⬝ᵥ (P *ᵥ b) := by
      rw [hSsum]
      simp only [Complex.re_sum, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [a, b, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e : S = ((star a ⬝ᵥ (P *ᵥ a) + star b ⬝ᵥ (P *ᵥ b) : ℝ) : ℂ) :=
      Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
    rw [e]
    exact_mod_cast add_nonneg ha hb

/-- A complex positive semidefinite matrix with real entries is real
positive semidefinite. -/
theorem posSemidef_of_map_ofReal {P : Matrix ι ι ℝ} (h : (P.map ((↑) : ℝ → ℂ)).PosSemidef) :
    P.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun a => ?_⟩
  · ext i j
    have := congrFun (congrFun h.isHermitian.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal] at this
    simpa [Matrix.conjTranspose_apply] using Complex.ofReal_injective this
  · have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 (fun i => (a i : ℂ))
    have e : star (fun i => (a i : ℂ)) ⬝ᵥ (P.map ((↑) : ℝ → ℂ) *ᵥ fun i => (a i : ℂ)) =
        ((star a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [e] at this
    exact_mod_cast this

/-! ### Integrality and the rank -/

/-- A Hermitian `P` with `P² = c P` has trace `c k`, `k ∈ ℕ`. -/
theorem trace_eq_mul_nat {P : Matrix ι ι ℝ} (hP : P.IsHermitian) {c : ℝ} (h : P * P = c • P) :
    ∃ k : ℕ, P.trace = c * k := by
  have hev : ∀ i, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = c := by
    intro i
    have hv := hP.mulVec_eigenvectorBasis i
    set v := ⇑(hP.eigenvectorBasis i)
    have hne : v ≠ 0 := by
      intro h0
      have := (hP.eigenvectorBasis).orthonormal.1 i
      have h1 : hP.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [h1, norm_zero] at this
      exact zero_ne_one this
    have h2 : (P * P) *ᵥ v = (hP.eigenvalues i * hP.eigenvalues i) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [h, Matrix.smul_mulVec, hv, smul_smul] at h2
    have h3 : (c * hP.eigenvalues i - hP.eigenvalues i * hP.eigenvalues i) • v = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have : hP.eigenvalues i * (c - hP.eigenvalues i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h4 hne
  refine ⟨(univ.filter fun i => hP.eigenvalues i = c).card, ?_⟩
  rw [hP.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => hP.eigenvalues i = c)]
  rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2,
    Finset.sum_congr rfl fun i hi => ((hev i).resolve_right (Finset.mem_filter.mp hi).2)]
  simp [mul_comm]

/-- **No integral strictly increasing bounded sequence** (for Lemma 28.5). -/
theorem exists_not_nat (f : ℕ → ℝ) (mono : StrictMono f) {B : ℝ} (bdd : ∀ l, f l ≤ B) (m : ℕ) :
    ∃ l, m ≤ l ∧ ¬ ∃ k : ℕ, f l = k := by
  by_contra hall
  push Not at hall
  choose k hk using hall
  let g : ℕ → ℕ := fun n => k (m + n) (Nat.le_add_right m n)
  have hg : ∀ n, f (m + n) = g n := fun n => hk _ _
  have gmono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := mono (Nat.lt_succ_self (m + n))
    rw [hg, show (m + n).succ = m + (n + 1) from rfl, hg] at this
    exact_mod_cast this
  have hn : ∀ n : ℕ, (n : ℝ) ≤ f (m + n) := fun n => by
    rw [hg]; exact_mod_cast gmono.id_le n
  obtain ⟨n, hn'⟩ := exists_nat_gt B
  linarith [hn n, bdd (m + n)]

/-! ### The zero-one case -/

omit [DecidableEq ι] in
/-- A real positive semidefinite matrix is symmetric. -/
theorem symm_of_posSemidef {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) (a b : ι) : Y a b = Y b a := by
  have := congrFun (congrFun hY.isHermitian.eq a) b
  simpa [Matrix.conjTranspose_apply] using this.symm

/-- A zero diagonal entry of a positive semidefinite matrix kills its row. -/
theorem row_zero_of_diag {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {i : ι} (hi : Y i i = 0)
    (k : ι) : Y i k = 0 := by
  have hq : star (Pi.single i (1 : ℝ)) ⬝ᵥ (Y *ᵥ Pi.single i 1) = 0 := by
    simp only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply, hi]
  have hz := hY.dotProduct_mulVec_zero_iff.mp hq
  have := congrFun hz k
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at this
  rw [symm_of_posSemidef hY]; exact this

/-- An off-diagonal entry is at most the common diagonal value. -/
theorem le_of_diag {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {d : ℝ} {i j : ι} (hi : Y i i = d)
    (hj : Y j j = d) : Y i j ≤ d := by
  have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct,
    dotProduct_sub, single_one_dotProduct, Matrix.col_apply] at this
  rw [hi, hj, symm_of_posSemidef hY j i] at this
  linarith

/-- A positive semidefinite matrix with diagonal `d`: an off-diagonal `d`
makes two rows equal. -/
theorem row_eq_of_diag {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {d : ℝ} {i j : ι} (hi : Y i i = d)
    (hj : Y j j = d) (hij : Y i j = d) (k : ι) : Y i k = Y j k := by
  have hsym := symm_of_posSemidef hY
  let x : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hq : star x ⬝ᵥ (Y *ᵥ x) = 0 := by
    simp only [x, star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct,
      dotProduct_sub, single_one_dotProduct, Matrix.col_apply]
    rw [hi, hj, hij, hsym j i, hij]; ring
  have hz := hY.dotProduct_mulVec_zero_iff.mp hq
  have := congrFun hz k
  simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply,
    Pi.zero_apply] at this
  rw [hsym k i, hsym k j] at this
  linarith

/-- **The two-valued case is no pump** (Lemma 26.3: otherwise the nonzero
rows represent unit Gram vectors with inner products zero or one, so `Y`
is a direct sum of all-ones blocks and zeros; the cap `Y 1` is constant
on its support, which makes the blocks all of equal size, contrary to the
pump condition). Stated before normalization: entries in `{0, d}`. -/
theorem not_isPump_of_twoValued {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {d : ℝ} (hd : d ≠ 0)
    (h01 : ∀ i j, Y i j = 0 ∨ Y i j = d) {b : ℝ} (hrow : ∀ i, Y i i = d → ∑ j, Y i j = b) :
    ¬ IsPump Y := by
  intro hp
  have hsym := symm_of_posSemidef hY
  have hdiag' : ∀ i k, Y i k = d → Y k k = d := by
    intro i k hik
    rcases h01 k k with hk | hk
    · have := row_zero_of_diag hY hk i; rw [hsym] at this; rw [this] at hik; exact absurd hik.symm hd
    · exact hk
  have hdiag'' : ∀ i k, Y i k = d → Y i i = d := by
    intro i k hik
    rcases h01 i i with hi | hi
    · rw [row_zero_of_diag hY hi k] at hik; exact absurd hik.symm hd
    · exact hi
  -- `Y² = b Y`
  have hsq : Y * Y = b • Y := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rcases h01 i i with hi | hi
    · rw [row_zero_of_diag hY hi k, mul_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [row_zero_of_diag hY hi j, zero_mul]
    rcases h01 i k with hik | hik
    · rw [hik, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases h01 i j with hij | hij
      · rw [hij, zero_mul]
      · rw [hij, ← row_eq_of_diag hY hi (hdiag' i j hij) hij k, hik, mul_zero]
    · have hk := hdiag' i k hik
      rw [hik, ← hrow i hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases h01 i j with hij | hij
      · rw [hij, zero_mul, zero_mul]
      · have e1 := row_eq_of_diag hY hi hk hik j
        rw [hij, hsym j k, ← e1, hij]
  obtain ⟨-, psd, i, j, hi, hj, hne⟩ := hp
  have hev : ∀ t, psd.isHermitian.eigenvalues t = 0 ∨ psd.isHermitian.eigenvalues t = b := by
    intro t
    have hv := psd.isHermitian.mulVec_eigenvectorBasis t
    set v := ⇑(psd.isHermitian.eigenvectorBasis t)
    have hne : v ≠ 0 := by
      intro h0
      have := (psd.isHermitian.eigenvectorBasis).orthonormal.1 t
      have h1 : psd.isHermitian.eigenvectorBasis t = 0 := by ext j; exact congrFun h0 j
      rw [h1, norm_zero] at this
      exact zero_ne_one this
    have h2 : (Y * Y) *ᵥ v = (psd.isHermitian.eigenvalues t * psd.isHermitian.eigenvalues t) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [hsq, Matrix.smul_mulVec, hv, smul_smul] at h2
    have h3 : (b * psd.isHermitian.eigenvalues t -
        psd.isHermitian.eigenvalues t * psd.isHermitian.eigenvalues t) • v = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have : psd.isHermitian.eigenvalues t * (b - psd.isHermitian.eigenvalues t) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h4 hne
  rcases hev i with h | h
  · exact absurd h hi.ne'
  rcases hev j with h' | h'
  · exact absurd h' hj.ne'
  exact hne (h.trans h'.symm)

/-! ### The pump in the fixed space -/

/-- Entrywise powers `Y^{∘l}` (the `l`-fold parallel of `Y`). -/
def hpow (Y : Matrix ι ι ℝ) (l : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => Y i j ^ l

/-- Every positive entrywise power of a positive semidefinite matrix is positive semidefinite. -/
theorem hpow_posSemidef {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) (n : ℕ) :
    (hpow Y (n + 1)).PosSemidef := by
  induction n with
  | zero =>
    have e : hpow Y (0 + 1) = Y := by ext i j; simp [hpow]
    rw [e]; exact hY
  | succ n ih =>
    have e : hpow Y (n + 1 + 1) = hpow Y (n + 1) ⊙ Y := by
      ext i j; simp [hpow, pow_succ]
    rw [e]
    exact ih.hadamard hY

/-- A nonnegative complex number is its real part. -/
alias eq_ofReal_re_of_nonneg := SymPlGH.Shared.eq_re_of_nonneg

/-- The hypotheses on the normalized actual pump `Y` (Section 28): entries in
`[0,1]`, positive semidefinite, diagonal `0` or `1` with at least one
`1`, and an entry strictly between zero and one. -/
structure NormalizedPump (Y : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Y i j
  le_one : ∀ i j, Y i j ≤ 1
  psd : Y.PosSemidef
  diag : ∀ i, Y i i = 0 ∨ Y i i = 1
  some_one : ∃ i, Y i i = 1
  mid : ∃ i j, 0 < Y i j ∧ Y i j < 1

namespace NormalizedPump

variable {Y : Matrix ι ι ℝ} (hY : NormalizedPump Y)
include hY

/-- The diagonal entries are fixed by positive powers. -/
theorem diag_pow (l : ℕ) (hl : 1 ≤ l) (i : ι) : Y i i ^ l = Y i i := by
  rcases hY.diag i with h | h <;> rw [h]
  · exact zero_pow (by omega)
  · exact one_pow l

/-- The trace is positive. -/
theorem trace_pos : 0 < Y.trace := by
  obtain ⟨i, hi⟩ := hY.some_one
  have : Y i i ≤ Y.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (f := fun j => Y.diag j)
      (fun j _ => by simp only [Matrix.diag]; exact hY.nonneg j j) (mem_univ i)
  linarith

/-- The total `∑_{ij} Y_ij^l`. -/
def total (Y : Matrix ι ι ℝ) (l : ℕ) : ℝ := ∑ i, ∑ j, Y i j ^ l

/-- The trace is at most the total of every positive entrywise power. -/
theorem trace_le_total (l : ℕ) (hl : 1 ≤ l) : Y.trace ≤ total Y l := by
  rw [Matrix.trace, total]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.diag]
  rw [← hY.diag_pow l hl i]
  exact Finset.single_le_sum (f := fun j => Y i j ^ l)
    (fun j _ => pow_nonneg (hY.nonneg i j) l) (mem_univ i)

/-- The totals of the entrywise powers strictly decrease. -/
theorem total_strictAnti (l : ℕ) : total Y (l + 1) < total Y l := by
  obtain ⟨a, b, ha, hb⟩ := hY.mid
  rw [total, total]
  refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => ?_) ⟨a, mem_univ a, ?_⟩
  · exact pow_le_pow_of_le_one (hY.nonneg i j) (hY.le_one i j) (Nat.le_succ l)
  · refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b, mem_univ b, ?_⟩
    · exact pow_le_pow_of_le_one (hY.nonneg a j) (hY.le_one a j) (Nat.le_succ l)
    · exact pow_lt_pow_right_of_lt_one₀ ha hb (Nat.lt_succ_self l)

end NormalizedPump

/-- **Normalization** (Lemma 26.3: `Y` is normalized by its positive diagonal on nonzero rows; its entries
are in `[0,1]` by positive semidefiniteness, and some entry is strictly between zero and one). The two
hypotheses `hd` (constant diagonal on the nonzero rows) and `hrow` (the cap `Y 1` constant on the
support) are Theorem 26.1. -/
theorem normalizedPump_of_isPump {P : Matrix ι ι ℝ} (hp : IsPump P) {d : ℝ} (hd0 : 0 < d)
    (hd : ∀ i, P i i = 0 ∨ P i i = d) {b : ℝ} (hrow : ∀ i, P i i = d → ∑ j, P i j = b) :
    NormalizedPump (d⁻¹ • P) := by
  have hp' := hp
  obtain ⟨hnn, psd, i0, -, hi0, -, -⟩ := hp'
  have hsym := symm_of_posSemidef psd
  have hle : ∀ i j, P i j ≤ d := by
    intro i j
    rcases hd i with hi | hi
    · rw [row_zero_of_diag psd hi]; exact hd0.le
    rcases hd j with hj | hj
    · rw [hsym, row_zero_of_diag psd hj]; exact hd0.le
    exact le_of_diag psd hi hj
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hd0.le) (hnn i j)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hd0, mul_one]; exact hle i j
  · exact psd.smul (inv_nonneg.mpr hd0.le)
  · simp only [Matrix.smul_apply, smul_eq_mul]
    rcases hd i with h | h <;> rw [h]
    · left; ring
    · right; field_simp
  · -- a positive eigenvalue forces a nonzero diagonal entry
    by_contra hall
    push Not at hall
    have hz : P = 0 := by
      ext i j
      have : P i i = 0 := by
        rcases hd i with h | h
        · exact h
        · exfalso; apply hall i; simp only [Matrix.smul_apply, smul_eq_mul, h]; field_simp
      exact row_zero_of_diag psd this j
    have : psd.isHermitian.eigenvalues i0 = 0 := by
      have hv := psd.isHermitian.mulVec_eigenvectorBasis i0
      have hP0 : ∀ x : ι → ℝ, P *ᵥ x = 0 := fun x => by rw [hz]; exact Matrix.zero_mulVec x
      rw [hP0] at hv
      have hne : ⇑(psd.isHermitian.eigenvectorBasis i0) ≠ 0 := by
        intro h0
        have := (psd.isHermitian.eigenvectorBasis).orthonormal.1 i0
        have h1 : psd.isHermitian.eigenvectorBasis i0 = 0 := by ext j; exact congrFun h0 j
        rw [h1, norm_zero] at this
        exact zero_ne_one this
      rcases smul_eq_zero.mp hv.symm with h | h
      · exact h
      · exact absurd h hne
    exact hi0.ne' this
  · by_contra hall
    push Not at hall
    have h01 : ∀ i j, P i j = 0 ∨ P i j = d := by
      intro i j
      rcases (hnn i j).eq_or_lt with h | h
      · exact Or.inl h.symm
      · right
        have hy : 0 < (d⁻¹ • P) i j := by
          simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hd0) h
        have := hall i j hy
        simp only [Matrix.smul_apply, smul_eq_mul] at this
        rw [le_inv_mul_iff₀ hd0, mul_one] at this
        exact le_antisymm (hle i j) this
    exact not_isPump_of_twoValued psd hd0.ne' h01 hrow hp

variable {K : Matrix ι ι ℂ} (hK : K.IsHadamard) [Nonempty ι]

/-- **A native pump in the fixed space** (Lemma 28.5). For a normalized
pump `Y` some `l ≥ 1` makes `X_l = Π(Y^{∘l})` a pump. `X_l` is real,
entrywise nonnegative, positive semidefinite, fixed by `Φ` (so diagonal
in every ratio basis), with constant diagonal `tr Y / q` and constant row
sum `q⁻¹ ∑_{ij} Y_ij^l`. -/
theorem exists_fixedPump {Y : Matrix ι ι ℝ} (hY : NormalizedPump Y) :
    ∃ l, 1 ≤ l ∧ ∃ R : Matrix ι ι ℝ,
      R.map ((↑) : ℝ → ℂ) = piMat hK ((hpow Y l).map ((↑) : ℝ → ℂ)) ∧ IsPump R ∧
      (∀ i, R i i = Y.trace / Fintype.card ι) ∧
      (∀ i, ∑ j, R i j = NormalizedPump.total Y l / Fintype.card ι) := by
  have hq : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the real matrices `R_l`
  let X : ℕ → Matrix ι ι ℂ := fun l => piMat hK ((hpow Y l).map ((↑) : ℝ → ℂ))
  let R : ℕ → Matrix ι ι ℝ := fun l => Matrix.of fun i j => (X l i j).re
  have hXnn : ∀ l i j, 0 ≤ X l i j := fun l i j =>
    piMat_nonneg hK (fun s s' => by
      simp only [Matrix.map_apply, hpow, Matrix.of_apply]
      exact_mod_cast pow_nonneg (hY.nonneg s s') l) i j
  have hRX : ∀ l, (R l).map ((↑) : ℝ → ℂ) = X l := fun l => by
    ext i j
    exact (eq_ofReal_re_of_nonneg (hXnn l i j)).symm
  have hRnn : ∀ l i j, 0 ≤ R l i j := fun l i j => (Complex.nonneg_iff.mp (hXnn l i j)).1
  have hRpsd : ∀ l, 1 ≤ l → (R l).PosSemidef := fun l hl => by
    apply posSemidef_of_map_ofReal
    rw [hRX]
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    exact piMat_posSemidef hK (posSemidef_map_ofReal (hpow_posSemidef hY.psd n))
  have hdiag : ∀ l, 1 ≤ l → ∀ i, R l i i = Y.trace / Fintype.card ι := fun l hl i => by
    have h := piMat_diag hK ((hpow Y l).map ((↑) : ℝ → ℂ)) i
    have ht : ((hpow Y l).map ((↑) : ℝ → ℂ)).trace = (Y.trace : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, hpow, Matrix.of_apply,
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hY.diag_pow l hl]
    rw [ht] at h
    have := congrArg Complex.re h
    simp only [R, Matrix.of_apply]
    change (X l i i).re = _
    rw [show X l i i = piMat hK ((hpow Y l).map ((↑) : ℝ → ℂ)) i i from rfl, h]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hrow : ∀ l i, ∑ j, R l i j = NormalizedPump.total Y l / Fintype.card ι := fun l i => by
    have h := piMat_rowSum hK ((hpow Y l).map ((↑) : ℝ → ℂ)) i
    have := congrArg Complex.re h
    simp only [Complex.re_sum] at this
    simp only [R, Matrix.of_apply]
    change ∑ j, (X l i j).re = _
    rw [show (fun j => (X l i j).re) = fun j => (piMat hK ((hpow Y l).map ((↑) : ℝ → ℂ)) i j).re
      from rfl, this]
    simp only [Matrix.map_apply, hpow, Matrix.of_apply,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, NormalizedPump.total]
    ring
  -- not a pump at `l` forces `q tr Y / ∑ Y^l` to be integral
  have key : ∀ l, 1 ≤ l → ¬ IsPump (R l) →
      ∃ k : ℕ, (Fintype.card ι : ℝ) * Y.trace / NormalizedPump.total Y l = k := by
    intro l hl hnp
    have htot : 0 < NormalizedPump.total Y l := lt_of_lt_of_le hY.trace_pos (hY.trace_le_total l hl)
    set μ := NormalizedPump.total Y l / Fintype.card ι with hμ
    have hμpos : 0 < μ := div_pos htot hq
    obtain ⟨c, hc⟩ := exists_sq_eq_smul_of_not_isPump (R l) (hRnn l) (hRpsd l hl) hnp
    have hones : R l *ᵥ (fun _ => (1 : ℝ)) = μ • fun _ => 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, hrow l i, hμ]
    have hcμ : c = μ := by
      have h1 := congrArg (fun M => M *ᵥ (fun _ : ι => (1 : ℝ))) hc
      simp only [← Matrix.mulVec_mulVec, hones, Matrix.mulVec_smul, Matrix.smul_mulVec] at h1
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one] at this
      have := mul_right_cancel₀ hμpos.ne' this
      exact this.symm
    obtain ⟨k, hk⟩ := trace_eq_mul_nat (hRpsd l hl).isHermitian hc
    have htr : (R l).trace = Y.trace := by
      rw [Matrix.trace]
      simp only [Matrix.diag, hdiag l hl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    refine ⟨k, ?_⟩
    rw [htr, hcμ, hμ] at hk
    rw [hk]
    field_simp
  -- the sequence `q tr Y / ∑ Y^{l+1}` is strictly increasing and bounded by `q`
  let f : ℕ → ℝ := fun n => (Fintype.card ι : ℝ) * Y.trace / NormalizedPump.total Y (n + 1)
  have hpos : ∀ n, 0 < NormalizedPump.total Y (n + 1) := fun n =>
    lt_of_lt_of_le hY.trace_pos (hY.trace_le_total _ (Nat.le_add_left 1 n))
  have fmono : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    simp only [f]
    have hnum : 0 < (Fintype.card ι : ℝ) * Y.trace := mul_pos hq hY.trace_pos
    exact div_lt_div_of_pos_left hnum (hpos (n + 1))
      (hY.total_strictAnti (n + 1))
  have fbdd : ∀ n, f n ≤ Fintype.card ι := fun n => by
    simp only [f]
    rw [div_le_iff₀ (hpos n)]
    exact mul_le_mul_of_nonneg_left (hY.trace_le_total _ (Nat.le_add_left 1 n)) hq.le
  obtain ⟨n, -, hn⟩ := exists_not_nat f fmono fbdd 0
  refine ⟨n + 1, Nat.le_add_left 1 n, R (n + 1), hRX (n + 1), ?_, hdiag (n + 1)
    (Nat.le_add_left 1 n), hrow (n + 1)⟩
  by_contra hnp
  exact hn (key (n + 1) (Nat.le_add_left 1 n) hnp)

end SymPlGH.Hardness.Sorted.Channel
