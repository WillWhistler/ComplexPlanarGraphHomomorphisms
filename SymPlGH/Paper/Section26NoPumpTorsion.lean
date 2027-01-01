module

public import SymPlGH.FiniteType.PumpArrays
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Paper.Section26PumpNamed
public import SymPlGH.Paper.PumpType
public import SymPlGH.Paper.OpeningTorsion
public import SymPlGH.Hardness.Sorted.PumpOneRead
public import SymPlGH.Hardness.Sorted.PumpOneClosure
public import SymPlGH.Hardness.Ordinary.DiamondGadget
public import SymPlGH.Hardness.Ordinary.ScalarLines
public import SymPlGH.Hardness.Ordinary.ResidualReal

/-!
# Without a pump, one-terminal values are torsion (Section 26)

The step of Section 26 that precedes Theorem 26.7: if some one-terminal value is not torsion,
the matrix has a pump, and one that is a nonzero multiple of `F ∘ F̄` for a two-terminal value
`F` which is a complex multiple of a positive semidefinite matrix
(`pump_of_oneTerminal_nonTorsion`; contrapositive `unaryTest_of_not_hasPump`). The gadget is the
averaging annulus of Section 28 around the gadget of `u^k` and the conjugate mirror image of its
gadget, `k ≥ 1`; its value on the colours is `Y = m t Φ(w w*)`, `w = u^k` on the classes
(`annulus_array`), realized in the bipartite kind by `PumpOne.ann` and in the nonbipartite kind by
two physical diamonds with a transpose between them (`sorted_neutral_torsion_of_noSecond`,
`ordinary_neutral_torsion_of_noSecond`).

* `exists_gram_of_posSemidef`: a positive semidefinite complex matrix is a Gram matrix.
* `rowSum_eq_count_of_noPump` (the annulus step): let `Y` be positive semidefinite with every
  diagonal entry `d > 0` and every row sum `r`, and let the entrywise squared modulus of `Y` be
  no pump. Then `r = j d` for an integer `0 ≤ j ≤` the number of indices. The entries of
  `P = Y ∘ Ȳ` lie in `[0, d²]`, and `P² = α P` makes every entry `0` or `d²`; an entry of modulus
  `d` of a row of nonzero sum is `d` itself, by equality in the Cauchy–Schwarz inequality.
* `hasTorsionRatios_of_powerSums`: if for every `k ≥ 1` the number `|∑ v^k|²` is an integer
  `j ≤` the number of indices times `∑ |v^k|²`, then the nonzero entries of `v` have torsion
  ratios. On the support `S` of `v`, of `s` elements, the integers different from `s` give a
  polynomial in the entries `v_a v̄_b` that would vanish on all positive powers and not at the
  all-ones point (the closure of Section 18); so `|∑_S v^k|² = s ∑_S |v^k|²` for some `k ≥ 1`,
  and by equality in the Cauchy–Schwarz inequality the `v_a^k` are equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section26

open SymPlGH SymPlGH.FiniteType Matrix MvPolynomial
open scoped BigOperators ComplexConjugate ComplexOrder

section Arrays

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A positive semidefinite complex matrix is the Gram matrix of a family of arrays. -/
theorem exists_gram_of_posSemidef {Y : Matrix C C ℂ} (hY : Y.PosSemidef) :
    ∃ v : C → C → ℂ, ∀ x y, Y x y = gram v x y := by
  set H := hY.isHermitian
  set U : Matrix C C ℂ := (H.eigenvectorUnitary : Matrix C C ℂ)
  have hspec : Y = U * diagonal (RCLike.ofReal ∘ H.eigenvalues : C → ℂ) * star U := by
    have := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨fun x k => U x k * (Real.sqrt (H.eigenvalues k) : ℂ), fun x y => ?_⟩
  rw [show Y x y = _ from congrFun (congrFun hspec x) y, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, FiniteType.gram, cdot, Matrix.of_apply, Matrix.star_apply,
    Function.comp_apply, map_mul, Complex.conj_ofReal, RCLike.star_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (Real.sqrt (H.eigenvalues k) : ℂ) * (Real.sqrt (H.eigenvalues k) : ℂ) =
      (H.eigenvalues k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hY.eigenvalues_nonneg k)]
  rw [show (RCLike.ofReal (H.eigenvalues k) : ℂ) = ((H.eigenvalues k : ℝ) : ℂ) from rfl, ← hs]
  ring

/-- **The annulus step.** A positive semidefinite matrix with every diagonal entry `d > 0` and
every row sum `r`, whose entrywise squared modulus is no pump, has `r = j d` for an integer
`j` at most the number of indices. -/
theorem rowSum_eq_count_of_noPump (Y : Matrix C C ℂ) (hY : Y.PosSemidef) (d : ℝ) (hd : 0 < d)
    (diag : ∀ x, Y x x = d) (r : ℂ) (row : ∀ x, ∑ y, Y x y = r) (x₀ : C)
    (noPump : ¬ IsPump (Matrix.of fun x y => Complex.normSq (Y x y))) :
    ∃ j : ℕ, j ≤ Fintype.card C ∧ r = j * d := by
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hY
  let P := schur v
  have hPY : (Matrix.of fun x y => Complex.normSq (Y x y)) = P := by
    ext x y
    simp only [P, schur, Matrix.of_apply, hv]
  rw [hPY] at noPump
  have nn : ∀ i j, 0 ≤ P i j := fun i j => Complex.normSq_nonneg _
  obtain ⟨α, hα⟩ := exists_sq_eq_smul_of_not_isPump P nn (schur_posSemidef v) noPump
  have sqn : ∀ x, sqNorm (v x) = d := by
    intro x
    have h := diag x
    rw [hv, gram_self] at h
    exact_mod_cast h
  set δ := d ^ 2 with hδ
  have hδpos : 0 < δ := pow_pos hd 2
  have Pdiag : ∀ x, P x x = δ := by
    intro x
    simp only [P, schur, Matrix.of_apply, gram_self, sqn, Complex.normSq_ofReal, hδ, pow_two]
  have bound : ∀ x y, P x y ≤ δ := by
    intro x y
    have h := normSq_cdot_le (v x) (v y)
    rw [sqn, sqn] at h
    calc P x y = Complex.normSq (cdot (v x) (v y)) := rfl
      _ ≤ d * d := h
      _ = δ := (pow_two d).symm
  have symm : ∀ i j, P i j = P j i := by
    intro i j
    simp only [P, schur, Matrix.of_apply, gram_swap v i j, Complex.normSq_conj]
  have hsq : ∀ i k, (∑ j, P i j * P j k) = α * P i k := by
    intro i k
    have := congrArg (fun H : Matrix C C ℝ => H i k) hα
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using this
  -- the defect vector `z`
  let ρ : C → ℝ := fun i => ∑ j, P i j
  let z : C → ℝ := fun i => ∑ j, P i j * (δ - P i j)
  have znn : ∀ i, 0 ≤ z i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (nn i j) (sub_nonneg.mpr (bound i j))
  have zform : ∀ i, z i = δ * (ρ i - α) := by
    intro i
    have h1 : ∑ j, P i j * P i j = α * δ := by
      rw [← Pdiag i, ← hsq i i]
      exact Finset.sum_congr rfl fun j _ => by rw [symm i j]
    simp only [z, ρ, mul_sub, Finset.sum_sub_distrib, h1, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => mul_comm (P i j) δ]
    ring
  have e1 : ∀ i, ∑ j, P i j * ρ j = α * ρ i := by
    intro i
    simp only [ρ, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hsq]
  have Pz : ∀ i, ∑ j, P i j * z j = 0 := by
    intro i
    calc ∑ j, P i j * z j = ∑ j, (δ * (P i j * ρ j) - δ * α * P i j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zform]; ring
      _ = δ * ∑ j, P i j * ρ j - δ * α * ρ i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by rw [e1]; ring
  have zzero : ∀ i, z i = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (nn i j) (znn j)).mp (Pz i)
      i (Finset.mem_univ i)
    rw [Pdiag] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hδpos.ne'
    · exact h
  have two : ∀ i j, P i j = 0 ∨ P i j = δ := by
    intro i j
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (nn i j) (sub_nonneg.mpr (bound i j))).mp (zzero i) j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h).symm
  -- the row of `x₀`
  by_cases hr : r = 0
  · exact ⟨0, Nat.zero_le _, by rw [hr]; simp⟩
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have entry : ∀ y, Y x₀ y ≠ 0 → Y x₀ y = d := by
    intro y hy
    have hP : P x₀ y = δ := by
      rcases two x₀ y with h | h
      · exact absurd (by
          have : Complex.normSq (Y x₀ y) = 0 := by
            have e := congrFun (congrFun hPY x₀) y
            simp only [Matrix.of_apply] at e
            rw [e]; exact h
          exact Complex.normSq_eq_zero.mp this) hy
      · exact h
    have heq : Complex.normSq (cdot (v x₀) (v y)) = sqNorm (v x₀) * sqNorm (v y) := by
      rw [sqn, sqn]
      change P x₀ y = d * d
      rw [hP, hδ, pow_two]
    have prop := eq_smul_of_normSq_cdot_eq (v x₀) (v y) (by rw [sqn]; exact hd.ne') heq
    have hc : cdot (v x₀) (v y) = Y x₀ y := (hv x₀ y).symm
    have rowrel : ∀ w, Y x₀ w = Y x₀ y / d * Y y w := by
      intro w
      rw [hv, hv y w]
      simp only [FiniteType.gram, cdot, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [prop p, hc, sqn]
      ring
    have hsum : r = Y x₀ y / d * r := by
      calc r = ∑ w, Y x₀ w := (row x₀).symm
        _ = ∑ w, Y x₀ y / d * Y y w := Finset.sum_congr rfl fun w _ => rowrel w
        _ = Y x₀ y / d * r := by rw [← Finset.mul_sum, row y]
    have h1 : Y x₀ y / d = 1 := by
      have : (Y x₀ y / d - 1) * r = 0 := by linear_combination -hsum
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hr
    rw [div_eq_one_iff_eq hdc] at h1
    exact h1
  refine ⟨(Finset.univ.filter fun y => Y x₀ y ≠ 0).card, Finset.card_filter_le _ _, ?_⟩
  rw [← row x₀, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun y hy =>
    entry y (Finset.mem_filter.mp hy).2, Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq C] in
/-- **The power sums.** If for every `k ≥ 1` the number `|∑ v^k|²` is an integer at most the
number of indices times `∑ |v^k|²`, then the nonzero entries of `v` have torsion ratios. -/
theorem hasTorsionRatios_of_powerSums (v : C → ℂ)
    (h : ∀ k, 0 < k → ∃ j : ℕ, j ≤ Fintype.card C ∧
      Complex.normSq (∑ x, v x ^ k) = j * ∑ x, Complex.normSq (v x ^ k)) :
    HasTorsionRatios v := by
  classical
  intro a b ha hb
  let S := {x // v x ≠ 0}
  let s := Fintype.card S
  have hs : 0 < s := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  -- sums over the support
  have supp : ∀ (k : ℕ), 0 < k → ∀ (g : ℂ → ℂ), g 0 = 0 →
      ∑ x, g (v x ^ k) = ∑ x : S, g (v x ^ k) := by
    intro k hk g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => v x ≠ 0) (fun x => g (v x ^ k))]
    have : ∑ x : {x // ¬ v x ≠ 0}, g (v x ^ k) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : v x = 0 := not_not.mp x.2
      rw [hx, zero_pow hk.ne', hg]
    rw [this, add_zero]
  have suppR : ∀ (k : ℕ), 0 < k →
      ∑ x, Complex.normSq (v x ^ k) = ∑ x : S, Complex.normSq (v x ^ k) := by
    intro k hk
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => v x ≠ 0)
      (fun x => Complex.normSq (v x ^ k))]
    have : ∑ x : {x // ¬ v x ≠ 0}, Complex.normSq (v x ^ k) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : v x = 0 := not_not.mp x.2
      rw [hx, zero_pow hk.ne', map_zero]
    rw [this, add_zero]
  let A : S × S → ℂ := fun p => v p.1 * conj (v p.2)
  have hA : ∀ p, A p ≠ 0 := fun p => mul_ne_zero p.1.2 ((map_ne_zero _).mpr p.2.2)
  have sumA : ∀ k, 0 < k → (Complex.normSq (∑ x, v x ^ k) : ℂ) = ∑ p : S × S, A p ^ k := by
    intro k hk
    have e := supp k hk id rfl
    simp only [id] at e
    rw [e, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [A, map_pow, mul_pow]
  have diagA : ∀ k, 0 < k →
      ((∑ x, Complex.normSq (v x ^ k) : ℝ) : ℂ) = ∑ x : S, A (x, x) ^ k := by
    intro k hk
    rw [Complex.ofReal_sum, supp k hk (fun z => (Complex.normSq z : ℂ)) (by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.mul_conj, map_pow, mul_pow]
  -- some exponent has the count `s`
  obtain ⟨k, hk, hkeq⟩ : ∃ k, 0 < k ∧ Complex.normSq (∑ x, v x ^ k) =
      s * ∑ x, Complex.normSq (v x ^ k) := by
    by_contra hno
    push Not at hno
    let J := {j : Fin (Fintype.card C + 1) // (j : ℕ) ≠ s}
    let p : MvPolynomial (S × S) ℂ := ∏ j : J,
      ((∑ q : S × S, X q) - MvPolynomial.C ((j.1 : ℕ) : ℂ) * ∑ x : S, X (x, x))
    have special : Structure.Tools.IsZeroPreservingSpecialization A (fun _ => (1 : ℂ)) :=
      ⟨fun q hq => (hA q hq).elim, fun _ _ _ _ => by simp⟩
    have hc := Structure.Tools.mem_polynomialClosure_of_specialization A _ special
    have vanish : p ∈ vanishingPolynomials (positiveHadamardPowers A) := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨j, hj, hjeq⟩ := h (n + 1) n.succ_pos
      have hjs : j ≠ s := by
        rintro rfl
        exact hno (n + 1) n.succ_pos hjeq
      simp only [p, map_prod, map_sub, map_mul, map_sum, eval_C, eval_X]
      refine Finset.prod_eq_zero (i := ⟨⟨j, Nat.lt_succ_of_le hj⟩, hjs⟩) (Finset.mem_univ _) ?_
      simp only
      rw [← sumA _ n.succ_pos, ← diagA _ n.succ_pos, hjeq]
      push_cast
      ring
    have h1 := hc p vanish
    simp only [p, map_prod, map_sub, map_mul, map_sum, eval_C, eval_X, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one] at h1
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h1
    apply j.2
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : ((s : ℂ) - ((j.1 : ℕ) : ℂ)) * s = 0 := by
      simp only [s] at hs0 ⊢
      push_cast at hj ⊢
      linear_combination hj
    rcases mul_eq_zero.mp this with h | h
    · exact_mod_cast (sub_eq_zero.mp h).symm
    · exact absurd h hs0
  -- equality in Cauchy–Schwarz on the support
  let f : S → ℂ := fun x => v x ^ k
  let g : S → ℂ := fun _ => 1
  have hg : sqNorm g = s := by simp [g, sqNorm, s]
  have hcdot : cdot f g = ∑ x, v x ^ k := by
    have e := supp k hk id rfl
    simp only [id] at e
    rw [e]
    simp [cdot, f, g]
  have hsqf : sqNorm f = ∑ x, Complex.normSq (v x ^ k) := by
    rw [suppR k hk]
    rfl
  have heq : Complex.normSq (cdot f g) = sqNorm f * sqNorm g := by
    rw [hcdot, hsqf, hg, hkeq, mul_comm]
  have prop := eq_smul_of_normSq_cdot_eq f g (by rw [hg]; exact_mod_cast hs.ne') heq
  have hab : v a ^ k = v b ^ k := by
    have h1 := prop ⟨a, ha⟩
    have h2 := prop ⟨b, hb⟩
    simp only [f, g, mul_one] at h1 h2
    rw [h1, h2]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
  rw [div_pow, hab, div_self (pow_ne_zero _ hb)]

end Arrays

section Realized

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
  (Ex : Set (Matrix C C K))

/-- A realized positive semidefinite matrix whose entrywise squared modulus is a pump gives a
pump of the second form. -/
theorem secondFormPump_of_posSemidef (hS : SchurClosed ι Ex) {Y : Matrix C C ℂ}
    (hY : RealizedBy ι Ex Y) (psd : Y.PosSemidef)
    (pump : IsPump (Matrix.of fun x y => Complex.normSq (Y x y))) :
    PumpNamed.SecondFormPump ι Ex := by
  have hreal := realizedBy_normSq hS hY
  obtain ⟨t, ht, c, hc⟩ := hY
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply PumpNeutral.isPump_ne_zero pump
    ext x y
    simp [hc]
  refine ⟨_, pump, ?_, t, ht, ⟨c⁻¹, Y, psd, ?_⟩,
    (Complex.normSq c : ℂ), Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hc0).ne', ?_⟩
  · convert hreal using 1
    ext x y
    rfl
  · rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · ext x y
    simp only [Matrix.map_apply, Matrix.of_apply, hc, Matrix.smul_apply, smul_eq_mul,
      Complex.normSq_mul, Complex.ofReal_mul, ← Complex.mul_conj]

/-- **Annuli without a pump of the second form give torsion.** Let `v` be a complex array on the
colours, and for every `k ≥ 1` let a realized positive semidefinite `Y` have every diagonal
entry `∑ |v^k|²` and every row sum `|∑ v^k|²`. If there is no pump of the second form, the
nonzero entries of `v` have torsion ratios. -/
theorem hasTorsionRatios_of_annuli (hS : SchurClosed ι Ex)
    (noSecond : ¬ PumpNamed.SecondFormPump ι Ex) (v : C → ℂ)
    (hY : ∀ k, 0 < k → ∃ Y : Matrix C C ℂ, RealizedBy ι Ex Y ∧ Y.PosSemidef ∧
      (∀ x, Y x x = ((∑ y, Complex.normSq (v y ^ k) : ℝ) : ℂ)) ∧
      ∀ x, ∑ y, Y x y = (Complex.normSq (∑ y, v y ^ k) : ℂ)) :
    HasTorsionRatios v := by
  by_cases hv : ∃ x, v x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hv
    apply hasTorsionRatios_of_powerSums
    intro k hk
    obtain ⟨Y, hR, psd, diag, row⟩ := hY k hk
    have hd : 0 < ∑ y, Complex.normSq (v y ^ k) :=
      lt_of_lt_of_le (Complex.normSq_pos.mpr (pow_ne_zero _ hx₀))
        (Finset.single_le_sum (f := fun y => Complex.normSq (v y ^ k))
          (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ x₀))
    obtain ⟨j, hj, hjeq⟩ := rowSum_eq_count_of_noPump Y psd _ hd diag _ row x₀
      (fun pump => noSecond (secondFormPump_of_posSemidef ι Ex hS hR psd pump))
    exact ⟨j, hj, by exact_mod_cast hjeq⟩
  · push Not at hv
    intro a _ ha
    exact absurd (hv a) ha

end Realized

section Lift

open SymPlGH.Assembly SymPlGH.Hardness.Sorted

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- The core of a periodic lift is a complex Hadamard matrix. -/
theorem periodicLift_core_isHadamard (P : PeriodicLift D) : P.core.IsHadamard := by
  have unit : ∀ a b, P.core a b ∈ unitary ℂ := fun a b => by
    obtain ⟨k, hk, hpow⟩ := P.core_torsion a b
    rw [Unitary.mem_iff, mul_comm (P.core a b), and_self]
    exact star_mul_self_of_torsion hk hpow
  have hn : ((Fintype.card (Fin P.order) : ℕ) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact_mod_cast P.order_pos.ne'
  refine ⟨unit, by rw [Fintype.card_fin]; exact P.hadamard, ?_⟩
  have h1 : P.core * (((Fintype.card (Fin P.order) : ℂ))⁻¹ • P.core.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, Fintype.card_fin, P.hadamard, smul_smul, inv_mul_cancel₀ (by simpa using hn),
      one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have := congrArg (fun A => ((Fintype.card (Fin P.order) : ℂ)) • A) h2
  simp only [smul_smul, mul_inv_cancel₀ hn, one_smul] at this
  exact this

/-- **The averaging matrix on the colours.** For an array `w` on the classes put
`Y = m t Φ(w w*)` read on the colours, `m` the order of the core and `t` the size of a class. It
is positive semidefinite, every diagonal entry is `∑_y |w(y)|²` and every row sum is
`|∑_y w(y)|²`, the sums running over the colours. -/
theorem annulus_array (P : PeriodicLift D) (w : Fin P.order → ℂ) :
    (((P.order * P.rowSize : ℕ) : ℂ) • (Channel.phi P.core (vecMulVec w (star w))).submatrix
        P.rowClass P.rowClass).PosSemidef ∧
      (∀ x, (((P.order * P.rowSize : ℕ) : ℂ) • (Channel.phi P.core
        (vecMulVec w (star w))).submatrix P.rowClass P.rowClass) x x =
          ((∑ y, Complex.normSq (w (P.rowClass y)) : ℝ) : ℂ)) ∧
      ∀ x, ∑ y, (((P.order * P.rowSize : ℕ) : ℂ) • (Channel.phi P.core
        (vecMulVec w (star w))).submatrix P.rowClass P.rowClass) x y =
          (Complex.normSq (∑ y, w (P.rowClass y)) : ℂ) := by
  have hK := periodicLift_core_isHadamard P
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  have hn : (P.order : ℂ) ≠ 0 := by exact_mod_cast P.order_pos.ne'
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · exact ((Channel.phi_posSemidef (K := P.core) (posSemidef_vecMulVec_self_star w)).submatrix
      _).smul (Nat.cast_nonneg _)
  · simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
    rw [Channel.phi_diag hK, Fintype.card_fin, P.sum_rowClass (fun a => Complex.normSq (w a))]
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      Complex.mul_conj, nsmul_eq_mul]
    push_cast
    field_simp
  · simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
    rw [← Finset.mul_sum, P.sum_rowClass (fun b => Channel.phi P.core _ (P.rowClass x) b),
      Channel.phi_rowSum hK, Fintype.card_fin, P.sum_rowClass w]
    simp only [vecMulVec_apply, Pi.star_apply, RCLike.star_def, nsmul_eq_mul]
    rw [← Complex.mul_conj, map_mul, ← Finset.sum_mul_sum, map_sum]
    push_cast
    field_simp
    simp only [map_natCast]
    ring

end Lift

section Sorted

open SymPlGH.Assembly SymPlGH.Hardness.Sorted PlanarHom

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}

/-- **Without a pump of the second form, one-terminal values at neutral terminals are torsion,
bipartite kind.** -/
theorem sorted_neutral_torsion_of_noSecond (P : PeriodicLift fun x y => ι (B x y))
    (noSecond : ¬ PumpNamed.SecondFormPump ι (sortedExactTables (Matrix.of B) P.period)) :
    ∀ f ∈ PumpNeutral.sortedNeutralUnaries (Matrix.of B) P.period, HasTorsionRatios f := by
  rintro f ⟨d, hd, hf⟩
  have hfR : f ∈ rowTensors (Matrix.of B) 1 := by
    obtain ⟨V, E, _, _, G, hG, -, s, rfl⟩ := hf
    exact ⟨V, E, inferInstance, inferInstance, G, hG, s, rfl⟩
  let v : Fin l → ℂ := fun x => ι (f ![Sum.inl x])
  have twin : ∀ x x', P.rowClass x = P.rowClass x' → v x = v x' := by
    intro x x' hx
    obtain ⟨V, E, _, _, G, -, hdeg, s, rfl⟩ := hf
    have tw := sorted_twin ι P G (Sum.elim (fun _ => 0) s) ![Sum.inl x] ![Sum.inl x']
      (fun i => by fin_cases i; simp [sClass_inl, hx])
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, sPhase_inl, hdeg,
      P.period_dvd_rowPhase _ hd, mul_one] at tw
    exact tw
  have rep : ∀ a, ∃ x, P.rowClass x = a := by
    intro a
    have h := P.row_card a
    have : 0 < Fintype.card {x // P.rowClass x = a} := by rw [h]; exact P.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  choose rp hrp using rep
  let vq : Fin P.order → ℂ := fun a => v (rp a)
  have hvq : ∀ x, v x = vq (P.rowClass x) := fun x => twin _ _ (hrp _).symm
  have hv : HasTorsionRatios v := by
    refine hasTorsionRatios_of_annuli ι _ (sorted_schurClosed P) noSecond v fun k hk => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hFk : (fun x => f x ^ (j + 1)) ∈ rowTensors (Matrix.of B) 1 :=
      OpeningTorsion.sideTensors_pow_one (Matrix.of B) 0 hfR j
    obtain ⟨g, hg, σ, hσ, hconj⟩ := sorted_conj P hFk
    have hX := rowTensors_juxtaposeRev (Matrix.of B) (a := 1) (c := 1) hFk hg
    set X : (Fin 2 → Fin l ⊕ Fin r) → K := fun pins =>
      (fun x => f x ^ (j + 1)) (fun i => pins (Fin.castAdd 1 i)) *
        g (fun j => pins (Fin.natAdd 1 j.rev)) with hXdef
    obtain ⟨m, hm⟩ : ∃ m, P.period = m + 1 := ⟨P.period - 1, by have := P.period_pos; omega⟩
    let w : Fin P.order → ℂ := fun a => vq a ^ (j + 1)
    let Xq : Matrix (Fin P.order) (Fin P.order) ℂ := σ⁻¹ • vecMulVec w (star w)
    have hXq : ∀ s s', ι (X ![Sum.inl s, Sum.inl s']) = Xq (P.rowClass s) (P.rowClass s') := by
      intro s s'
      have e1 : (fun i : Fin 1 => (![Sum.inl s, Sum.inl s'] : Fin 2 → Fin l ⊕ Fin r)
          (Fin.castAdd 1 i)) = ![Sum.inl s] := by funext i; fin_cases i; rfl
      have e2 : (fun i : Fin 1 => (![Sum.inl s, Sum.inl s'] : Fin 2 → Fin l ⊕ Fin r)
          (Fin.natAdd 1 i.rev)) = ![Sum.inl s'] := by funext i; fin_cases i; rfl
      have hg' : ι (g ![Sum.inl s']) = σ⁻¹ * conj (ι (f ![Sum.inl s'] ^ (j + 1))) := by
        rw [hconj, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
      simp only [hXdef, e1, e2, map_mul, hg', map_pow]
      simp only [Xq, w, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
        smul_eq_mul, map_pow]
      rw [show ι (f ![Sum.inl s]) = v s from rfl, show ι (f ![Sum.inl s']) = v s' from rfl,
        hvq s, hvq s']
      ring
    have hread := PumpOne.ann_read ι P m hm Xq hXq
    have hT := PumpOne.mem_ann (Matrix.of B) m hX
    have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
    obtain ⟨psd, diag, row⟩ := annulus_array P w
    set Z := Channel.phi P.core (vecMulVec w (star w)) with hZ
    set n : ℂ := ((P.order * P.rowSize : ℕ) : ℂ) with hn
    have hn0 : n ≠ 0 := by
      rw [hn]; exact_mod_cast Nat.mul_ne_zero P.order_pos.ne' P.rowSize_pos.ne'
    set Y : Matrix (Fin l) (Fin l) ℂ := n • Z.submatrix P.rowClass P.rowClass with hY
    let R : Matrix (Fin l) (Fin l) ℂ :=
      Matrix.of fun x y => ι (PumpOne.ann (Matrix.of B) m X ![Sum.inl x, Sum.inl y])
    have hRY : R = (PumpOne.annConst ι P m * σ⁻¹ * n⁻¹) • Y := by
      ext x y
      simp only [R, Matrix.of_apply, hread, Xq, PumpOne.phi_smul, hY, Matrix.smul_apply,
        Matrix.submatrix_apply, smul_eq_mul]
      field_simp
      rfl
    have hRtw : TwinConstant P.rowClass R := by
      intro x x' y y' hx hy
      simp only [R, Matrix.of_apply, hread, hx, hy]
    have hRreal : RealizedBy ι (sortedExactTables (Matrix.of B) P.period) R :=
      sorted_realizedBy_of_reading P (sortedConnect P) hRtw one_ne_zero hT
        (by ext x y; simp [R])
    have hc0 : PumpOne.annConst ι P m * σ⁻¹ * n⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (PumpOne.annConst_ne_zero ι P m) (inv_ne_zero hσ))
        (inv_ne_zero hn0)
    have hYreal : RealizedBy ι (sortedExactTables (Matrix.of B) P.period) Y := by
      have := realizedBy_smul hRreal (PumpOne.annConst ι P m * σ⁻¹ * n⁻¹)⁻¹
      rwa [hRY, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    have hpow : ∀ y, v y ^ (j + 1) = w (P.rowClass y) := fun y => by rw [hvq]
    refine ⟨Y, hYreal, psd, fun x => ?_, fun x => ?_⟩
    · rw [diag x]
      simp only [hpow]
    · rw [row x]
      simp only [hpow]
  intro p p' hp hp'
  have shape : ∀ p : Fin 1 → Fin l ⊕ Fin r, f p ≠ 0 → ∃ x, p = ![Sum.inl x] := by
    intro p hp
    rcases h0 : p 0 with x | y
    · exact ⟨x, funext fun i => by fin_cases i; simpa using h0⟩
    · exact absurd (PumpOne.eq_zero_of_wrong (Matrix.of B) hfR p 0 (by simp [h0, shoreOf])) hp
  obtain ⟨x, rfl⟩ := shape p hp
  obtain ⟨x', rfl⟩ := shape p' hp'
  have := hv x x' ((map_ne_zero ι).mpr hp) ((map_ne_zero ι).mpr hp')
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp this
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ι.injective ?_⟩
  rw [map_pow, map_div₀, map_one]
  exact hpow

end Sorted

section Ordinary

open SymPlGH.Assembly SymPlGH.Hardness.Sorted SymPlGH.Hardness.Ordinary PlanarHom
open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ}

/-- **Without a pump of the second form, one-terminal values at neutral terminals are torsion,
nonbipartite kind.** The averaging annulus is the physical diamond of the transposed physical
diamond of the gadget of `u^k` beside the conjugate mirror image of its gadget. -/
theorem ordinary_neutral_torsion_of_noSecond (P : Presentation q) (L : OrdLift P)
    (noSecond : ¬ PumpNamed.SecondFormPump P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) L.period)) :
    ∀ f ∈ PumpNeutral.ordinaryNeutralUnaries (Matrix.of P.interaction.table) L.period,
      HasTorsionRatios f := by
  set ι := P.field.complexEmbedding
  rintro f ⟨d, hd, hf⟩
  have hfV := degTensors_mem_values hf
  let v : Fin q → ℂ := fun x => ι (f ![x])
  have twin : ∀ x x', L.rowClass x = L.rowClass x' → v x = v x' := by
    intro x x' hx
    obtain ⟨V, E, _, _, G, -, hdeg, rfl⟩ := hf
    have tw := ordinary_twin ι L G ![x] ![x'] (fun i => by fin_cases i; simpa using hx)
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hdeg,
      L.toPeriodicLift.period_dvd_rowPhase _ hd, mul_one] at tw
    exact tw
  have rep : ∀ a, ∃ x, L.rowClass x = a := by
    intro a
    have h := L.row_card a
    have : 0 < Fintype.card {x // L.rowClass x = a} := by rw [h]; exact L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  choose rp hrp using rep
  let vq : Fin L.order → ℂ := fun a => v (rp a)
  have hvq : ∀ x, v x = vq (L.rowClass x) := fun x => twin _ _ (hrp _).symm
  have hsym : ∀ a b, P.interaction.table a b = P.interaction.table b a := fun a b =>
    ι.injective (ordinary_symm_entry L a b)
  have hv : HasTorsionRatios v := by
    refine hasTorsionRatios_of_annuli ι _ (ordinary_schurClosed L) noSecond v fun k hk => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hFk := OpeningTorsion.pow_mem_orderedBoundaryGraphValues_one _ hfV j
    obtain ⟨g, hg, σ, hσ, hconj⟩ := ordinary_conj L hFk
    have hX := juxtaposeBoundaryTensors_actual _ hFk hg
    set X : (Fin (1 + 1) → Fin q) → P.field.K :=
      juxtaposeBoundaryTensors (fun x => f x ^ (j + 1)) g with hXdef
    let T : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun a b => X ![a, b]
    have hA : Actual P T := planarBinaryGraphValue_of_markedTwo _ X hX
    have hD := actual_physDiamond (L := L) hA
    have hO := actual_physDiamond (L := L) hD.transpose
    obtain ⟨f', hf', u, hu⟩ := actual_marked hO
    obtain ⟨m, hm⟩ : ∃ m, L.period = m + 1 := ⟨L.period - 1, by have := L.period_pos; omega⟩
    let X' : (Fin 2 → Fin q ⊕ Fin q) → P.field.K := fun p =>
      T (Sum.elim id id (p 0)) (Sum.elim id id (p 1))
    let w : Fin L.order → ℂ := fun a => vq a ^ (j + 1)
    let Xq : Matrix (Fin L.order) (Fin L.order) ℂ := σ⁻¹ • vecMulVec w (star w)
    have hXq : ∀ s s', ι (X' ![Sum.inl s, Sum.inl s']) =
        Xq (L.rowClass s) (L.rowClass s') := by
      intro s s'
      have hg' : ι (g ![s']) = σ⁻¹ * conj (ι (f ![s'] ^ (j + 1))) := by
        rw [hconj, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
      have e1 : (![s, s'] : Fin (1 + 1) → Fin q) ∘ Fin.castAdd 1 = ![s] := by
        funext i; fin_cases i; rfl
      have e2 : (![s, s'] : Fin (1 + 1) → Fin q) ∘ Fin.natAdd 1 = ![s'] := by
        funext i; fin_cases i; rfl
      simp only [X', T, X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Sum.elim_inl, id, juxtaposeBoundaryTensors]
      rw [e1, e2, map_mul, hg', map_pow]
      simp only [Xq, w, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
        smul_eq_mul, map_pow]
      rw [show ι (f ![s]) = v s from rfl, show ι (f ![s']) = v s' from rfl, hvq s, hvq s']
      ring
    have hread := PumpOne.ann_read ι L.toPeriodicLift m hm Xq hXq
    have hOann : ∀ x y, physDiamond P L (physDiamond P L T)ᵀ x y =
        PumpOne.ann (Matrix.of P.interaction.table) m X' ![Sum.inl x, Sum.inl y] := by
      intro x y
      rw [PumpOne.ann_apply]
      simp only [physDiamond, Matrix.transpose_apply, Finset.sum_mul]
      have hm' : L.period - 1 = m := by omega
      rw [hm']
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
      simp only [X', Sum.elim_inl, id, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.of_apply, edge]
      rw [hsym z x, hsym z' x, hsym z y, hsym z' y]
      ring
    have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
    obtain ⟨psd, diag, row⟩ := annulus_array L.toPeriodicLift w
    set Z := Channel.phi L.core (vecMulVec w (star w)) with hZ
    set n : ℂ := ((L.order * L.rowSize : ℕ) : ℂ) with hn
    have hn0 : n ≠ 0 := by
      rw [hn]; exact_mod_cast Nat.mul_ne_zero L.order_pos.ne' L.rowSize_pos.ne'
    set Y : Matrix (Fin q) (Fin q) ℂ := n • Z.submatrix L.rowClass L.rowClass with hY
    let R : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of fun x y => ι (physDiamond P L (physDiamond P L T)ᵀ x y)
    have hRval : ∀ x y, R x y =
        PumpOne.annConst ι L.toPeriodicLift m * Channel.phi L.core Xq (L.rowClass x)
          (L.rowClass y) := by
      intro x y
      simp only [R, Matrix.of_apply, hOann]
      exact hread x y
    have hRY : R = (PumpOne.annConst ι L.toPeriodicLift m * σ⁻¹ * n⁻¹) • Y := by
      ext x y
      rw [hRval]
      simp only [Xq, PumpOne.phi_smul, hY, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
      field_simp
      rfl
    have hRtw : TwinConstant L.rowClass R := by
      intro x x' y y' hx hy
      rw [hRval, hRval, hx, hy]
    have hu0 : ι (u : P.field.K) ≠ 0 := (map_ne_zero ι).mpr u.ne_zero
    have hRreal : RealizedBy ι (ordinaryExactTables (Matrix.of P.interaction.table) L.period) R :=
      realizedBy_of_reading L (ordinaryConnect L) hRtw hu0 hf'
        (by ext x y; simp only [R, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hu, map_mul]; rfl)
    have hc0 : PumpOne.annConst ι L.toPeriodicLift m * σ⁻¹ * n⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (PumpOne.annConst_ne_zero ι L.toPeriodicLift m) (inv_ne_zero hσ))
        (inv_ne_zero hn0)
    have hYreal : RealizedBy ι (ordinaryExactTables (Matrix.of P.interaction.table) L.period) Y := by
      have := realizedBy_smul hRreal (PumpOne.annConst ι L.toPeriodicLift m * σ⁻¹ * n⁻¹)⁻¹
      rwa [hRY, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    have hpow : ∀ y, v y ^ (j + 1) = w (L.rowClass y) := fun y => by rw [hvq]
    refine ⟨Y, hYreal, psd, fun x => ?_, fun x => ?_⟩
    · rw [diag x]
      simp only [hpow]
    · rw [row x]
      simp only [hpow]
  intro p p' hp hp'
  have shape : ∀ p : Fin 1 → Fin q, p = ![p 0] := fun p => funext fun i => by fin_cases i; rfl
  rw [shape p] at hp ⊢
  rw [shape p'] at hp' ⊢
  have := hv (p 0) (p' 0) ((map_ne_zero ι).mpr hp) ((map_ne_zero ι).mpr hp')
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp this
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ι.injective ?_⟩
  rw [map_pow, map_div₀, map_one]
  exact hpow

end Ordinary

section Edge

open SymPlGH.Assembly

/-- Without a pump of the second form, every one-terminal value at a neutral terminal is
torsion. -/
theorem neutralUnaryTest_of_not_secondFormPump (S : EdgeProblem) (h : S.IsSheet)
    (hn : ¬ S.SecondFormPumpOf h) : S.NeutralUnaryTest h := by
  cases S with
  | ordinary P => exact ordinary_neutral_torsion_of_noSecond P (Classical.choice h) hn
  | sorted F B => exact sorted_neutral_torsion_of_noSecond (Classical.choice h) hn

/-- A pump of the second form is a pump. -/
theorem hasPump_of_secondFormPumpOf (S : EdgeProblem) (h : S.IsSheet)
    (hs : S.SecondFormPumpOf h) : S.HasPump := by
  have key : ∀ {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
      (Ex : Set (Matrix C C K)), PumpNamed.SecondFormPump ι Ex → PumpType.HasPump ι Ex := by
    intro C K _ _ _ ι Ex hs
    obtain ⟨N, pump, ⟨t, ht, c, hc⟩, -⟩ := hs
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply PumpNeutral.isPump_ne_zero pump
      ext x y
      have := congrFun (congrFun hc x) y
      simpa using this
    refine ⟨t, ht, N, c⁻¹, inv_ne_zero hc0, pump, ?_⟩
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  cases S with
  | ordinary P => exact ⟨Classical.choice h, key _ _ hs⟩
  | sorted F B => exact ⟨Classical.choice h, key _ _ hs⟩

/-- **If some one-terminal value is not torsion, then there is a pump**, and one that is a
nonzero multiple of `F ∘ F̄` for a two-terminal value `F` which is a complex multiple of a
positive semidefinite matrix (Section 26, the step before Theorem 26.7). The one-terminal values
are those of the chosen side, at terminals of any degree. -/
theorem pump_of_oneTerminal_nonTorsion (S : EdgeProblem) (h : S.IsSheet)
    (bad : ¬ S.UnaryTest) : S.HasPump ∧ S.SecondFormPumpOf h := by
  have hs : S.SecondFormPumpOf h := by
    by_contra hn
    exact bad (S.unaryTest_of_neutralUnaryTest h (neutralUnaryTest_of_not_secondFormPump S h hn))
  exact ⟨hasPump_of_secondFormPumpOf S h hs, hs⟩

/-- Without a pump every one-terminal value of the chosen side is torsion (the contrapositive
of `pump_of_oneTerminal_nonTorsion`). -/
theorem unaryTest_of_not_hasPump (S : EdgeProblem) (h : S.IsSheet) (hn : ¬ S.HasPump) :
    S.UnaryTest := by
  by_contra bad
  exact hn (pump_of_oneTerminal_nonTorsion S h bad).1

end Edge

end SymPlGH.Paper.Section26
