module

public import SymPlGH.Hardness.Ordinary.DiamondPump
public import SymPlGH.Problem.OppositeDiamond

/-!
# The diamond of a nonnegative positive semidefinite matrix: entries and partitions

Lemma 9.7(iv) of the paper. Let `H` be a complex matrix with unimodular entries and orthogonal
rows and columns, and `Y ≠ 0` a real matrix with nonnegative entries that is positive
semidefinite and whose nonzero diagonal entries are equal. Then:

* the diamond `Δ(Y)` (`realDiam H Y`) has no zero row (`realDiam_row_ne_zero`);
* if every entry of `Δ(Y)` is `0` or the sum `σ` of the entries of `Y`, then `Y` is a positive
  multiple of the indicator of a partition of the set `{y | Y(y, y) ≠ 0}` into classes of one
  size, and zero outside that set (`flat_of_diam_entries`, `diamondEntries_partition`);
* this hypothesis holds when `Δ(Y)` is a multiple of a projection (`diam_entries_of_flat`);
  hence `Δ(Y)` is a multiple of a projection only if `Y` is (`flat_of_diam_flat`).

`diamondEntries_partition` collects the clause. The partition is given by the classes
`cls a = {b | Y(a, b) ≠ 0}`: they contain `a` when `Y(a, a) ≠ 0`, consist of such points, any two
of them are equal or disjoint, and all have one size. The same statements hold for the real
opposite diamond of a complex Hadamard matrix (`realOppositeDiamond_eq_realDiam`,
`oppositeDiamondEntries_partition`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The live diagonal of a nonzero positive semidefinite matrix: some diagonal entry is not zero. -/
theorem exists_diag_ne_zero_of_posSemidef {X : Matrix n n ℝ} (hX : X.PosSemidef) (hne : X ≠ 0) :
    ∃ a, X a a ≠ 0 := by
  by_contra! h
  exact hne (Matrix.ext fun a b => psd_eq_zero_of_diag hX (h a) b)

/-- **The diamond has no zero row** (Lemma 9.7(iv), first assertion): its diagonal is the sum of the
entries of `Y`, which is positive. -/
theorem realDiam_row_ne_zero (hu : Unimodular H) {X : Matrix n n ℝ} (hX : X.PosSemidef)
    (nn : ∀ a b, 0 ≤ X a b) (hne : X ≠ 0) (i : n) : ∃ j, realDiam H X i j ≠ 0 := by
  obtain ⟨a0, ha0⟩ := exists_diag_ne_zero_of_posSemidef hX hne
  refine ⟨i, ?_⟩
  rw [diam_diag hu X i]
  have h1 : X a0 a0 ≤ ∑ d, X a0 d :=
    Finset.single_le_sum (fun d _ => nn a0 d) (Finset.mem_univ a0)
  have h2 : ∑ d, X a0 d ≤ ∑ c, ∑ d, X c d :=
    Finset.single_le_sum (f := fun c => ∑ d, X c d)
      (fun c _ => Finset.sum_nonneg fun d _ => nn c d) (Finset.mem_univ a0)
  have : 0 < X a0 a0 := lt_of_le_of_ne (nn a0 a0) (Ne.symm ha0)
  linarith

/-- **A flat diamond has the entries `0` and `σ`**: if `Δ(Y)` is a multiple of an idempotent, each of
its entries is `0` or the sum of the entries of `Y`. -/
theorem diam_entries_of_flat (hu : Unimodular H) (hr : RowOrth H)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (nn : ∀ a b, 0 ≤ X a b) {a0 : n} (ha0 : X a0 a0 ≠ 0)
    {lam : ℝ} (hflat : realDiam H X * realDiam H X = lam • realDiam H X) :
    ∀ i j, realDiam H X i j = 0 ∨ realDiam H X i j = ∑ c, ∑ d, X c d := by
  classical
  set D := realDiam H X with hD
  set σ := ∑ c, ∑ d, X c d with hσdef
  set τ := ∑ c, X c c with hτdef
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN : 0 < N := by
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨a0⟩
    rw [hNdef]; exact_mod_cast this
  have hτ : 0 < τ := by
    have : X a0 a0 ≤ τ := Finset.single_le_sum (fun a _ => nn a a) (Finset.mem_univ a0)
    have h0 : 0 < X a0 a0 := lt_of_le_of_ne (nn a0 a0) (Ne.symm ha0)
    linarith
  have hDpsd : D.PosSemidef := diam_posSemidef nn
  have hDnn : ∀ i j, 0 ≤ D i j := fun i j => diam_nonneg hX i j
  have hDdiag : ∀ i, D i i = σ := fun i => diam_diag hu X i
  have hDrow : ∀ i, ∑ j, D i j = N * τ := fun i => diam_rowSum hr hu X i
  have hDsymm : ∀ i j, D j i = D i j := fun i j => diam_symm X i j
  have hσ0 : 0 ≤ σ := by rw [← hDdiag a0]; exact hDnn _ _
  have hlam : lam = N * τ := by
    have e1 : ∑ j, (D * D) a0 j = (N * τ) * (N * τ) := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hDrow, ← Finset.sum_mul, hDrow]
    have e2 : ∑ j, (D * D) a0 j = lam * (N * τ) := by
      rw [hflat]; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hDrow]
    have hNτ : N * τ ≠ 0 := (mul_pos hN hτ).ne'
    exact mul_right_cancel₀ hNτ (e2.symm.trans e1)
  have hDle : ∀ i j, D i j ≤ σ := fun i j =>
    psd_entry_le hDpsd hσ0 (fun a => Or.inr (hDdiag a)) i j
  intro i
  have hsq : ∑ k, D i k * (σ - D i k) = 0 := by
    have e := congrFun (congrFun hflat i) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hDdiag] at e
    have e' : ∑ k, D i k * D i k = lam * σ := by
      rw [← e]; exact Finset.sum_congr rfl fun k _ => by rw [hDsymm i k]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hDrow, e', hlam]
    ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hDnn i k) (sub_nonneg.mpr (hDle i k)))).mp hsq
  intro j
  rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- **Diamond entries `0` or `σ` give a partition** (Lemma 9.7(iv), middle assertion, in the form of
its proof): if the nonzero diagonal entries of a nonnegative positive semidefinite `Y` are one
number `c0 > 0` and every entry of `Δ(Y)` is `0` or the sum of the entries of `Y`, then every entry of
`Y` is `0` or `c0`, and every column `b` with `Y(b, b) ≠ 0` has the same number `k > 0` of nonzero
entries. -/
theorem flat_of_diam_entries (hu : Unimodular H) (hr : RowOrth H) (hcol : ColOrth H)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (nn : ∀ a b, 0 ≤ X a b) {c0 : ℝ} (hc0 : 0 < c0)
    (hcd : ∀ a, X a a = 0 ∨ X a a = c0) {a0 : n} (ha0 : X a0 a0 ≠ 0)
    (hvals : ∀ i j, realDiam H X i j = 0 ∨ realDiam H X i j = ∑ c, ∑ d, X c d) :
    (∀ a b, X a b = 0 ∨ X a b = c0) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ b, X b b ≠ 0 →
        (Finset.univ.filter fun a => X a b ≠ 0).card = k := by
  classical
  set D := realDiam H X with hD
  set σ := ∑ c, ∑ d, X c d with hσdef
  set τ := ∑ c, X c c with hτdef
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN : 0 < N := by
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨a0⟩
    rw [hNdef]; exact_mod_cast this
  have hdiagX : ∀ a, 0 ≤ X a a := fun a => nn a a
  have hτ : 0 < τ := by
    have : X a0 a0 ≤ τ := Finset.single_le_sum (fun a _ => hdiagX a) (Finset.mem_univ a0)
    have h0 : 0 < X a0 a0 := lt_of_le_of_ne (hdiagX a0) (Ne.symm ha0)
    linarith
  have hDrow : ∀ i, ∑ j, D i j = N * τ := fun i => diam_rowSum hr hu X i
  -- a full entry forces equal phases on the support of `X`
  have hphase : ∀ i j, D i j = σ → ∀ a b, X a b ≠ 0 → diamV H a b i = diamV H a b j := by
    intro i j hij a b hab
    have hzero : ∑ c, ∑ d, X c d * (1 - (diamW H i j c * conj (diamW H i j d)).re) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [← hσdef]
      have : D i j = ∑ c, ∑ d, X c d * (diamW H i j c * conj (diamW H i j d)).re := rfl
      rw [← this, hij, sub_self]
    have hle1 : ∀ c d, (diamW H i j c * conj (diamW H i j d)).re ≤ 1 := fun c d =>
      re_le_one_of_unit (prod_unit (diamW_norm hu i j c) (diamW_norm hu i j d))
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (nn c d) (sub_nonneg.mpr (hle1 c d)))).mp hzero a (Finset.mem_univ a)
    have hab' := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
      mul_nonneg (nn a d) (sub_nonneg.mpr (hle1 a d)))).mp hinner b (Finset.mem_univ b)
    have hre : (diamW H i j a * conj (diamW H i j b)).re = 1 := by
      rcases mul_eq_zero.mp hab' with h | h
      · exact absurd h hab
      · linarith
    have h1 := eq_one_of_re_eq_one (prod_unit (diamW_norm hu i j a) (diamW_norm hu i j b)) hre
    rw [diamW_mul_conj] at h1
    have hu' := diamV_unit hu a b j
    calc diamV H a b i = diamV H a b i * conj (diamV H a b j) * diamV H a b j := by
          rw [mul_assoc, hu', mul_one]
      _ = diamV H a b j := by rw [h1, one_mul]
  -- the full set of the row `a0`
  set S := Finset.univ.filter fun j => D a0 j = σ with hS
  have hSrow : σ * S.card = N * τ := by
    rw [← hDrow a0, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => D a0 j = σ)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ D a0 j = σ), D a0 j = 0 :=
      Finset.sum_eq_zero fun j hj => ((hvals a0 j).resolve_right (Finset.mem_filter.mp hj).2)
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]; simp
  set e : ℝ := (S.card : ℝ) with he
  have hepos : 0 < e := by
    have : σ * e = N * τ := hSrow
    rcases (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card).lt_or_eq with h | h
    · exact h
    · rw [← he] at h; rw [← h, mul_zero] at this; nlinarith [mul_pos hN hτ]
  -- the support of a column
  set R : n → Finset n := fun b => Finset.univ.filter fun a => X a b ≠ 0 with hR
  have hRbound : ∀ b, ((R b).card : ℝ) * e ≤ N := by
    intro b
    have htot := sum_normSq_diamV hu hcol b S
    have hon : ∀ a ∈ R b, Complex.normSq (∑ j ∈ S, diamV H a b j) = e ^ 2 := by
      intro a ha
      have hab : X a b ≠ 0 := (Finset.mem_filter.mp ha).2
      have hconst : ∑ j ∈ S, diamV H a b j = e * diamV H a b a0 := by
        rw [he, Complex.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (hphase a0 j (Finset.mem_filter.mp hj).2 a b hab).symm
      rw [hconst, Complex.normSq_mul, Complex.normSq_ofReal]
      have h1 : Complex.normSq (diamV H a b a0) = 1 := by
        rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]
        simpa using diamV_unit hu a b a0
      rw [h1]; ring
    have hsub : ∑ a ∈ R b, Complex.normSq (∑ j ∈ S, diamV H a b j) ≤
        ∑ a, Complex.normSq (∑ j ∈ S, diamV H a b j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => Complex.normSq_nonneg _)
    rw [Finset.sum_congr rfl hon, Finset.sum_const, nsmul_eq_mul, htot] at hsub
    have : ((R b).card : ℝ) * e * e ≤ N * e := by rw [← he] at hsub; nlinarith
    exact le_of_mul_le_mul_right this hepos
  have hXle : ∀ a b, X a b ≤ c0 := psd_entry_le hX hc0.le hcd
  have hcolzero : ∀ b, X b b = 0 → ∀ a, X a b = 0 := fun b hb a => by
    rw [← psd_symm hX]; exact psd_eq_zero_of_diag hX hb a
  have hcolle : ∀ b, ∑ a, X a b ≤ c0 * (R b).card := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => X a b ≠ 0)]
    have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ X a b ≠ 0), X a b = 0 :=
      Finset.sum_eq_zero fun a ha => not_not.mp (Finset.mem_filter.mp ha).2
    rw [h2, add_zero, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => hXle a b
  have hfg : ∀ b, (∑ a, X a b) * e ≤ N * X b b := by
    intro b
    rcases hcd b with h0 | h0
    · rw [Finset.sum_eq_zero fun a _ => hcolzero b h0 a, h0]; simp
    · rw [h0]
      calc (∑ a, X a b) * e ≤ c0 * (R b).card * e := mul_le_mul_of_nonneg_right (hcolle b) hepos.le
        _ = c0 * ((R b).card * e) := by ring
        _ ≤ c0 * N := mul_le_mul_of_nonneg_left (hRbound b) hc0.le
        _ = N * c0 := by ring
  have hsum : ∑ b, (∑ a, X a b) * e = ∑ b, N * X b b := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm, ← hσdef, ← hτdef]
    linarith [hSrow]
  have hfg_eq := (Finset.sum_eq_sum_iff_of_le fun b _ => hfg b).mp hsum
  have hlive : ∀ b, X b b = c0 → (∑ a, X a b) = c0 * (R b).card ∧ ((R b).card : ℝ) * e = N := by
    intro b hb
    have h1 := hfg_eq b (Finset.mem_univ b)
    rw [hb] at h1
    have h2 := hcolle b
    have h3 := hRbound b
    have key : c0 * N ≤ c0 * ((R b).card * e) := by
      calc c0 * N = (∑ a, X a b) * e := by rw [h1]; ring
        _ ≤ c0 * (R b).card * e := mul_le_mul_of_nonneg_right h2 hepos.le
        _ = _ := by ring
    have h4 : ((R b).card : ℝ) * e = N := le_antisymm h3 (le_of_mul_le_mul_left key hc0)
    refine ⟨?_, h4⟩
    have : (∑ a, X a b) * e = c0 * (R b).card * e := by rw [h1, mul_assoc, h4]; ring
    exact mul_right_cancel₀ hepos.ne' this
  have hvalsX : ∀ a b, X a b = 0 ∨ X a b = c0 := by
    intro a b
    by_cases hab : X a b = 0
    · exact Or.inl hab
    right
    have hb : X b b = c0 := by
      rcases hcd b with h0 | h0
      · exact absurd (hcolzero b h0 a) hab
      · exact h0
    have heq := (hlive b hb).1
    have hzero : ∑ a ∈ R b, (c0 - X a b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ∑ a ∈ R b, X a b = ∑ a, X a b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => X a b ≠ 0)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun a => ¬ X a b ≠ 0))
          fun a ha => not_not.mp (Finset.mem_filter.mp ha).2, add_zero]
      rw [this, heq]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.mpr (hXle a b)).mp hzero a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
    linarith
  have hlive0 : X a0 a0 = c0 := (hcd a0).resolve_left ha0
  refine ⟨hvalsX, (R a0).card, ?_, fun b hb => ?_⟩
  · exact Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
  · have h1 := (hlive b ((hcd b).resolve_left hb)).2
    have h2 := (hlive a0 hlive0).2
    have : ((R b).card : ℝ) = (R a0).card :=
      mul_right_cancel₀ hepos.ne' (h1.trans h2.symm)
    exact_mod_cast this

/-- **Lemma 9.7(iv)**, all assertions. Let `H` have unimodular entries and orthogonal rows and
columns, and let `Y ≠ 0` be positive semidefinite with nonnegative entries and equal nonzero
diagonal entries. Then the diamond `Δ(Y)` has no zero row. If every entry of `Δ(Y)` is `0` or the
sum of the entries of `Y`, then there are a number `c > 0`, a size `k`, and classes `cls a` such
that `Y(a, b) = c` when `Y(a, a) ≠ 0` and `b ∈ cls a`, and `Y(a, b) = 0` otherwise; for every `a` with
`Y(a, a) ≠ 0` the class `cls a` contains `a`, has `k` elements, and every `b` in it has
`Y(b, b) ≠ 0` and the same class. So `Y` is `c` times the indicator of a partition, into classes of
one size, of the set of the `y` with `Y(y, y) ≠ 0`, and zero outside that set. When `Δ(Y)` is a
multiple of a projection, its entries are `0` or the sum of the entries of `Y`; and then `Y` is a
multiple of a projection. -/
theorem diamondEntries_partition (hu : Unimodular H) (hr : RowOrth H) (hcol : ColOrth H)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (nn : ∀ a b, 0 ≤ X a b) (hne : X ≠ 0)
    (hdiag : ∀ a b, X a a ≠ 0 → X b b ≠ 0 → X a a = X b b) :
    (∀ i, ∃ j, realDiam H X i j ≠ 0) ∧
    ((∀ i j, realDiam H X i j = 0 ∨ realDiam H X i j = ∑ c, ∑ d, X c d) →
      ∃ c : ℝ, 0 < c ∧ ∃ (cls : n → Finset n) (k : ℕ),
        (∀ a b, X a b = if X a a ≠ 0 ∧ b ∈ cls a then c else 0) ∧
        ∀ a, X a a ≠ 0 → a ∈ cls a ∧ (cls a).card = k ∧
          ∀ b ∈ cls a, X b b ≠ 0 ∧ cls b = cls a) ∧
    (∀ lam : ℝ, realDiam H X * realDiam H X = lam • realDiam H X →
      (∀ i j, realDiam H X i j = 0 ∨ realDiam H X i j = ∑ c, ∑ d, X c d) ∧
        ∃ s : ℝ, X * X = s • X) := by
  classical
  obtain ⟨a0, ha0⟩ := exists_diag_ne_zero_of_posSemidef hX hne
  set c0 := X a0 a0 with hc0def
  have hc0 : 0 < c0 := lt_of_le_of_ne (nn a0 a0) (Ne.symm ha0)
  have hcd : ∀ a, X a a = 0 ∨ X a a = c0 := fun a => by
    by_cases h : X a a = 0
    · exact Or.inl h
    · exact Or.inr (hdiag a a0 h ha0)
  refine ⟨realDiam_row_ne_zero hu hX nn hne, fun hvals => ?_, fun lam hflat =>
    ⟨diam_entries_of_flat hu hr hX nn ha0 hflat,
      flat_of_diam_flat hu hr hcol hX nn hc0 hcd ha0 hflat⟩⟩
  obtain ⟨hvalsX, k, -, hcard⟩ := flat_of_diam_entries hu hr hcol hX nn hc0 hcd ha0 hvals
  let cls : n → Finset n := fun a => Finset.univ.filter fun b => X a b ≠ 0
  have hlive : ∀ {u v : n}, X u v ≠ 0 → X u u ≠ 0 := fun {u v} huv hu0 =>
    huv (psd_eq_zero_of_diag hX hu0 v)
  have hfull : ∀ {u v : n}, X u v ≠ 0 → X u v = c0 := fun {u v} h => (hvalsX u v).resolve_left h
  have htrans : ∀ {a d b : n}, X a d ≠ 0 → X d b ≠ 0 → X a b ≠ 0 := by
    intro a d b h1 h2
    have := psd_trans hX hc0 hcd hvalsX (hfull h1) (hfull h2)
    rw [this]; exact hc0.ne'
  have hsymm : ∀ {a b : n}, X a b ≠ 0 → X b a ≠ 0 := fun {a b} h => by
    rwa [psd_symm hX]
  refine ⟨c0, hc0, cls, k, fun a b => ?_, fun a ha => ⟨?_, ?_, fun b hb => ?_⟩⟩
  · by_cases hab : X a b = 0
    · rw [hab]
      split_ifs with h
      · exact absurd (Finset.mem_filter.mp h.2).2 (by simp [hab])
      · rfl
    · have hin : b ∈ cls a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [ite_eq_left ⟨hlive hab, hin⟩]; exact hfull hab
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · rw [← hcard a ha]
    congr 1
    ext b
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hsymm, hsymm⟩
  · have hab : X a b ≠ 0 := (Finset.mem_filter.mp hb).2
    refine ⟨hlive (hsymm hab), ?_⟩
    ext d
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => htrans hab h, fun h => htrans (hsymm hab) h⟩

/-! ### The opposite diamond of a complex Hadamard matrix -/

theorem unimodular_of_isHadamard (hadamard : H.IsHadamard) : Unimodular H := fun c i =>
  Unitary.star_mul_self_of_mem (hadamard.apply_mem c i)

theorem rowOrth_of_isHadamard (hadamard : H.IsHadamard) : RowOrth H := by
  intro c d
  have h := congrArg (fun M : Matrix n n ℂ => M c d) hadamard.mul_conjTranspose
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, RCLike.star_def] using h

theorem colOrth_of_isHadamard (hadamard : H.IsHadamard) : ColOrth H := by
  intro i j
  have h := congrArg (fun M : Matrix n n ℂ => M j i) hadamard.conjTranspose_mul
  have h' : ∑ a, conj (H a j) * H a i = if j = i then (Fintype.card n : ℂ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, RCLike.star_def] using h
  rw [show (if i = j then (Fintype.card n : ℂ) else 0) = if j = i then (Fintype.card n : ℂ) else 0
    from by by_cases h : i = j <;> simp [h, eq_comm], ← h']
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The real opposite diamond of the library is the diamond `Δ`. -/
theorem realOppositeDiamond_eq_realDiam (S : Matrix n n ℝ) :
    SymPlGH.TwoSorted.realOppositeDiamond H S = realDiam H S := by
  ext i j
  simp only [SymPlGH.TwoSorted.realOppositeDiamond, SymPlGH.TwoSorted.oppositeDiamond_apply,
    realDiam, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]
  congr 2
  simp only [diamW, star_mul, map_mul, Complex.conj_conj, RCLike.star_def]
  ring

/-- **Lemma 9.7(iv)** for the real opposite diamond of a complex Hadamard matrix. -/
theorem oppositeDiamondEntries_partition (hadamard : H.IsHadamard)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (nn : ∀ a b, 0 ≤ X a b) (hne : X ≠ 0)
    (hdiag : ∀ a b, X a a ≠ 0 → X b b ≠ 0 → X a a = X b b)
    (hvals : ∀ i j, SymPlGH.TwoSorted.realOppositeDiamond H X i j = 0 ∨
      SymPlGH.TwoSorted.realOppositeDiamond H X i j = ∑ c, ∑ d, X c d) :
    ∃ c : ℝ, 0 < c ∧ ∃ (cls : n → Finset n) (k : ℕ),
      (∀ a b, X a b = if X a a ≠ 0 ∧ b ∈ cls a then c else 0) ∧
      ∀ a, X a a ≠ 0 → a ∈ cls a ∧ (cls a).card = k ∧
        ∀ b ∈ cls a, X b b ≠ 0 ∧ cls b = cls a := by
  rw [realOppositeDiamond_eq_realDiam] at hvals
  exact (diamondEntries_partition (unimodular_of_isHadamard hadamard)
    (rowOrth_of_isHadamard hadamard) (colOrth_of_isHadamard hadamard) hX nn hne hdiag).2.1 hvals

end SymPlGH.Hardness.Ordinary
