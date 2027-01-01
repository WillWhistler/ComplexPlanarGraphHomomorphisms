module

public import SymPlGH.Paper.Section45EmbeddingDefs
/-!
# Lemma 45.3 with its bound

`lemma_45_3_bound`: the function `boundedEmbedding` is total and computable; at every code it
returns descriptions of the real and imaginary parts of the images of the basis under one
embedding of the field in `ℂ`; it returns `none` at every list which has not the format of a code
or whose system has no solution; every description that it returns consists of a polynomial of
degree at most `2n²` (a list of at most `2n² + 1` coefficients), the absolute values of whose
coefficients have a sum of at most `(2r + 4n²v)^(2n²)`, and of the interval from `(k - 1)/n_emb`
to `(k + 1)/n_emb` for an integer `k` with `|k| ≤ nv n_emb`; and it finds the descriptions among
the `(2nv n_emb + 1)^(2n)` lists `candidates c`, which are computed from the input beforehand.

The proof is that of Section 45: the numbers of a solution are eigenvalues of the integer
matrices `A_i` and `A'_i` (`charpoly_re`, `charpoly_im`), so polynomials that pass the test exist; the
roots of a polynomial that passes are bounded by its coefficients and two different real roots of
it are at distance at least `2/n_emb` (`norm_le_of_coeffBound`, `one_le_sep`); the parts of a solution have
absolute value at most `nv`; so the interval of `k = ⌊n_emb x⌋` isolates `x`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EmbeddingBound

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.MatrixCode (toRat)
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-! ### Arithmetic -/

/-- The bound that makes the intervals isolate the roots. -/
theorem sep_arith {n r v N : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hv : 1 ≤ v) (hN : N ≤ 2 * n ^ 2) :
    16 * r ^ 2 * (8 * N * (2 * n * v)) ^ (N * (N - 1)) ≤
      ((2 * n ^ 2) ^ (2 * n ^ 2) * (2 * r + 4 * n ^ 2 * v) ^ (4 * n ^ 4)) ^ 2 := by
  set ρ := 2 * r + 4 * n ^ 2 * v with hρ
  have hρ2 : 2 ≤ ρ := by nlinarith
  have h1 : 8 * N * (2 * n * v) ≤ ρ ^ 2 := by
    have hn2 : 2 * n ≤ n ^ 2 * v + r := by
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 1 := by omega
        subst this; nlinarith
      · nlinarith
    calc 8 * N * (2 * n * v) ≤ 8 * (2 * n ^ 2) * (2 * n * v) := by gcongr
      _ = 16 * n ^ 2 * v * (2 * n) := by ring
      _ ≤ 16 * n ^ 2 * v * (n ^ 2 * v + r) := by gcongr
      _ ≤ ρ ^ 2 := by rw [hρ]; nlinarith [Nat.zero_le (r * r)]
  have h2 : 16 * r ^ 2 ≤ ρ ^ 4 := by
    have : 4 * r ≤ ρ ^ 2 := by nlinarith
    calc 16 * r ^ 2 = (4 * r) ^ 2 := by ring
      _ ≤ (ρ ^ 2) ^ 2 := by gcongr
      _ = ρ ^ 4 := by ring
  have hK : 4 + 2 * (N * (N - 1)) ≤ 8 * n ^ 4 := by
    have hm : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
      omega
    · have hNz : (N : ℤ) ≤ 2 * (n : ℤ) ^ 2 := by exact_mod_cast hN
      zify [h0]
      have hm' : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hm
      have h1' : (0 : ℤ) ≤ 2 * (n : ℤ) ^ 2 - N := by linarith
      have h2' : (0 : ℤ) ≤ 2 * (n : ℤ) ^ 2 + N - 1 := by
        have : (1 : ℤ) ≤ N := by exact_mod_cast h0
        linarith
      nlinarith [mul_nonneg h1' h2']
  calc 16 * r ^ 2 * (8 * N * (2 * n * v)) ^ (N * (N - 1))
      ≤ ρ ^ 4 * (ρ ^ 2) ^ (N * (N - 1)) := by gcongr
    _ = ρ ^ (4 + 2 * (N * (N - 1))) := by rw [← pow_mul, ← pow_add]
    _ ≤ ρ ^ (8 * n ^ 4) := Nat.pow_le_pow_right (by omega) hK
    _ = 1 * ρ ^ (4 * n ^ 4) * ρ ^ (4 * n ^ 4) := by rw [one_mul, ← pow_add]; ring_nf
    _ ≤ ((2 * n ^ 2) ^ (2 * n ^ 2) * ρ ^ (4 * n ^ 4)) ^ 2 := by
        rw [mul_pow, sq (ρ ^ (4 * n ^ 4))]
        have : 1 ≤ ((2 * n ^ 2) ^ (2 * n ^ 2)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith [Nat.zero_le (ρ ^ (4 * n ^ 4))]

/-! ### The numbers `r`, `W` and `v` -/

variable (c : Code)

theorem lcmStep_def (a : ℕ) (t : ℕ × ℕ × ℕ) :
    lcmStep c (a, t) = Nat.lcm a (codeTab c t.1 t.2.1 t.2.2).den := rfl

theorem maxStep_def (a : ℕ) (t : ℕ × ℕ × ℕ) :
    maxStep c (a, t) = max a (codeW c t.1 t.2.1 t.2.2).natAbs := rfl

theorem foldR_spec (l : List (ℕ × ℕ × ℕ)) (a : ℕ) :
    a ∣ l.foldl (fun a t => lcmStep c (a, t)) a ∧
      ∀ t ∈ l, (codeTab c t.1 t.2.1 t.2.2).den ∣ l.foldl (fun a t => lcmStep c (a, t)) a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (lcmStep c (a, x))
    rw [lcmStep_def] at h1 h2 ⊢
    exact ⟨(Nat.dvd_lcm_left _ _).trans h1, (Nat.dvd_lcm_right _ _).trans h1, h2⟩

theorem foldR_least (l : List (ℕ × ℕ × ℕ)) (a M : ℕ) (ha : a ∣ M)
    (hM : ∀ t ∈ l, (codeTab c t.1 t.2.1 t.2.2).den ∣ M) :
    l.foldl (fun a t => lcmStep c (a, t)) a ∣ M := by
  induction l generalizing a with
  | nil => simpa
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ fun t ht => hM t (List.mem_cons_of_mem _ ht)
    rw [lcmStep_def]
    exact Nat.lcm_dvd ha (hM x List.mem_cons_self)

theorem foldR_pos (l : List (ℕ × ℕ × ℕ)) (a : ℕ) (ha : 0 < a) :
    0 < l.foldl (fun a t => lcmStep c (a, t)) a := by
  induction l generalizing a with
  | nil => simpa
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (by rw [lcmStep_def]; exact Nat.lcm_pos ha (Rat.den_pos _))

theorem foldV_spec (l : List (ℕ × ℕ × ℕ)) (a : ℕ) :
    a ≤ l.foldl (fun a t => maxStep c (a, t)) a ∧
      ∀ t ∈ l, (codeW c t.1 t.2.1 t.2.2).natAbs ≤ l.foldl (fun a t => maxStep c (a, t)) a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (maxStep c (a, x))
    rw [maxStep_def] at h1 h2 ⊢
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

theorem foldV_attained (l : List (ℕ × ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun a t => maxStep c (a, t)) a = a ∨
      ∃ t ∈ l, l.foldl (fun a t => maxStep c (a, t)) a = (codeW c t.1 t.2.1 t.2.2).natAbs := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (maxStep c (a, x)) with h | ⟨t, ht, h⟩
    · rw [h, maxStep_def]
      rcases le_total a (codeW c x.1 x.2.1 x.2.2).natAbs with h' | h'
      · exact Or.inr ⟨x, List.mem_cons_self, max_eq_right h'⟩
      · exact Or.inl (max_eq_left h')
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

theorem codeR_pos : 0 < codeR c := foldR_pos c _ _ one_pos

theorem den_dvd_codeR {i j l : ℕ} (hi : i < codeDeg c) (hj : j < codeDeg c) (hl : l < codeDeg c) :
    (codeTab c i j l).den ∣ codeR c :=
  (foldR_spec c _ 1).2 (i, j, l) (mem_triples.2 ⟨hi, hj, hl⟩)

theorem codeV_pos : 1 ≤ codeV c := (foldV_spec c _ 1).1

theorem natAbs_codeW_le {i j l : ℕ} (hi : i < codeDeg c) (hj : j < codeDeg c) (hl : l < codeDeg c) :
    (codeW c i j l).natAbs ≤ codeV c :=
  (foldV_spec c _ 1).2 (i, j, l) (mem_triples.2 ⟨hi, hj, hl⟩)

theorem codeW_cast {i j l : ℕ} (hi : i < codeDeg c) (hj : j < codeDeg c) (hl : l < codeDeg c) :
    (codeW c i j l : ℚ) = codeR c * codeTab c i j l := by
  have hd := den_dvd_codeR c hi hj hl
  unfold codeW
  rw [Int.cast_mul, Int.cast_natCast,
    Nat.cast_div hd (by exact_mod_cast (codeTab c i j l).den_pos.ne')]
  conv_rhs => rw [← Rat.num_div_den (codeTab c i j l)]
  field_simp
  try ring

/-- An integer multiple of a rational number is an integer exactly when the denominator divides
it. -/
theorem den_mul_eq_one_iff (r : ℕ) (q : ℚ) : ((r : ℚ) * q).den = 1 ↔ q.den ∣ r := by
  constructor
  · intro h
    have e : ((((r : ℚ) * q).num : ℤ) : ℚ) = (r : ℚ) * q := (Rat.den_eq_one_iff _).1 h
    have e2 : ((r : ℤ) * q.num : ℚ) = (((r : ℚ) * q).num * q.den : ℤ) := by
      push_cast
      rw [e, mul_assoc, Rat.mul_den_eq_num]
    have e3 : (r : ℤ) * q.num = ((r : ℚ) * q).num * q.den := by exact_mod_cast e2
    have hdvd : (q.den : ℤ) ∣ (r : ℤ) * q.num := ⟨_, by rw [e3, mul_comm]⟩
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hdvd
    exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_right hdvd
  · rintro ⟨t, rfl⟩
    have : ((q.den * t : ℕ) : ℚ) * q = ((t * q.num : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    rw [this]
    exact Rat.den_intCast _

/-- **`r` is the least positive integer for which every `r c_{ij}^l` is an integer.** -/
theorem codeR_isLeast : IsLeast {r : ℕ | 0 < r ∧ ∀ i < codeDeg c, ∀ j < codeDeg c, ∀ l < codeDeg c,
    ((r : ℚ) * codeTab c i j l).den = 1} (codeR c) := by
  refine ⟨⟨codeR_pos c, fun i hi j hj l hl => (den_mul_eq_one_iff _ _).2 (den_dvd_codeR c hi hj hl)⟩,
    fun r' ⟨hr', h⟩ => Nat.le_of_dvd hr' ?_⟩
  refine foldR_least c _ 1 r' (one_dvd _) fun t ht => ?_
  obtain ⟨hi, hj, hl⟩ := mem_triples.1 ht
  exact (den_mul_eq_one_iff _ _).1 (h _ hi _ hj _ hl)

/-- **`v` is the largest of `1` and the numbers `|r c_{ij}^l|`.** -/
theorem codeV_spec : 1 ≤ codeV c ∧ (∀ i < codeDeg c, ∀ j < codeDeg c, ∀ l < codeDeg c,
    |(codeR c : ℚ) * codeTab c i j l| ≤ codeV c) ∧
    (codeV c = 1 ∨ ∃ i < codeDeg c, ∃ j < codeDeg c, ∃ l < codeDeg c,
      |(codeR c : ℚ) * codeTab c i j l| = codeV c) := by
  refine ⟨codeV_pos c, fun i hi j hj l hl => ?_, ?_⟩
  · rw [← codeW_cast c hi hj hl]
    have := natAbs_codeW_le c hi hj hl
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · rcases foldV_attained c (triples (codeDeg c)) 1 with h | ⟨t, ht, h⟩
    · exact Or.inl h
    · obtain ⟨hi, hj, hl⟩ := mem_triples.1 ht
      refine Or.inr ⟨t.1, hi, t.2.1, hj, t.2.2, hl, ?_⟩
      rw [← codeW_cast c hi hj hl, ← Int.cast_abs, Int.abs_eq_natAbs]
      change _ = ((((triples (codeDeg c)).foldl (fun a t => maxStep c (a, t)) 1 : ℕ)) : ℚ)
      rw [h]
      simp [Nat.cast_natAbs]

/-! ### A solution of the system -/

/-- The equations of the system at the complex unknowns of `y`. -/
theorem system_of_atoms {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) :
    (∑ l ∈ Finset.range (codeDeg c), (toRat (c.1.getD l (0, 1)) : ℂ) * CP.unknown y l = 1) ∧
      ∀ i < codeDeg c, ∀ j < codeDeg c, CP.unknown y i * CP.unknown y j =
        ∑ l ∈ Finset.range (codeDeg c), (codeTab c i j l : ℂ) * CP.unknown y l := by
  obtain ⟨-, ⟨hlen1, hpos1⟩, hT, -⟩ := hc
  rw [embedAtoms_holds_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun i hi j hj => ?_⟩
  · rw [CP.eval_sub, eval_lin_clearDen y _ hpos1, CP.eval_int, sub_eq_zero] at h1
    have hL0 : ((clearDen c.1).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (clearDen_pos hpos1).ne'
    have : ((clearDen c.1).1 : ℂ) * _ = ((clearDen c.1).1 : ℂ) * 1 := h1.trans (by push_cast; ring)
    have := mul_left_cancel₀ hL0 this
    rw [← hlen1] at this
    exact this
  · have hv := getD_mem_of_tableFormat hT hi hj
    have e := h2 i hi j hj
    rw [CP.eval_sub, eval_lin_clearDen y _ hv.2, CP.eval_mul, CP.eval_int, CP.eval_mul,
      CP.eval_var, CP.eval_var, sub_eq_zero, hv.1] at e
    have hL0 : ((clearDen ((c.2.1.getD i []).getD j [])).1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (clearDen_pos hv.2).ne'
    push_cast at e
    exact mul_left_cancel₀ hL0 e

theorem exists_unknown_ne_zero {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) : ∃ l < codeDeg c, CP.unknown y l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := (system_of_atoms hc h).1
  rw [Finset.sum_eq_zero fun l hl => by rw [hcon l (Finset.mem_range.1 hl), mul_zero]] at h1
  exact zero_ne_one h1

theorem abs_codeTab_le (c : Code) {i j l : ℕ} (hi : i < codeDeg c) (hj : j < codeDeg c)
    (hl : l < codeDeg c) : |(codeTab c i j l : ℝ)| ≤ codeV c := by
  have h := (codeV_spec c).2.1 i hi j hj l hl
  have hr : (1 : ℚ) ≤ codeR c := by exact_mod_cast codeR_pos c
  have h' : |codeTab c i j l| ≤ codeV c := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℚ) < codeR c)] at h
    have : |codeTab c i j l| ≤ codeR c * |codeTab c i j l| := le_mul_of_one_le_left (abs_nonneg _) hr
    linarith
  have : ((|codeTab c i j l| : ℚ) : ℝ) ≤ ((codeV c : ℚ) : ℝ) := by exact_mod_cast h'
  simpa using this

/-- **The numbers of a solution have absolute value at most `nv`.** -/
theorem norm_unknown_le {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) {i : ℕ} (hi : i < codeDeg c) :
    ‖CP.unknown y i‖ ≤ codeDeg c * codeV c := by
  obtain ⟨h1, h2⟩ := system_of_atoms hc h
  obtain ⟨l₀, hl₀, hne⟩ := exists_unknown_ne_zero hc h
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (codeDeg c))
    (fun l => ‖CP.unknown y l‖) ⟨l₀, Finset.mem_range.2 hl₀⟩
  have hj' := Finset.mem_range.1 hj
  have hpos : 0 < ‖CP.unknown y j‖ :=
    lt_of_lt_of_le (norm_pos_iff.2 hne) (hmax l₀ (Finset.mem_range.2 hl₀))
  have e := congrArg norm (h2 i hi j hj')
  rw [norm_mul] at e
  have hle : ‖∑ l ∈ Finset.range (codeDeg c), (codeTab c i j l : ℂ) * CP.unknown y l‖ ≤
      codeDeg c * codeV c * ‖CP.unknown y j‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ Finset.range (codeDeg c), ‖(codeTab c i j l : ℂ) * CP.unknown y l‖
        ≤ ∑ _l ∈ Finset.range (codeDeg c), (codeV c : ℝ) * ‖CP.unknown y j‖ := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          have hl' := Finset.mem_range.1 hl
          have h3 : ‖(codeTab c i j l : ℂ)‖ ≤ codeV c := by
            rw [show ((codeTab c i j l : ℚ) : ℂ) = (((codeTab c i j l : ℚ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
            exact abs_codeTab_le c hi hj' hl'
          exact mul_le_mul h3 (hmax l hl) (norm_nonneg _) (by positivity)
      _ = codeDeg c * codeV c * ‖CP.unknown y j‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [← e] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- **The parts of a solution have absolute value at most `nv`.** -/
theorem abs_le_of_atoms {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) {m : ℕ} (hm : m < 2 * codeDeg c) :
    |y m| ≤ codeDeg c * codeV c := by
  have hi : m / 2 < codeDeg c := by omega
  have hn := norm_unknown_le hc h hi
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : m / 2 = k := by omega
    have : y m = (CP.unknown y (m / 2)).re := by
      rw [hk']; simp only [CP.unknown]; congr 1; omega
    rw [this]
    exact (Complex.abs_re_le_norm _).trans hn
  · have hk' : m / 2 = k := by omega
    have : y m = (CP.unknown y (m / 2)).im := by
      rw [hk']; simp only [CP.unknown]; congr 1
    rw [this]
    exact (Complex.abs_im_le_norm _).trans hn

/-! ### Lists of coefficients -/

theorem evalZ_eq_sum (f : List ℤ) (x : ℝ) :
    evalZ f x = ∑ i ∈ Finset.range f.length, (f.getD i 0 : ℝ) * x ^ i := by
  rw [evalZ]
  rcases Nat.eq_zero_or_pos f.length with h0 | h0
  · rw [List.length_eq_zero_iff.1 h0]
    simp [toPoly]
  · have hdeg : (toPoly (f.map (Int.cast : ℤ → ℝ))).natDegree < f.length := by
      have : (toPoly (f.map (Int.cast : ℤ → ℝ))).natDegree ≤ f.length - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_toPoly]
    have hi' := Finset.mem_range.1 hi
    simp [List.getD_eq_getElem?_getD, hi']

theorem length_scaleP (r : ℕ) (Q : List ℤ) : (scaleP r Q).length = Q.length := by
  simp [scaleP]

theorem getD_scaleP (r : ℕ) (Q : List ℤ) {i : ℕ} (hi : i < Q.length) :
    (scaleP r Q).getD i 0 = Q.getD i 0 * (2 * (r : ℤ)) ^ i := by
  simp [scaleP, List.getD_eq_getElem?_getD, hi]

theorem evalZ_scaleP (r : ℕ) (Q : List ℤ) (x : ℝ) :
    evalZ (scaleP r Q) x = ∑ i ∈ Finset.range Q.length, (Q.getD i 0 : ℝ) * (2 * r * x) ^ i := by
  rw [evalZ_eq_sum, length_scaleP]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_scaleP r Q (Finset.mem_range.1 hi)]
  push_cast
  ring

theorem natAbs_sum_scaleP (r : ℕ) (Q : List ℤ) :
    ((scaleP r Q).map Int.natAbs).sum =
      ∑ i ∈ Finset.range Q.length, (Q.getD i 0 * (2 * (r : ℤ)) ^ i).natAbs := by
  rw [scaleP, List.map_map, ← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range]
  rfl

theorem mem_polyCands {c : Code} {Q : List ℤ} :
    Q ∈ polyCands c ↔ ∃ N ≤ 2 * codeDeg c ^ 2, ∃ l ∈ boxLists (codeBox c) N, Q = l ++ [1] := by
  simp only [polyCands, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨N, hN, l, hl, rfl⟩
    exact ⟨N, by omega, l, hl, rfl⟩
  · rintro ⟨N, hN, l, hl, rfl⟩
    exact ⟨N, by omega, l, hl, rfl⟩

theorem getD_append_one {l : List ℤ} {i : ℕ} (hi : i < l.length) : (l ++ [1]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_one_length (l : List ℤ) : (l ++ [1]).getD l.length 0 = 1 := by
  simp [List.getD_eq_getElem?_getD]

theorem synOK_iff (c : Code) (Q : List ℤ) :
    synOK c Q = true ↔ ∀ i < Q.length,
      (Q.getD i 0).natAbs ≤ (Q.length - 1).choose i * codeLam c ^ (Q.length - 1 - i) := by
  simp only [synOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [chooseF_eq (by omega)]

/-- **A candidate that passes the coefficient test satisfies the coefficient bound.** -/
theorem coeffBound_of_mem {c : Code} {Q : List ℤ} (hQ : Q ∈ polyCands c) (hs : synOK c Q = true) :
    Q.length - 1 ≤ 2 * codeDeg c ^ 2 ∧ 0 < Q.length ∧
      CoeffBound (fun i => Q.getD i 0) (Q.length - 1) (codeLam c) := by
  obtain ⟨N, hN, l, hl, rfl⟩ := mem_polyCands.1 hQ
  have hlen : l.length = N := (mem_boxLists.1 hl).1
  have hQl : (l ++ [1]).length = N + 1 := by simp [hlen]
  rw [hQl, Nat.add_sub_cancel]
  refine ⟨hN, by omega, ?_, fun i hi => ?_⟩
  · rw [← hlen]; exact getD_append_one_length l
  · have := (synOK_iff c _).1 hs i (by rw [hQl]; omega)
    rwa [hQl, Nat.add_sub_cancel] at this

/-- **The semantics of the test.** -/
theorem testTokens_iff (c : Code) (m : ℕ) (Q : List ℤ) :
    decideTokens (testTokens c m Q) = true ↔ ∃ L : List ℝ, L.length = 2 * codeDeg c ∧
      (∀ a ∈ embedAtoms c, Atom.Holds (envOf L) a) ∧
        evalZ (scaleP (codeR c) Q) (envOf L m) ≠ 0 := by
  have hcode : embedTokens c ++ [(0, (polyAt (scaleP (codeR c) Q) m, neC)), (3, noAtom)] =
      (conjF (embedAtoms c ++ [(polyAt (scaleP (codeR c) Q) m, neC)])).code := by
    rw [code_conjF, embedTokens, conjCode, conjCode, List.flatMap_append]
    simp
  rw [testTokens, hcode, decideTokens_exTokens]
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [holds_conjF]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun a ha => h a (Or.inl ha), ?_⟩
    have := h _ (Or.inr rfl)
    rwa [holds_neC, eval_polyAt] at this
  · rintro ⟨h1, h2⟩ a (ha | rfl)
    · exact h1 a ha
    · rw [holds_neC, eval_polyAt]; exact h2

/-! ### Polynomials that pass the test exist -/

theorem choose_mul_pow_le (N k L : ℕ) (hk : k ≤ N) : N.choose k * L ^ (N - k) ≤ (1 + L) ^ N := by
  rw [add_comm, add_pow]
  have hmem : N - k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  refine le_trans ?_ (Finset.single_le_sum (f := fun m => L ^ m * 1 ^ (N - m) * N.choose m)
    (fun _ _ => Nat.zero_le _) hmem)
  rw [one_pow, mul_one, Nat.choose_symm hk, mul_comm]

/-- The integers `r c_{ij}^l`, set to `0` outside the table. -/
def codeW' (c : Code) (i j l : ℕ) : ℤ :=
  if i < codeDeg c ∧ j < codeDeg c ∧ l < codeDeg c then codeW c i j l else 0

theorem natAbs_codeW'_le (c : Code) (i j l : ℕ) : (codeW' c i j l).natAbs ≤ codeV c := by
  unfold codeW'
  split_ifs with h
  · exact natAbs_codeW_le c h.1 h.2.1 h.2.2
  · simpa using codeV_pos c

theorem hsys_of_atoms {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) :
    ∀ i j, i < codeDeg c → j < codeDeg c → (codeR c : ℂ) * (CP.unknown y i * CP.unknown y j) =
      ∑ l ∈ Finset.range (codeDeg c), (codeW' c i j l : ℂ) * CP.unknown y l := by
  intro i j hi hj
  rw [(system_of_atoms hc h).2 i hi j hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  have e : ((codeW' c i j l : ℚ) : ℂ) = ((codeR c * codeTab c i j l : ℚ) : ℂ) := by
    rw [codeW', if_pos ⟨hi, hj, hl'⟩, codeW_cast c hi hj hl']
  have e' : (codeW' c i j l : ℂ) = (codeR c : ℂ) * (codeTab c i j l : ℂ) := by
    have : ((codeW' c i j l : ℤ) : ℂ) = (((codeW' c i j l : ℤ) : ℚ) : ℂ) := by push_cast; rfl
    rw [this, e]; push_cast; ring
  rw [e']; ring

/-- **A characteristic polynomial gives a candidate that passes.** -/
theorem exists_goodQ_of_charpoly {c : Code} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hcard : Fintype.card ι ≤ 2 * codeDeg c ^ 2)
    (hrow : ∀ i, ∑ j, (M i j).natAbs ≤ codeLam c)
    (hroot : ∀ L : List ℝ, L.length = 2 * codeDeg c → (∀ a ∈ embedAtoms c, Atom.Holds (envOf L) a) →
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((M.charpoly.coeff k : ℤ) : ℝ) * (2 * codeR c * envOf L m) ^ k = 0) :
    ∃ Q ∈ polyCands c, goodQ c m Q = true := by
  set N := Fintype.card ι
  have hB := coeffBound_charpoly M (codeLam c) hrow
  set l : List ℤ := (List.range N).map fun k => M.charpoly.coeff k
  have hlen : l.length = N := by simp [l]
  have hgetl : ∀ k < N, l.getD k 0 = M.charpoly.coeff k := by
    intro k hk; simp [l, List.getD_eq_getElem?_getD, hk]
  have hget : ∀ k < N + 1, (l ++ [1]).getD k 0 = M.charpoly.coeff k := by
    intro k hk
    rcases Nat.lt_or_ge k N with h | h
    · rw [getD_append_one (by rw [hlen]; exact h), hgetl k h]
    · have hkN : k = N := by omega
      rw [hkN, ← hlen, getD_append_one_length, hlen]
      exact hB.1.symm
  have hQlen : (l ++ [1]).length = N + 1 := by simp [hlen]
  refine ⟨l ++ [1], mem_polyCands.2 ⟨N, hcard, l, mem_boxLists.2 ⟨hlen, fun z hz => ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    have hk' := List.mem_range.1 hk
    calc (M.charpoly.coeff k).natAbs ≤ N.choose k * codeLam c ^ (N - k) := hB.2 k hk'.le
      _ ≤ (1 + codeLam c) ^ N := choose_mul_pow_le _ _ _ hk'.le
      _ ≤ codeBox c := Nat.pow_le_pow_right (by omega) hcard
  · simp only [goodQ, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨(synOK_iff c _).2 fun k hk => ?_, ?_⟩
    · rw [hQlen, Nat.add_sub_cancel] at *
      rw [hget k hk]
      exact hB.2 k (by omega)
    · by_contra hne
      rw [Bool.not_eq_false, testTokens_iff] at hne
      obtain ⟨L, hL, hat, hz⟩ := hne
      apply hz
      rw [evalZ_scaleP, hQlen, ← hroot L hL hat]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hget k (Finset.mem_range.1 hk)]

/-- **For every coordinate a candidate passes.** -/
theorem exists_goodQ {c : Code} (hc : IsCodeFormat c) {m : ℕ} (hm : m < 2 * codeDeg c) :
    ∃ Q ∈ polyCands c, goodQ c m Q = true := by
  set n := codeDeg c with hn
  have hi : m / 2 < n := by omega
  have hrA := rowSum_matA (n := n) (W := codeW' c) (natAbs_codeW'_le c) (m / 2)
  have hrA' := rowSum_matA' (n := n) (W := codeW' c) (natAbs_codeW'_le c) (m / 2)
  have hlam : 2 * n * codeV c = codeLam c := rfl
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine exists_goodQ_of_charpoly (matA (n := n) (codeW' c) (m / 2)) ?_ (fun p => hlam ▸ hrA p) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
    · intro L hL hat
      obtain ⟨l₀, hl₀, hne⟩ := exists_unknown_ne_zero hc hat
      have h := charpoly_re (hsys_of_atoms hc hat) (m / 2) hi hl₀ hne
      have hre : (CP.unknown (envOf L) (m / 2)).re = envOf L m := by
        simp only [CP.unknown]; congr 1; omega
      rw [hre] at h
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact h
  · refine exists_goodQ_of_charpoly (matA' (n := n) (codeW' c) (m / 2)) ?_ (fun p => hlam ▸ hrA' p) ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith
    · intro L hL hat
      obtain ⟨l₀, hl₀, hne⟩ := exists_unknown_ne_zero hc hat
      have h := charpoly_im (hsys_of_atoms hc hat) (m / 2) hi hl₀ hne
      have him : (CP.unknown (envOf L) (m / 2)).im = envOf L m := by
        simp only [CP.unknown]; congr 1; omega
      rw [him] at h
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← two_mul]
      exact h

/-- **The selected polynomial passes the tests.** -/
theorem selQ_spec {c : Code} (hc : IsCodeFormat c) {m : ℕ} (hm : m < 2 * codeDeg c) :
    selQ c m ∈ polyCands c ∧ goodQ c m (selQ c m) = true := by
  obtain ⟨Q, hQ, hg⟩ := exists_goodQ hc hm
  obtain ⟨Q', hQ'⟩ := Option.isSome_iff_exists.1 (searchList_isSome hQ hg)
  have := searchList_spec hQ'
  simp only [selQ, hQ', Option.getD_some]
  exact this

/-! ### The candidates -/

theorem length_selPs (c : Code) : (selPs c).length = 2 * codeDeg c := by
  rw [selPs_eq]; simp

theorem getD_selPs (c : Code) {m : ℕ} (hm : m < 2 * codeDeg c) :
    (selPs c).getD m [] = scaleP (codeR c) (selQ c m) := by
  rw [selPs_eq]; simp [List.getD_eq_getElem?_getD, hm]

theorem length_descsOf (ps : List (List ℤ)) (kl : List ℤ) (ne : ℕ) :
    (descsOf ps kl ne).length = ps.length := by simp [descsOf]

theorem mem_descsOf {ps : List (List ℤ)} {kl : List ℤ} {ne : ℕ} {d : Iso} :
    d ∈ descsOf ps kl ne ↔ ∃ m < ps.length,
      d = (ps.getD m [], ((kl.getD m 0) - 1, ne), ((kl.getD m 0) + 1, ne)) := by
  simp only [descsOf, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem mem_candidates {c : Code} {ds : List Iso} :
    ds ∈ candidates c ↔ ∃ kl ∈ boxLists (codeDeg c * codeV c * codeNemb c) (2 * codeDeg c),
      ds = descsOf (selPs c) kl (codeNemb c) := by
  simp only [candidates, List.mem_map]
  constructor
  · rintro ⟨kl, hkl, rfl⟩; exact ⟨kl, hkl, rfl⟩
  · rintro ⟨kl, hkl, rfl⟩; exact ⟨kl, hkl, rfl⟩

/-- **There are `(2nv n_emb + 1)^(2n)` lists of descriptions.** -/
theorem length_candidates (c : Code) :
    (candidates c).length = (2 * codeDeg c * codeV c * codeNemb c + 1) ^ (2 * codeDeg c) := by
  rw [candidates, List.length_map, length_boxLists]
  ring_nf

theorem getD_natAbs_le {kl : List ℤ} {B : ℕ} (h : ∀ z ∈ kl, z.natAbs ≤ B) (m : ℕ) :
    (kl.getD m 0).natAbs ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  rcases hm : kl[m]? with _ | z
  · simp
  · exact h z (List.mem_of_getElem? hm)

/-- **The descriptions of a candidate**: a polynomial of degree at most `2n²` whose coefficients
have absolute values summing to at most `(2r + 4n²v)^(2n²)`, and the interval of an integer `k`
with `|k| ≤ nv n_emb`. -/
theorem bounds_of_mem_candidates {c : Code} (hc : IsCodeFormat c) {ds : List Iso}
    (hds : ds ∈ candidates c) : ∀ d ∈ ds,
      d.1.length ≤ 2 * codeDeg c ^ 2 + 1 ∧
      (d.1.map Int.natAbs).sum ≤ (2 * codeR c + 4 * codeDeg c ^ 2 * codeV c) ^ (2 * codeDeg c ^ 2) ∧
      ∃ k : ℤ, k.natAbs ≤ codeDeg c * codeV c * codeNemb c ∧
        d.2 = ((k - 1, codeNemb c), (k + 1, codeNemb c)) := by
  obtain ⟨kl, hkl, rfl⟩ := mem_candidates.1 hds
  intro d hd
  obtain ⟨m, hm, rfl⟩ := mem_descsOf.1 hd
  rw [length_selPs] at hm
  obtain ⟨hQ, hg⟩ := selQ_spec hc hm
  have hs : synOK c (selQ c m) = true := by
    simp only [goodQ, Bool.and_eq_true] at hg; exact hg.1
  obtain ⟨hN, hpos, hB⟩ := coeffBound_of_mem hQ hs
  refine ⟨?_, ?_, kl.getD m 0, getD_natAbs_le (mem_boxLists.1 hkl).2 m, rfl⟩
  · simp only [getD_selPs c hm, length_scaleP]; omega
  · simp only [getD_selPs c hm]
    rw [natAbs_sum_scaleP]
    have hr := sum_abs_le hB (codeR c)
    have hlen : Finset.range (selQ c m).length = Finset.range ((selQ c m).length - 1 + 1) := by
      congr 1; omega
    rw [hlen]
    refine hr.trans ?_
    calc (2 * codeR c + codeLam c) ^ ((selQ c m).length - 1)
        ≤ (2 * codeR c + 4 * codeDeg c ^ 2 * codeV c) ^ ((selQ c m).length - 1) := by
          apply Nat.pow_le_pow_left
          unfold codeLam
          have : 2 * codeDeg c ≤ 4 * codeDeg c ^ 2 := by nlinarith
          nlinarith [codeV_pos c]
      _ ≤ _ := Nat.pow_le_pow_right (by have := codeR_pos c; omega) hN

/-! ### The search succeeds -/

theorem embedTokens_eq (c : Code) : embedTokens c = (conjF (embedAtoms c)).code := by
  rw [embedTokens, code_conjF]

/-- **The interval of `⌊n_emb x⌋` isolates `x`.** -/
theorem describes_floor {c : Code} (hc : IsCodeFormat c) {m : ℕ} (hm : m < 2 * codeDeg c)
    {x : ℝ} (hx : evalZ (scaleP (codeR c) (selQ c m)) x = 0) :
    Describes (scaleP (codeR c) (selQ c m), ((⌊(codeNemb c : ℝ) * x⌋ - 1, codeNemb c)),
      (⌊(codeNemb c : ℝ) * x⌋ + 1, codeNemb c)) x := by
  set ne := codeNemb c
  set k := ⌊(ne : ℝ) * x⌋
  have hk1 : (k : ℝ) ≤ ne * x := Int.floor_le _
  have hk2 : (ne : ℝ) * x < k + 1 := Int.lt_floor_add_one _
  refine ⟨hx, ⟨?_, ?_⟩, fun z hz hzin => ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · obtain ⟨hz1, hz2⟩ := hzin
    simp only at hz1 hz2
    push_cast at hz1 hz2
    by_contra hne
    obtain ⟨hQ, hg⟩ := selQ_spec hc hm
    have hs : synOK c (selQ c m) = true := by
      simp only [goodQ, Bool.and_eq_true] at hg; exact hg.1
    obtain ⟨hN, hpos, hB⟩ := coeffBound_of_mem hQ hs
    set N := (selQ c m).length - 1
    have hlen : (selQ c m).length = N + 1 := by omega
    have hΛ : 1 ≤ codeLam c := by
      unfold codeLam
      have := codeV_pos c
      have : 0 < codeDeg c := hc.1
      nlinarith
    have hr : 0 < codeR c := codeR_pos c
    have hzx : ∑ i ∈ Finset.range (N + 1), ((selQ c m).getD i 0 : ℝ) * (2 * codeR c * z) ^ i = 0 := by
      rw [← hlen, ← evalZ_scaleP]; exact hz
    have hxx : ∑ i ∈ Finset.range (N + 1), ((selQ c m).getD i 0 : ℝ) * (2 * codeR c * x) ^ i = 0 := by
      rw [← hlen, ← evalZ_scaleP]; exact hx
    have h1 := one_le_sep hB hΛ hr hzx hxx hne
    have harith := sep_arith (n := codeDeg c) (r := codeR c) (v := codeV c) (N := N) hc.1 hr
      (codeV_pos c) hN
    have harith' : (16 * (codeR c : ℝ) ^ 2 * (8 * N * codeLam c) ^ (N * (N - 1))) ≤ (ne : ℝ) ^ 2 := by
      have : ((16 * codeR c ^ 2 * (8 * N * (2 * codeDeg c * codeV c)) ^ (N * (N - 1)) : ℕ) : ℝ) ≤
          (((2 * codeDeg c ^ 2) ^ (2 * codeDeg c ^ 2) *
            (2 * codeR c + 4 * codeDeg c ^ 2 * codeV c) ^ (4 * codeDeg c ^ 4)) ^ 2 : ℕ) := by
        exact_mod_cast harith
      push_cast at this
      unfold codeLam
      rw [show (ne : ℝ) = (((2 * codeDeg c ^ 2) ^ (2 * codeDeg c ^ 2) *
        (2 * codeR c + 4 * codeDeg c ^ 2 * codeV c) ^ (4 * codeDeg c ^ 4) : ℕ) : ℝ) from rfl]
      push_cast
      exact this
    have hd : ((ne : ℝ) * (z - x)) ^ 2 < 4 := by
      have h3 : -2 < (ne : ℝ) * (z - x) := by nlinarith
      have h4 : (ne : ℝ) * (z - x) < 2 := by nlinarith
      nlinarith
    set X : ℝ := (8 * N * codeLam c) ^ (N * (N - 1))
    have hX : 0 ≤ X := by positivity
    have h5 : (ne : ℝ) ^ 2 ≤ (2 * codeR c) ^ 2 * ((ne : ℝ) * (z - x)) ^ 2 * X := by
      have hne2 : (0 : ℝ) ≤ (ne : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h1 hne2
      calc (ne : ℝ) ^ 2 = (ne : ℝ) ^ 2 * 1 := by ring
        _ ≤ (ne : ℝ) ^ 2 * ((2 * codeR c) ^ 2 * (z - x) ^ 2 * X) := this
        _ = (2 * codeR c) ^ 2 * ((ne : ℝ) * (z - x)) ^ 2 * X := by ring
    have hr2 : (0 : ℝ) < (2 * codeR c) ^ 2 := by positivity
    have hne0 : (0 : ℝ) < ne := by
      have : 0 < ne := by
        have h0 : 0 < codeDeg c := hc.1
        have h1 : 0 < codeRho c := by unfold codeRho; omega
        exact Nat.mul_pos (pow_pos (by positivity) _) (pow_pos h1 _)
      exact_mod_cast this
    have h6 : (2 * (codeR c : ℝ)) ^ 2 * ((ne : ℝ) * (z - x)) ^ 2 * X ≤
        (2 * (codeR c : ℝ)) ^ 2 * 4 * X := by
      have := mul_le_mul_of_nonneg_left hd.le hr2.le
      exact mul_le_mul_of_nonneg_right this hX
    have h7 : (2 * (codeR c : ℝ)) ^ 2 * 4 * X = 16 * (codeR c : ℝ) ^ 2 * X := by ring
    -- strictness: `X > 0` or the inequality `h5` fails
    have hXpos : 0 < X := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · simp only [X, h0, zero_mul, pow_zero, zero_lt_one]
      · have : (0 : ℝ) < 8 * N * codeLam c := by
          have : (0 : ℝ) < N := by exact_mod_cast h0
          have : (1 : ℝ) ≤ codeLam c := by exact_mod_cast hΛ
          positivity
        positivity
    have h8 : (2 * (codeR c : ℝ)) ^ 2 * ((ne : ℝ) * (z - x)) ^ 2 * X <
        (2 * (codeR c : ℝ)) ^ 2 * 4 * X := by
      have := mul_lt_mul_of_pos_left hd hr2
      exact mul_lt_mul_of_pos_right this hXpos
    linarith

/-- **At a list in the format of a code whose system has a solution, a candidate passes.** -/
theorem exists_passing {c : Code} (hc : IsCodeFormat c)
    (hs : decideTokens (exTokens (2 * codeDeg c) (embedTokens c)) = true) :
    ∃ ds ∈ candidates c, decideTokens (describeTokens ds (embedTokens c)) = true := by
  rw [embedTokens_eq, decideTokens_exTokens] at hs
  obtain ⟨L₀, hL₀, hφ⟩ := hs
  rw [holds_conjF] at hφ
  set y := envOf L₀
  set ne := codeNemb c
  set kl : List ℤ := (List.range (2 * codeDeg c)).map fun m => ⌊(ne : ℝ) * y m⌋
  have hkl : kl ∈ boxLists (codeDeg c * codeV c * ne) (2 * codeDeg c) := by
    refine mem_boxLists.2 ⟨by simp [kl], fun z hz => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    have hm' := List.mem_range.1 hm
    have hb := abs_le_of_atoms hc hφ hm'
    have hne0 : (0 : ℝ) ≤ ne := Nat.cast_nonneg _
    have hu : (ne : ℝ) * y m ≤ (codeDeg c * codeV c * ne : ℕ) := by
      push_cast; nlinarith [le_abs_self (y m)]
    have hl : -((codeDeg c * codeV c * ne : ℕ) : ℝ) ≤ (ne : ℝ) * y m := by
      push_cast; nlinarith [neg_abs_le (y m)]
    have h1 : ⌊(ne : ℝ) * y m⌋ ≤ (codeDeg c * codeV c * ne : ℕ) := by
      have := (Int.floor_le ((ne : ℝ) * y m)).trans hu
      exact_mod_cast this
    have h2 : -((codeDeg c * codeV c * ne : ℕ) : ℤ) ≤ ⌊(ne : ℝ) * y m⌋ := by
      rw [Int.le_floor]; push_cast at hl ⊢; exact hl
    omega
  refine ⟨descsOf (selPs c) kl ne, mem_candidates.2 ⟨kl, hkl, rfl⟩, ?_⟩
  rw [embedTokens_eq, decideTokens_describeTokens]
  refine ⟨L₀, ?_, (holds_conjF _ _).2 hφ⟩
  have hL : L₀ = (List.range (2 * codeDeg c)).map fun m => L₀.getD m 0 := by
    apply List.ext_getElem
    · simp [hL₀]
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h1]
  rw [hL, descsOf, length_selPs, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro m hm
  have hm' := List.mem_range.1 hm
  have hkm : kl.getD m 0 = ⌊(ne : ℝ) * y m⌋ := by
    simp [kl, List.getD_eq_getElem?_getD, hm']
  rw [hkm, getD_selPs c hm']
  refine describes_floor hc hm' ?_
  obtain ⟨-, hg⟩ := selQ_spec hc hm'
  simp only [goodQ, Bool.and_eq_true, Bool.not_eq_true'] at hg
  by_contra hne
  have := (testTokens_iff c m (selQ c m)).2 ⟨L₀, hL₀, hφ, hne⟩
  rw [hg.2] at this
  exact Bool.false_ne_true this

/-! ### Lemma 45.3 with its bound -/

theorem boundedEmbedding_spec {c : Code} {ds : List Iso} (h : boundedEmbedding c = some ds) :
    IsCodeFormat c ∧ ds ∈ candidates c ∧ ds.length = 2 * codeDeg c ∧
      ∃ L : List ℝ, List.Forall₂ Describes ds L ∧ ∀ a ∈ embedAtoms c, Atom.Holds (envOf L) a := by
  unfold boundedEmbedding at h
  split_ifs at h with hif
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
  obtain ⟨hmem, hpass⟩ := searchList_spec h
  refine ⟨hif.1, hmem, ?_, ?_⟩
  · obtain ⟨kl, -, rfl⟩ := mem_candidates.1 hmem
    rw [length_descsOf, length_selPs]
  · rw [embedTokens_eq, decideTokens_describeTokens] at hpass
    obtain ⟨L, hL, hφ⟩ := hpass
    exact ⟨L, hL, (holds_conjF _ _).1 hφ⟩

theorem boundedEmbedding_isSome {c : Code} (hc : IsCodeFormat c)
    (hs : decideTokens (exTokens (2 * codeDeg c) (embedTokens c)) = true) :
    (boundedEmbedding c).isSome := by
  obtain ⟨ds, hds, hp⟩ := exists_passing hc hs
  unfold boundedEmbedding
  rw [if_pos (by simp [hc, hs])]
  exact searchList_isSome hds hp

/-- **Lemma 45.3: an embedding is computed from a code, with a proved bound.** There is a total
computable function on finite lists of rational numbers that returns, at every code,
descriptions of the real and imaginary parts of the images of its basis elements under one
embedding of its number field in `ℂ`, and returns `none` at every list which has not the format
of a code or for which the system has no solution. Each description that it returns consists of
a polynomial of degree at most `2n²` (at most `2n² + 1` coefficients), the absolute values of
whose coefficients have a sum of at most `(2r + 4n²v)^(2n²)`, and of the interval from
`(k - 1)/n_emb` to `(k + 1)/n_emb` for an integer `k` with `|k| ≤ nv n_emb`; and the function
finds the descriptions among the `(2nv n_emb + 1)^(2n)` lists `cand c`, which are computed from
the input beforehand. Here `n` is the degree, `r` the least positive integer for which every
`r c_{ij}^l` is an integer (`codeR_isLeast`), `v` the largest of `1` and the `|r c_{ij}^l|`
(`codeV_spec`) and `n_emb = (2n²)^(2n²) (2r + 4n²v)^(4n⁴)` (`codeNemb`). -/
theorem lemma_45_3_bound :
    ∃ f : Code → Option (List Iso), ∃ cand : Code → List (List Iso),
      Computable f ∧ Computable cand ∧
      (∀ {q : ℕ} (P : Presentation q), 0 < q →
        ∃ ds : List Iso, f (matrixCode P) = some ds ∧ ds.length = 2 * P.field.dimension ∧
          ∃ L : List ℝ, List.Forall₂ Describes ds L ∧
            ∃ σ : P.field.K →+* ℂ, ∀ k, σ (basis P.field k) = CP.unknown (envOf L) k) ∧
      (∀ c, ¬ IsCodeFormat c → f c = none) ∧ (∀ c, ¬ EmbeddingSystem c → f c = none) ∧
      (∀ c ds, f c = some ds → ds ∈ cand c ∧ ∀ d ∈ ds,
        d.1.length ≤ 2 * codeDeg c ^ 2 + 1 ∧
        (d.1.map Int.natAbs).sum ≤
          (2 * codeR c + 4 * codeDeg c ^ 2 * codeV c) ^ (2 * codeDeg c ^ 2) ∧
        ∃ k : ℤ, k.natAbs ≤ codeDeg c * codeV c * codeNemb c ∧
          d.2 = ((k - 1, codeNemb c), (k + 1, codeNemb c))) ∧
      (∀ c, (cand c).length = (2 * codeDeg c * codeV c * codeNemb c + 1) ^ (2 * codeDeg c)) := by
  refine ⟨boundedEmbedding, candidates, boundedEmbedding_computable, candidates_computable,
    fun P hq => ?_, fun c hc => ?_, fun c hc => ?_, fun c ds h => ?_, length_candidates⟩
  · have hf := isCodeFormat_matrixCode P hq
    have hs : decideTokens (exTokens (2 * codeDeg (matrixCode P)) (embedTokens (matrixCode P))) =
        true := by
      rw [embedTokens, ← code_conjF, decideTokens_exTokens]
      refine ⟨basisParts P, by simp [basisParts, codeDeg, degree_matrixCode], ?_⟩
      rw [holds_conjF, embedAtoms_iff]
      exact ⟨P.field.complexEmbedding, fun k => (unknown_basisParts P k).symm⟩
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (boundedEmbedding_isSome hf hs)
    obtain ⟨-, -, hlen, L, hL, hat⟩ := boundedEmbedding_spec hds
    refine ⟨ds, hds, by rw [hlen, codeDeg, degree_matrixCode], L, hL, ?_⟩
    exact (embedAtoms_iff P _).1 hat
  · unfold boundedEmbedding
    simp [hc]
  · by_cases hf : IsCodeFormat c
    · have hs : decideTokens (exTokens (2 * codeDeg c) (embedTokens c)) = false := by
        by_contra hne
        rw [Bool.not_eq_false, embedTokens, ← code_conjF, decideTokens_exTokens] at hne
        obtain ⟨L, -, hL⟩ := hne
        rw [holds_conjF] at hL
        exact hc (embeddingSystem_of_atoms hf hL)
      unfold boundedEmbedding
      simp [hs]
    · unfold boundedEmbedding
      simp [hf]
  · obtain ⟨hf, hmem, -, -⟩ := boundedEmbedding_spec h
    exact ⟨hmem, bounds_of_mem_candidates hf hmem⟩

/-- **Lemma 45.3 (an embedding is computed from a code).** The printed statement: `SymPlGH.Paper.EmbeddingBound.lemma_45_3_bound`. -/
alias _root_.SymPlGH.Decision.Run.lemma_45_3 := SymPlGH.Paper.EmbeddingBound.lemma_45_3_bound

end SymPlGH.Paper.EmbeddingBound
