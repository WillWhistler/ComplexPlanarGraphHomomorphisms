module

public import SymPlGH.Hardness.Ordinary.DiamondPump

@[expose] public section

attribute [local simp] Function.swap

/-!
# Counting distinct rows of a diamond (Section 36)

Lemma 34.1 (the bounds `f_D ≥ q/t`,
`t_D ≤ q/f`) and Lemma 36.3 (the ratio count `f_* ≥ q/(dh)`, `cmh ≤ q/t_*`),
for a complex Hadamard matrix `H` of order `N` and a real nonnegative
positive semidefinite `B` with diamond `Δ = Δ(B)`.

* `diamW_eq_of_diam_eq_sum`: if `Δ(x, y)` equals the diagonal value `σ`
  (the sum of the entries of `B`), the phase vector `w = H(·, x) H̄(·, y)`
  is constant along every positive entry of `B`.
* `card_mul_card_eqSum_le`: for a set `Comp` joined to a colour `b` by
  paths of positive entries, `|Comp| · |{y | Δ(x, y) = σ}| ≤ N` (the
  orthogonal functions `v_ab`, `a ∈ Comp`, are constant on that set).
* `card_le_card_pos_mul`: if `B - ε 1_T 1_Tᵀ` is positive semidefinite for
  some `ε > 0`, then `N ≤ |{y | Δ(x, y) > 0}| · |T|` (the class sums
  `z_y` of `H(·, x) H̄(·, y)` over `T`).
* `exists_distinctRows`: together, `Δ` has at least `|Comp| / |T|` pairwise
  distinct rows among the colours `y` with `Δ(x, y) > 0`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators ComplexConjugate Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The real quadratic form `Σ_{c,d} B(c,d) Re(w_c \bar w_d)`. -/
def quadRe (B : Matrix n n ℝ) (w : n → ℂ) : ℝ :=
  ∑ c, ∑ d, B c d * (w c * conj (w d)).re

omit [DecidableEq n] in
/-- A positive semidefinite real matrix has nonnegative real quadratic form on complex vectors. -/
theorem quadRe_nonneg {B : Matrix n n ℝ} (hB : B.PosSemidef) (w : n → ℂ) : 0 ≤ quadRe B w := by
  have h1 := psd_quad hB (fun c => (w c).re)
  have h2 := psd_quad hB (fun c => (w c).im)
  have e : quadRe B w = ∑ c, ∑ d, (w c).re * B c d * (w d).re +
      ∑ c, ∑ d, (w c).im * B c d * (w d).im := by
    unfold quadRe
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [re_mul_conj]; ring
  rw [e]; linarith

/-- At `Δ(x, y) = σ` the phase vector is constant along positive entries. -/
theorem diamW_eq_of_diam_eq_sum (hu : Unimodular H) {B : Matrix n n ℝ} (nn : ∀ a b, 0 ≤ B a b)
    {x y : n} (hxy : realDiam H B x y = ∑ c, ∑ d, B c d) {c d : n} (hcd : 0 < B c d) :
    diamW H x y c = diamW H x y d := by
  set w := diamW H x y
  have hle : ∀ c d, (w c * conj (w d)).re ≤ 1 := fun c d =>
    re_le_one_of_unit (prod_unit (diamW_norm hu x y c) (diamW_norm hu x y d))
  have hsum : ∑ c, ∑ d, B c d * (1 - (w c * conj (w d)).re) = 0 := by
    have : ∑ c, ∑ d, B c d * (1 - (w c * conj (w d)).re) =
        ∑ c, ∑ d, B c d - realDiam H B x y := by
      unfold realDiam
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [this, hxy, sub_self]
  have hterm : ∀ c d, B c d * (1 - (w c * conj (w d)).re) = 0 := by
    intro c d
    have hnn : ∀ c d, 0 ≤ B c d * (1 - (w c * conj (w d)).re) := fun c d =>
      mul_nonneg (nn c d) (by linarith [hle c d])
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg fun d _ => hnn c d)).mp
      hsum c (Finset.mem_univ c)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hnn c d)).mp h1 d (Finset.mem_univ d)
  have hre : (w c * conj (w d)).re = 1 := by
    have := hterm c d
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hcd.ne'
    · linarith
  have hone := eq_one_of_re_eq_one (prod_unit (diamW_norm hu x y c) (diamW_norm hu x y d)) hre
  have hd := diamW_norm hu x y d
  calc w c = w c * (conj (w d) * w d) := by rw [hd, mul_one]
    _ = (w c * conj (w d)) * w d := by ring
    _ = w d := by rw [hone, one_mul]

/-- Constancy of the phase vector along paths of positive entries. -/
theorem diamW_eq_of_path (hu : Unimodular H) {B : Matrix n n ℝ} (nn : ∀ a b, 0 ≤ B a b)
    {x y : n} (hxy : realDiam H B x y = ∑ c, ∑ d, B c d) {b a : n}
    (path : Relation.ReflTransGen (fun c d => 0 < B c d) b a) :
    diamW H x y a = diamW H x y b := by
  induction path with
  | refl => rfl
  | tail _ hcd ih => exact (diamW_eq_of_diam_eq_sum hu nn hxy hcd).symm.trans ih

omit [Fintype n] [DecidableEq n] in
/-- `w_a = w_b` is equality of `v_ab` at `x` and at `y`. -/
theorem diamV_eq_of_diamW_eq (hu : Unimodular H) {x y a b : n}
    (h : diamW H x y a = diamW H x y b) : diamV H a b x = diamV H a b y := by
  simp only [diamW] at h
  simp only [diamV]
  have hay := hu a y
  have hbx := hu b x
  linear_combination (H a y * conj (H b x)) * h - H a x * conj (H b x) * hay +
    conj (H b y) * H a y * hbx

/-- **The twin bound** (for Lemma 36.3): the colours `y` with
`Δ(x, y) = σ` number at most `N / |Comp|` for a set `Comp` joined to one
colour by paths of positive entries of `B`. -/
theorem card_mul_card_eqSum_le (hu : Unimodular H) (hc : ColOrth H) {B : Matrix n n ℝ}
    (nn : ∀ a b, 0 ≤ B a b) (b : n) (Comp : Finset n)
    (path : ∀ a ∈ Comp, Relation.ReflTransGen (fun c d => 0 < B c d) b a) (x : n) :
    Comp.card * (Finset.univ.filter fun y => realDiam H B x y = ∑ c, ∑ d, B c d).card ≤
      Fintype.card n := by
  set S := Finset.univ.filter fun y => realDiam H B x y = ∑ c, ∑ d, B c d
  have hxS : x ∈ S := by simp [S, diam_diag hu]
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
  have hconst : ∀ a ∈ Comp, ∀ j ∈ S, diamV H a b j = diamV H a b x := by
    intro a ha j hj
    have hj' : realDiam H B x j = ∑ c, ∑ d, B c d := (Finset.mem_filter.mp hj).2
    exact (diamV_eq_of_diamW_eq hu (diamW_eq_of_path hu nn hj' (path a ha))).symm
  have hval : ∀ a ∈ Comp, Complex.normSq (∑ j ∈ S, diamV H a b j) = (S.card : ℝ) ^ 2 := by
    intro a ha
    rw [Finset.sum_congr rfl (hconst a ha), Finset.sum_const, nsmul_eq_mul, Complex.normSq_mul,
      Complex.normSq_natCast]
    have h1 : Complex.normSq (diamV H a b x) = 1 := by
      have := diamV_unit hu a b x
      rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]; simpa using this
    rw [h1]; ring
  have htot := sum_normSq_diamV hu hc b S
  have hle : ∑ a ∈ Comp, Complex.normSq (∑ j ∈ S, diamV H a b j) ≤
      ∑ a, Complex.normSq (∑ j ∈ S, diamV H a b j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => Complex.normSq_nonneg _)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, htot] at hle
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have : (Comp.card : ℝ) * S.card ≤ Fintype.card n := by
    have h2 : (Comp.card : ℝ) * S.card * S.card ≤ Fintype.card n * S.card := by nlinarith
    exact le_of_mul_le_mul_right h2 hS
  exact_mod_cast this

/-- The class sum `z_y = Σ_{c ∈ T} H(c, x) H̄(c, y)`. -/
def classSum (H : Matrix n n ℂ) (T : Finset n) (x y : n) : ℂ := ∑ c ∈ T, diamW H x y c

/-- For unimodular row-orthogonal `H`, the squared class sums over a row sum to `n |T|`. -/
theorem sum_normSq_classSum (hu : Unimodular H) (hr : RowOrth H) (T : Finset n) (x : n) :
    ∑ y, Complex.normSq (classSum H T x y) = Fintype.card n * T.card := by
  have hC : ∑ y, classSum H T x y * conj (classSum H T x y) = (Fintype.card n * T.card : ℂ) := by
    simp only [classSum, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc ∑ c ∈ T, ∑ y, ∑ c' ∈ T, diamW H x y c * conj (diamW H x y c')
        = ∑ c ∈ T, ∑ c' ∈ T, ∑ y, diamW H x y c * conj (diamW H x y c') :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c ∈ T, ∑ c' ∈ T, H c x * conj (H c' x) *
            conj (if c = c' then (Fintype.card n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
          rw [← hr c c', map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [diamW, map_mul, Complex.conj_conj]; ring
      _ = ∑ c ∈ T, (Fintype.card n : ℂ) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [Finset.sum_eq_single c]
          · simp only [↓reduceIte, Complex.conj_natCast]
            rw [mul_comm (H c x), hu c x, one_mul]
          · intro c' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hc h
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_conj] at this
  simpa using this

/-- For unimodular `H`, every squared class sum is at most `|T| ^ 2`. -/
theorem normSq_classSum_le (hu : Unimodular H) (T : Finset n) (x y : n) :
    Complex.normSq (classSum H T x y) ≤ (T.card : ℝ) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  have hn : ‖classSum H T x y‖ ≤ T.card := by
    calc ‖classSum H T x y‖ ≤ ∑ c ∈ T, ‖diamW H x y c‖ := norm_sum_le _ _
      _ = ∑ c ∈ T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have h := diamW_norm hu x y c
          have : Complex.normSq (diamW H x y c) = 1 := by
            rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]; simpa using h
          rw [Complex.normSq_eq_norm_sq] at this
          nlinarith [norm_nonneg (diamW H x y c)]
      _ = T.card := by simp
  nlinarith [norm_nonneg (classSum H T x y)]

/-- A matrix dominating a positive multiple of `1_T 1_Tᵀ` detects class
sums: `Δ(x, y) ≥ ε |z_y|²`. -/
theorem diam_ge_classSum {B : Matrix n n ℝ} {T : Finset n} {ε : ℝ}
    (hdom : (B - ε • Matrix.of fun c d => if c ∈ T ∧ d ∈ T then (1 : ℝ) else 0).PosSemidef)
    (x y : n) : ε * Complex.normSq (classSum H T x y) ≤ realDiam H B x y := by
  set E : Matrix n n ℝ := Matrix.of fun c d => if c ∈ T ∧ d ∈ T then (1 : ℝ) else 0
  have h0 := quadRe_nonneg hdom (diamW H x y)
  have hsplit : quadRe (B - ε • E) (diamW H x y) =
      realDiam H B x y - ε * quadRe E (diamW H x y) := by
    unfold quadRe realDiam
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hE : quadRe E (diamW H x y) = Complex.normSq (classSum H T x y) := by
    have hn : Complex.normSq (classSum H T x y) =
        (classSum H T x y * conj (classSum H T x y)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hn]
    unfold quadRe classSum
    rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
    simp only [E, Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul, Complex.re_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun c => ¬ c ∈ T)
      (fun c hc => by simp [(Finset.mem_filter.mp hc).2]), add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [hc, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun d => ¬ d ∈ T)
      (fun d hd => by simp [(Finset.mem_filter.mp hd).2]), add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp [hd]
  rw [hsplit, hE] at h0
  linarith

/-- **The support bound** (for Lemma 36.3): `N ≤ |{y | Δ(x, y) > 0}| · |T|`
when `B - ε 1_T 1_Tᵀ` is positive semidefinite, `ε > 0`, `T` nonempty. -/
theorem card_le_card_pos_mul (hu : Unimodular H) (hr : RowOrth H) {B : Matrix n n ℝ}
    {T : Finset n} (hT : T.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hdom : (B - ε • Matrix.of fun c d => if c ∈ T ∧ d ∈ T then (1 : ℝ) else 0).PosSemidef)
    (x : n) :
    Fintype.card n ≤ (Finset.univ.filter fun y => 0 < realDiam H B x y).card * T.card := by
  set Pos := Finset.univ.filter fun y => 0 < realDiam H B x y
  have hzero : ∀ y, y ∉ Pos → Complex.normSq (classSum H T x y) = 0 := by
    intro y hy
    have hle : realDiam H B x y ≤ 0 := by
      by_contra h; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
    have := diam_ge_classSum (H := H) hdom x y
    have hnn := Complex.normSq_nonneg (classSum H T x y)
    nlinarith
  have htot := sum_normSq_classSum hu hr T x
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Pos)] at htot
  rw [Finset.sum_eq_zero (fun y hy => hzero y (Finset.mem_filter.mp hy).2), add_zero] at htot
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at htot
  have hle : ∑ y ∈ Pos, Complex.normSq (classSum H T x y) ≤ Pos.card * (T.card : ℝ) ^ 2 := by
    calc ∑ y ∈ Pos, Complex.normSq (classSum H T x y) ≤ ∑ y ∈ Pos, (T.card : ℝ) ^ 2 :=
          Finset.sum_le_sum fun y _ => normSq_classSum_le hu T x y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [htot] at hle
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have : (Fintype.card n : ℝ) ≤ Pos.card * T.card := by
    have h2 : (Fintype.card n : ℝ) * T.card ≤ Pos.card * T.card * T.card := by nlinarith
    exact le_of_mul_le_mul_right h2 hTc
  exact_mod_cast this

/-- **Distinct rows of the diamond** (Lemma 36.3, the ratio count): among
the colours `y` with `Δ(x, y) > 0` there are pairwise distinct rows of `Δ`,
at least `|Comp| / |T|` of them. -/
theorem exists_distinctRows (hu : Unimodular H) (hr : RowOrth H) (hc : ColOrth H)
    {B : Matrix n n ℝ} (nn : ∀ a b, 0 ≤ B a b) (b : n) (Comp : Finset n)
    (path : ∀ a ∈ Comp, Relation.ReflTransGen (fun c d => 0 < B c d) b a)
    {T : Finset n} (hT : T.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hdom : (B - ε • Matrix.of fun c d => if c ∈ T ∧ d ∈ T then (1 : ℝ) else 0).PosSemidef)
    (x : n) :
    ∃ S : Finset n, (∀ y ∈ S, 0 < realDiam H B x y) ∧
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → realDiam H B y ≠ realDiam H B y') ∧
      Comp.card ≤ S.card * T.card := by
  classical
  set D := realDiam H B
  set Pos := Finset.univ.filter fun y => 0 < D x y
  -- one representative per distinct row
  set rows := Pos.image fun y => D y
  have hrep : ∀ r ∈ rows, ∃ y ∈ Pos, D y = r := fun r hr => by
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hr; exact ⟨y, hy, e⟩
  have : Nonempty n := ⟨x⟩
  choose! rep hrepPos hrepEq using hrep
  refine ⟨rows.image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (hrepPos r hr)).2
  · intro y hy y' hy' hne heq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy'
    rw [hrepEq r hr, hrepEq r' hr'] at heq
    exact hne (by rw [heq])
  · have hinj : Set.InjOn rep rows := fun r hr r' hr' e => by
      rw [← hrepEq r hr, ← hrepEq r' hr', e]
    rw [Finset.card_image_of_injOn hinj]
    -- each fibre of `Pos` over a row is in `{z | Δ(rep r, z) = σ}`
    have hfib : ∀ r ∈ rows, Comp.card * (Pos.filter fun y => D y = r).card ≤ Fintype.card n := by
      intro r hr
      refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
        (card_mul_card_eqSum_le hu hc nn b Comp path (rep r))
      intro z hz
      obtain ⟨-, hzr⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : D (rep r) z = D z z := by rw [hrepEq r hr, ← hzr]
      exact this.trans (diam_diag hu B z)
    have hPos : Pos.card = ∑ r ∈ rows, (Pos.filter fun y => D y = r).card :=
      by convert Finset.card_eq_sum_card_image (fun y => D y) Pos
    have hsum : Comp.card * Pos.card ≤ rows.card * Fintype.card n := by
      rw [hPos, Finset.mul_sum]
      calc ∑ r ∈ rows, Comp.card * (Pos.filter fun y => D y = r).card
          ≤ ∑ r ∈ rows, Fintype.card n := Finset.sum_le_sum hfib
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hlow := card_le_card_pos_mul hu hr hT hε hdom x
    have hN : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨x⟩
    by_contra hlt
    push Not at hlt
    have h1 : Comp.card * Pos.card * T.card ≤ rows.card * T.card * Fintype.card n := by
      calc Comp.card * Pos.card * T.card ≤ rows.card * Fintype.card n * T.card :=
            Nat.mul_le_mul_right _ hsum
        _ = rows.card * T.card * Fintype.card n := by ring
    have h2 : rows.card * T.card * Fintype.card n < Comp.card * Fintype.card n :=
      Nat.mul_lt_mul_of_pos_right hlt hN
    have h3 : Comp.card * Fintype.card n ≤ Comp.card * (Pos.card * T.card) :=
      Nat.mul_le_mul_left _ hlow
    have : Comp.card * (Pos.card * T.card) = Comp.card * Pos.card * T.card := by ring
    omega

end SymPlGH.Hardness.Ordinary
