module

public import SymPlGH.Paper.LoopGenerators.GradeWordLengths
public import SymPlGH.Paper.LoopGenerators.PrintedCoefficients

/-!
# Lemma 44.8 with the left side of (44.nnrm) in the place of `n_nrm`

With `k = n_num`, the cutoff `c = ℓ_cut ≥ 1` and `a = k²`, the exponent of a loop of length `L` at an infinite
factor has absolute value at most `(a c^a)^a c L`, the left side of (44.nnrm) times `L`; so Lemma 44.8 holds with
`(a c^a)^a c` in the place of `n_nrm`.

The exponents at the infinite factors are those of the proof of Lemma 44.8: with `T` the minor of `k₀` independent
rows on `k₀` places and `Δ = det T`, the image of a vector `u` in the free quotient is `θ u = Δ u - (u_T adj T) R₀`
on the `d₀` other places, and the exponents are the coordinates of `θ u` in a triangular basis of the lattice of the
images (`free_decomp_theta`, `exists_factors_short`). Cramer's rule in that basis, whose rows have absolute sums at
most `d₀ |Δ|`, bounds an exponent by `(d₀ |Δ|)^(d₀-1)` times the absolute sum of `θ u` (`abs_coord_le_pred`), and the
absolute sum of `θ u` is at most `n c^n c ‖u‖` for `n = d₀ + k₀` places (`cf_le_left`).

* `abs_adjugate_le_pred`: the cofactors of an `n × n` integer matrix with absolute row sums at most `ℓ` are at most
  `ℓ^(n-1)`.
* `abs_coord_le_pred`: Cramer's rule for coordinates in `d` independent integer rows of absolute sum at most `ρ`.
* `cf_le_left`: the exponents at the infinite factors are at most `(n ℓ^n)^n ℓ ‖u‖`.
* `exists_factors_short_left`, `LoopGraph.exists_loopFactors_short_left`: the cyclic factors with these bounds.
* `LoopGraph.exponents_of_loop_left`: Lemma 44.8 with `(a c^a)^a c` in the place of `n_nrm`, and the bound
  `(a c^a)^a c L` at an infinite factor.
* `LoopGraph.exponents_of_loop_nnrm`: Lemma 44.8 as stated, with `n_nrm`, from `exponents_of_loop_left` and
  (44.nnrm) (`nnrm_ineq'`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open Matrix SymPlGH.Decision.Spaces.Graded

/-- **The cofactors are bounded by `ℓ^(n-1)`** when every row of the `n × n` integer matrix has absolute sum at most
`ℓ`: a cofactor is a determinant with one row a unit vector. -/
theorem abs_adjugate_le_pred {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {ℓ : ℤ} (hM : ∀ i, rowSum M i ≤ ℓ)
    (i j : Fin n) : |adjugate M i j| ≤ ℓ ^ (n - 1) := by
  classical
  rw [adjugate_apply]
  refine (abs_det_le_prod_rowSum _).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : rowSum (M.updateRow j (Pi.single i 1)) j = 1 := by
    unfold rowSum
    simp only [updateRow_self]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hj, one_mul]
  calc ∏ k ∈ Finset.univ.erase j, rowSum (M.updateRow j (Pi.single i 1)) k
      ≤ ∏ _k ∈ Finset.univ.erase j, ℓ := by
        refine Finset.prod_le_prod₀ (fun k _ => rowSum_nonneg _ _) fun k hk => ?_
        have hk' : k ≠ j := Finset.ne_of_mem_erase hk
        unfold rowSum
        simp only [updateRow_ne hk']
        exact hM k
    _ = ℓ ^ (n - 1) := by simp [Finset.card_erase_of_mem]

/-- **Coordinates in an independent family** (Cramer's rule): for `d` integer rows of absolute sum at most `ρ`,
independent over `ℤ`, the coordinates of `x = Σ_k c_k b_k` are at most `ρ^(d-1) Σ_j |x_j|`. -/
theorem abs_coord_le_pred {d : ℕ} (b : Fin d → Fin d → ℤ) {ρ : ℤ} (hrow : ∀ k, ∑ j, |b k j| ≤ ρ)
    (hinj : ∀ c c' : Fin d → ℤ, ∑ j, c j • b j = ∑ j, c' j • b j → c = c') (c : Fin d → ℤ) (k : Fin d) :
    |c k| ≤ ρ ^ (d - 1) * ∑ j, |(∑ i, c i • b i) j| := by
  classical
  set B : Matrix (Fin d) (Fin d) ℤ := Matrix.of b with hBdef
  have hx : (∑ i, c i • b i) = Matrix.vecMul c B := by
    funext j; simp [Matrix.vecMul, dotProduct, B, Finset.sum_apply]
  have hdet : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    apply hinj v 0
    have e1 : (∑ i, v i • b i) = Matrix.vecMul v B := by
      funext j; simp [Matrix.vecMul, dotProduct, B, Finset.sum_apply]
    rw [e1, hv0]
    simp
  have hc : B.det • c = Matrix.vecMul (Matrix.vecMul c B) B.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate]
    funext j
    simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    ring
  have hk := congrFun hc k
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hk
  have h1 : |c k| ≤ |B.det * c k| := by
    rw [abs_mul]
    have : 1 ≤ |B.det| := Int.one_le_abs hdet
    nlinarith [abs_nonneg (c k)]
  rw [hk] at h1
  refine h1.trans ?_
  rw [hx, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_adjugate_le_pred B (fun i => hrow i) j k) (abs_nonneg _)

/-- `(n ℓ^n)^n ℓ ≤ (a ℓ^a)^a ℓ` for `n ≤ a` and `ℓ ≥ 1`. -/
theorem pow_mul_pow_le {ℓ n a : ℕ} (hℓ : 1 ≤ ℓ) (h : n ≤ a) : (n * ℓ ^ n) ^ n * ℓ ≤ (a * ℓ ^ a) ^ a * ℓ := by
  refine Nat.mul_le_mul_right _ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact Nat.one_le_pow _ _ (Nat.mul_pos ha (pow_pos hℓ a))
  · have hx : 1 ≤ n * ℓ ^ n := Nat.mul_pos hn (pow_pos hℓ n)
    have hxy : n * ℓ ^ n ≤ a * ℓ ^ a := Nat.mul_le_mul h (Nat.pow_le_pow_right hℓ h)
    calc (n * ℓ ^ n) ^ n ≤ (a * ℓ ^ a) ^ n := Nat.pow_le_pow_left hxy n
      _ ≤ (a * ℓ ^ a) ^ a := Nat.pow_le_pow_right (hx.trans hxy) h

/-- **The exponents at the infinite factors** (proof of Lemma 44.8(a)): let `T` be the minor of the rows `r0` on the
places `S`, `θ u = det T · u - (u_S adj T) R₀`, and `J` the other `d` places. If `u₀` are lifts with
`cf (u₀ k) = e_k`, `θ (u - Σ cf u k · u₀ k) = 0` and `|θ (u₀ k)| ≤ d |det T|`, then for rows of absolute sum at most
`ℓ ≥ 1` on `n` places every coordinate `cf u k` is at most `(n ℓ^n)^n ℓ ‖u‖`. -/
theorem cf_le_left {m n n0 d : ℕ} (R : Fin m → Fin n → ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ (ℓ : ℤ)) (r0 : Fin n0 → Fin m) (S : Fin n0 → Fin n) (hS : Function.Injective S)
    (J : Fin d → Fin n) (hJ : Function.Injective J) (hJS : ∀ k, J k ∉ Set.range S)
    (hcov : ∀ j, j ∈ Set.range J ∨ ∀ v, LatticeFactors.theta R r0 S v j = 0)
    (u₀ : Fin d → Fin n → ℤ) (cf : (Fin n → ℤ) →+ (Fin d → ℤ))
    (ht₀ : ∀ v, LatticeFactors.theta R r0 S (v - ∑ k, cf v k • u₀ k) = 0)
    (hcfu₀ : ∀ k, cf (u₀ k) = Pi.single k 1)
    (hcf0 : ∀ v, LatticeFactors.theta R r0 S v = 0 → cf v = 0)
    (hθu : ∀ k, ∑ j, |LatticeFactors.theta R r0 S (u₀ k) j| ≤ d * |(LatticeFactors.Mx R r0 S).det|)
    (v : Fin n → ℤ) (k : Fin d) :
    |cf v k| ≤ ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n * ℓ * ∑ j, |v j| := by
  classical
  have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact k.elim0)
  -- the places of the minor and the others are disjoint
  have h3 : n0 + d ≤ n := by
    have hinj : Function.Injective (Sum.elim S J) := by
      rintro (x | x) (y | y) h
      · simp only [Sum.elim_inl] at h; rw [hS h]
      · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd ⟨x, h⟩ (hJS y)
      · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd ⟨y, h.symm⟩ (hJS x)
      · simp only [Sum.elim_inr] at h; rw [hJ h]
    simpa using Fintype.card_le_of_injective _ hinj
  have hn1 : 1 ≤ n := by omega
  -- the triangular basis: the rows `θ (u₀ k)` at the places `J`
  let Bm : Fin d → Fin d → ℤ := fun k k' => LatticeFactors.theta R r0 S (u₀ k) (J k')
  have hθJv : ∀ w : Fin n → ℤ, (∀ k', LatticeFactors.theta R r0 S w (J k') = 0) →
      LatticeFactors.theta R r0 S w = 0 := by
    intro w hw; funext j
    rcases hcov j with ⟨k', rfl⟩ | h
    · exact hw k'
    · exact h w
  have hexp : ∀ c : Fin d → ℤ, ∑ i, c i • Bm i =
      fun k' => LatticeFactors.theta R r0 S (∑ i, c i • u₀ i) (J k') := by
    intro c; funext k'
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]; rfl
  have hcf : ∀ c : Fin d → ℤ, cf (∑ i, c i • u₀ i) = c := by
    intro c
    simp only [map_sum, map_zsmul, hcfu₀]
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hinjB : ∀ c c' : Fin d → ℤ, ∑ j, c j • Bm j = ∑ j, c' j • Bm j → c = c' := by
    intro c c' h
    rw [hexp, hexp] at h
    have h0 : LatticeFactors.theta R r0 S (∑ i, c i • u₀ i - ∑ i, c' i • u₀ i) = 0 := by
      apply hθJv; intro k'
      rw [map_sub, Pi.sub_apply]
      have : LatticeFactors.theta R r0 S (∑ i, c i • u₀ i) (J k') =
          LatticeFactors.theta R r0 S (∑ i, c' i • u₀ i) (J k') := congrFun h k'
      rw [this, sub_self]
    have hc := hcf0 _ h0
    rw [map_sub, hcf, hcf, sub_eq_zero] at hc
    exact hc
  have hrowB : ∀ k', ∑ j, |Bm k' j| ≤ max 1 ((d : ℤ) * |(LatticeFactors.Mx R r0 S).det|) := by
    intro k'
    refine le_max_of_le_right ?_
    exact (sum_comp_inj_le (fun j => |LatticeFactors.theta R r0 S (u₀ k') j|) (fun _ => abs_nonneg _) J hJ).trans
      (hθu k')
  have hx : (∑ i, cf v i • Bm i) = fun k' => LatticeFactors.theta R r0 S v (J k') := by
    rw [hexp]; funext k'
    have := congrFun (ht₀ v) (J k')
    rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hcoord : |cf v k| ≤ max 1 ((d : ℤ) * |(LatticeFactors.Mx R r0 S).det|) ^ (d - 1) *
      ∑ k', |LatticeFactors.theta R r0 S v (J k')| := by
    have := abs_coord_le_pred Bm hrowB hinjB (cf v) k
    rw [hx] at this
    exact this
  -- the absolute sum of `θ v` at the places `J`
  have hsumv : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpow : (ℓ : ℤ) ^ n0 ≤ (ℓ : ℤ) ^ n := pow_le_pow_right₀ hℓz (by omega)
  have hdtb : |(LatticeFactors.Mx R r0 S).det| ≤ (ℓ : ℤ) ^ n := (abs_det_le_pow R r0 S hS hR).trans hpow
  have hrowM : ∀ i, rowSum (LatticeFactors.Mx R r0 S) i ≤ (ℓ : ℤ) := fun i =>
    (sum_comp_inj_le (fun j => |R (r0 i) j|) (fun _ => abs_nonneg _) S hS).trans (hR (r0 i))
  have hadj : ∀ s' t, |Matrix.adjugate (LatticeFactors.Mx R r0 S) s' t| ≤ (ℓ : ℤ) ^ n := fun s' t =>
    (abs_adjugate_le _ hℓz hrowM s' t).trans hpow
  have hq : ∀ t, |LatticeFactors.qv R r0 S v t| ≤ (ℓ : ℤ) ^ n * ∑ j, |v j| := by
    intro t
    unfold LatticeFactors.qv
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |v (S s') * Matrix.adjugate (LatticeFactors.Mx R r0 S) s' t|
        ≤ ∑ s', (ℓ : ℤ) ^ n * |v (S s')| := Finset.sum_le_sum fun s' _ => by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hadj s' t) (abs_nonneg _)
      _ = (ℓ : ℤ) ^ n * ∑ s', |v (S s')| := by rw [Finset.mul_sum]
      _ ≤ (ℓ : ℤ) ^ n * ∑ j, |v j| := mul_le_mul_of_nonneg_left
          (sum_comp_inj_le (fun j => |v j|) (fun _ => abs_nonneg _) S hS) (by positivity)
  have hterm : ∀ k', |LatticeFactors.theta R r0 S v (J k')| ≤
      |(LatticeFactors.Mx R r0 S).det| * |v (J k')| +
        ∑ t, |LatticeFactors.qv R r0 S v t| * |R (r0 t) (J k')| := by
    intro k'
    rw [LatticeFactors.theta_apply]
    refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul]
  have e2 : ∑ k', ∑ t, |LatticeFactors.qv R r0 S v t| * |R (r0 t) (J k')| =
      ∑ t, |LatticeFactors.qv R r0 S v t| * ∑ k', |R (r0 t) (J k')| := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hθv : ∑ k', |LatticeFactors.theta R r0 S v (J k')| ≤ (n : ℤ) * (ℓ : ℤ) ^ n * ℓ * ∑ j, |v j| := by
    calc ∑ k', |LatticeFactors.theta R r0 S v (J k')|
        ≤ ∑ k', (|(LatticeFactors.Mx R r0 S).det| * |v (J k')| +
            ∑ t, |LatticeFactors.qv R r0 S v t| * |R (r0 t) (J k')|) :=
          Finset.sum_le_sum fun k' _ => hterm k'
      _ = |(LatticeFactors.Mx R r0 S).det| * ∑ k', |v (J k')| +
            ∑ t, |LatticeFactors.qv R r0 S v t| * ∑ k', |R (r0 t) (J k')| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, e2]
      _ ≤ (ℓ : ℤ) ^ n * ∑ j, |v j| + ∑ _t : Fin n0, (ℓ : ℤ) ^ n * (∑ j, |v j|) * ℓ := by
          refine add_le_add (mul_le_mul hdtb (sum_comp_inj_le (fun j => |v j|) (fun _ => abs_nonneg _) J hJ)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) (Finset.sum_le_sum fun t _ => ?_)
          exact mul_le_mul (hq t)
            ((sum_comp_inj_le (fun j => |R (r0 t) j|) (fun _ => abs_nonneg _) J hJ).trans (hR _))
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = ((n0 : ℤ) * ℓ + 1) * ((ℓ : ℤ) ^ n * ∑ j, |v j|) := by simp; ring
      _ ≤ (n : ℤ) * ℓ * ((ℓ : ℤ) ^ n * ∑ j, |v j|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((n0 : ℤ) + 1) ≤ n := by exact_mod_cast (show n0 + 1 ≤ n by omega)
          nlinarith
      _ = (n : ℤ) * (ℓ : ℤ) ^ n * ℓ * ∑ j, |v j| := by ring
  -- the bound
  have hρ : max 1 ((d : ℤ) * |(LatticeFactors.Mx R r0 S).det|) ≤ (n : ℤ) * (ℓ : ℤ) ^ n := by
    have h1 : (1 : ℤ) ≤ (ℓ : ℤ) ^ n := one_le_pow₀ hℓz
    have hn1z : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    refine max_le (by nlinarith) (mul_le_mul (by exact_mod_cast (show d ≤ n by omega)) hdtb (abs_nonneg _)
      (by positivity))
  have hP1 : (1 : ℤ) ≤ (n : ℤ) * (ℓ : ℤ) ^ n := (le_max_left _ _).trans hρ
  calc |cf v k| ≤ max 1 ((d : ℤ) * |(LatticeFactors.Mx R r0 S).det|) ^ (d - 1) *
        ∑ k', |LatticeFactors.theta R r0 S v (J k')| := hcoord
    _ ≤ ((n : ℤ) * (ℓ : ℤ) ^ n) ^ (d - 1) * ((n : ℤ) * (ℓ : ℤ) ^ n * ℓ * ∑ j, |v j|) :=
        mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hρ _) hθv
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = ((n : ℤ) * (ℓ : ℤ) ^ n) ^ (d - 1 + 1) * ℓ * ∑ j, |v j| := by rw [pow_succ]; ring
    _ = ((n : ℤ) * (ℓ : ℤ) ^ n) ^ d * ℓ * ∑ j, |v j| := by rw [Nat.sub_add_cancel hd1]
    _ ≤ ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n * ℓ * ∑ j, |v j| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega))
          (by positivity)) hsumv

/-- **The cyclic factors of `ℤ^n / L`, with short generators**, for integer rows of absolute sum at most `ℓ`: at most `n`
factors of orders `a i ≠ 1` (`0` for an infinite factor) at most `ℓ^n`, generators of absolute sum at most
`n + n ℓ` (`genShort n ℓ`), and coordinates `φ`, additive modulo the orders, that vanish modulo the orders exactly on the row
lattice, are the unit vectors at the generators, and are bounded linearly in the absolute sum of the vector; at an
infinite factor the coordinate is at most `(n ℓ^n)^n ℓ` times the absolute sum of the vector (Lemma 44.8), and at a
finite factor of order `a` it lies in `[0, a)`. -/
theorem exists_factors_short_left {m n : ℕ} (R : Fin m → Fin n → ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ (ℓ : ℤ)) :
    ∃ (s : ℕ) (a : Fin s → ℕ) (G : Fin s → Fin n → ℤ) (φ : (Fin n → ℤ) → Fin s → ℤ),
      s ≤ n ∧ (∀ i, a i ≠ 1 ∧ a i ≤ ℓ ^ n) ∧ (∀ i, ∑ j, |G i j| ≤ (genShort n ℓ : ℤ)) ∧
      (∀ v, (∀ i, φ v i % (a i : ℤ) = 0) ↔ ∃ c : Fin m → ℤ, ∀ j, v j = ∑ i, c i * R i j) ∧
      (∀ v w i, (φ (v + w) i - (φ v i + φ w i)) % (a i : ℤ) = 0) ∧
      (∀ v w i, (φ (v - w) i - (φ v i - φ w i)) % (a i : ℤ) = 0) ∧
      (∀ i, φ (G i) = Pi.single i 1) ∧
      ∀ v i, |φ v i| ≤ (ℓ : ℤ) ^ n + (cfB n ℓ : ℤ) * ∑ j, |v j| ∧
        (a i = 0 → |φ v i| ≤ ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n * ℓ * ∑ j, |v j|) ∧
        (a i ≠ 0 → 0 ≤ φ v i ∧ φ v i < a i) := by
  classical
  obtain ⟨n0, r0, S, hS, hdet, hspan⟩ := exists_rowBasis R
  set dt := (LatticeFactors.Mx R r0 S).det with hdt
  have hdet' : dt ≠ 0 := hdet
  have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hn0 : n0 ≤ n := by simpa using Fintype.card_le_of_injective S hS
  have hpow : (ℓ : ℤ) ^ n0 ≤ (ℓ : ℤ) ^ n := pow_le_pow_right₀ hℓz hn0
  have hdtb : |dt| ≤ (ℓ : ℤ) ^ n := (abs_det_le_pow R r0 S hS hR).trans hpow
  set θ := LatticeFactors.theta R r0 S
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.ker θ.toIntLinearMap
  have memN : ∀ v, v ∈ N ↔ θ v = 0 := fun v => LinearMap.mem_ker
  let L : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range R)
  have memL : ∀ v, v ∈ L ↔ ∃ c : Fin m → ℤ, ∀ j, v j = ∑ i, c i * R i j := by
    intro v
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, fun j => by rw [← hc]; simp [Finset.sum_apply]⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by funext j; rw [hc]; simp [Finset.sum_apply]⟩
  have hLN : L ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (memN _).2 (LatticeFactors.theta_eq_zero_of_span R r0 S _ (hspan i))
  have hD : ∀ x ∈ N, dt • x ∈ L := by
    intro x hx
    rw [memL]
    have h := fun j => LatticeFactors.det_mul_eq R r0 S x ((memN x).1 hx) j
    refine ⟨fun i => ∑ t, if r0 t = i then LatticeFactors.qv R r0 S x t else 0, fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, h j]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  obtain ⟨o, bO, a, ha, hmem⟩ := torsion_decomp L N hLN dt hdet' hD
  -- the columns outside the minor
  let Jf : Finset (Fin n) := Finset.univ.filter fun j => j ∉ Set.range S
  let eJ := Jf.equivFin
  set d := Jf.card
  let J : Fin d → Fin n := fun k => (eJ.symm k).1
  have hJ : Function.Injective J := fun k k' h => eJ.symm.injective (Subtype.ext h)
  have hJS : ∀ k, J k ∉ Set.range S := fun k => (Finset.mem_filter.1 (eJ.symm k).2).2
  have hJr : ∀ j, j ∉ Set.range S → j ∈ Set.range J := fun j hj =>
    ⟨eJ ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, by simp [J]⟩
  have hθJ : ∀ k, θ (Pi.single (J k) 1) = dt • Pi.single (J k) 1 :=
    fun k => LatticeFactors.theta_single_notS R r0 S (J k) (hJS k)
  have hcov : ∀ j, j ∈ Set.range J ∨ ∀ v, θ v j = 0 := by
    intro j
    by_cases hj : j ∈ Set.range S
    · obtain ⟨s', rfl⟩ := hj; exact Or.inr fun v => LatticeFactors.theta_S R r0 S v s'
    · exact Or.inl (hJr j hj)
  -- bounds on the minor
  have hrowM : ∀ i, rowSum (LatticeFactors.Mx R r0 S) i ≤ (ℓ : ℤ) := fun i =>
    (sum_comp_inj_le (fun j => |R (r0 i) j|) (fun _ => abs_nonneg _) S hS).trans (hR (r0 i))
  have hadj : ∀ s' t, |Matrix.adjugate (LatticeFactors.Mx R r0 S) s' t| ≤ (ℓ : ℤ) ^ n := fun s' t =>
    (abs_adjugate_le _ hℓz hrowM s' t).trans hpow
  have hent : ∀ i j, |R i j| ≤ (ℓ : ℤ) := fun i j =>
    (Finset.single_le_sum (f := fun j => |R i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hR i)
  set Bθ : ℤ := (ℓ : ℤ) ^ n + n * (n * (ℓ : ℤ) ^ n) * ℓ with hBθ
  have hB0 : 0 ≤ Bθ := by positivity
  have hB : ∀ j i, |θ (Pi.single j 1) i| ≤ Bθ := by
    intro j i
    have hq : ∀ t, |LatticeFactors.qv R r0 S (Pi.single j 1) t| ≤ n * (ℓ : ℤ) ^ n := by
      intro t
      unfold LatticeFactors.qv
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s', |(Pi.single j 1 : Fin n → ℤ) (S s') * Matrix.adjugate (LatticeFactors.Mx R r0 S) s' t|
          ≤ ∑ _s' : Fin n0, (ℓ : ℤ) ^ n := Finset.sum_le_sum fun s' _ => by
            rw [abs_mul]
            have : |(Pi.single j 1 : Fin n → ℤ) (S s')| ≤ 1 := by
              simp only [Pi.single_apply]; split_ifs <;> simp
            calc _ ≤ 1 * (ℓ : ℤ) ^ n := mul_le_mul this (hadj s' t) (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = n0 * (ℓ : ℤ) ^ n := by simp
        _ ≤ n * (ℓ : ℤ) ^ n := by gcongr
    rw [LatticeFactors.theta_apply]
    refine (abs_sub _ _).trans ?_
    have h1 : |dt * (Pi.single j 1 : Fin n → ℤ) i| ≤ (ℓ : ℤ) ^ n := by
      rw [abs_mul]
      have : |(Pi.single j 1 : Fin n → ℤ) i| ≤ 1 := by simp only [Pi.single_apply]; split_ifs <;> simp
      nlinarith [abs_nonneg dt]
    have h2 : |∑ t, LatticeFactors.qv R r0 S (Pi.single j 1) t * R (r0 t) i| ≤ n * (n * (ℓ : ℤ) ^ n) * ℓ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t, |LatticeFactors.qv R r0 S (Pi.single j 1) t * R (r0 t) i|
          ≤ ∑ _t : Fin n0, n * (ℓ : ℤ) ^ n * ℓ := Finset.sum_le_sum fun t _ => by
            rw [abs_mul]; exact mul_le_mul (hq t) (hent _ _) (abs_nonneg _) (by positivity)
        _ = n0 * (n * (ℓ : ℤ) ^ n * ℓ) := by simp
        _ ≤ n * (n * (ℓ : ℤ) ^ n * ℓ) := by gcongr
        _ = n * (n * (ℓ : ℤ) ^ n) * ℓ := by ring
    rw [hBθ]; linarith
  obtain ⟨u₀, cf, ht₀, hcfu₀, hcf0, hθu, hcfb⟩ := free_decomp_theta θ dt hdet' J hJ hθJ hcov Bθ hB0 hB
  have hleft := cf_le_left R hℓ hR r0 S hS J hJ hJS hcov u₀ cf ht₀ hcfu₀ hcf0 hθu
  -- reduction modulo the basis rows by the integer parts of the Cramer coefficients
  let red : (Fin n → ℤ) → Fin n → ℤ := fun x => x - ∑ t, (LatticeFactors.qv R r0 S x t / dt) • R (r0 t)
  have hθrow : ∀ t, θ (R (r0 t)) = 0 := fun t => (memN _).1 (hLN (Submodule.subset_span ⟨r0 t, rfl⟩))
  have hθR : ∀ x, θ (x - red x) = 0 := by
    intro x
    simp only [red, sub_sub_cancel, map_sum, map_zsmul, hθrow, smul_zero, Finset.sum_const_zero]
  have hθred : ∀ x, θ (red x) = θ x := fun x => by
    have h := hθR x
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hcfred : ∀ x, cf (red x) = cf x := fun x => by
    have h := hcf0 _ (hθR x)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hred_le : ∀ x, |dt| * ∑ j, |red x j| ≤ ∑ j, |θ x j| + |dt| * (n0 * ℓ) := by
    intro x
    have e : ∀ j, dt * red x j = θ x j + ∑ t, (LatticeFactors.qv R r0 S x t % dt) * R (r0 t) j := by
      intro j
      have hm : ∀ t, LatticeFactors.qv R r0 S x t % dt * R (r0 t) j =
          LatticeFactors.qv R r0 S x t * R (r0 t) j - dt * (LatticeFactors.qv R r0 S x t / dt * R (r0 t) j) := by
        intro t; rw [Int.emod_def]; ring
      rw [LatticeFactors.theta_apply, ← hdt, Finset.sum_congr rfl fun t _ => hm t, Finset.sum_sub_distrib]
      simp only [red, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      ring
    have hj : ∀ j, |dt| * |red x j| ≤ |θ x j| + |dt| * ∑ t, |R (r0 t) j| := by
      intro j
      rw [← abs_mul, e j]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (Int.emod_nonneg _ hdet')]
      exact (Int.emod_lt_abs _ hdet').le
    have hRs : ∑ j, ∑ t, |R (r0 t) j| ≤ n0 * ℓ := by
      calc ∑ j, ∑ t, |R (r0 t) j| = ∑ t, ∑ j, |R (r0 t) j| := Finset.sum_comm
        _ ≤ ∑ _t : Fin n0, (ℓ : ℤ) := Finset.sum_le_sum fun t _ => hR _
        _ = n0 * ℓ := by simp
    have hpos : 0 < |dt| := abs_pos.2 hdet'
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hRs hpos.le)
  -- the reduced lifts of the free part
  let u : Fin d → Fin n → ℤ := fun k => red (u₀ k)
  have ht : ∀ v, θ (v - ∑ k, cf v k • u k) = 0 := by
    intro v
    have h := ht₀ v
    simp only [map_sub, map_sum, map_zsmul] at h ⊢
    simpa only [u, hθred] using h
  have hcfu : ∀ k, cf (u k) = Pi.single k 1 := fun k => (hcfred _).trans (hcfu₀ k)
  have hdn : d ≤ n := by simpa using Fintype.card_le_of_injective J hJ
  have hub : ∀ k, ∑ j, |u k j| ≤ d + n0 * ℓ := by
    intro k
    have hpos : 0 < |dt| := abs_pos.2 hdet'
    have h1 : |dt| * ∑ j, |u k j| ≤ |dt| * (d + n0 * ℓ) := by
      have := (hred_le (u₀ k)).trans (add_le_add (hθu k) le_rfl)
      linarith
    exact le_of_mul_le_mul_left h1 hpos
  -- the part in the saturation
  have htN : ∀ v, v - ∑ k, cf v k • u k ∈ N := fun v => (memN _).2 (ht v)
  let tv : (Fin n → ℤ) → N := fun v => ⟨v - ∑ k, cf v k • u k, htN v⟩
  have htv_add : ∀ v w, tv (v + w) = tv v + tv w := by
    intro v w; apply Subtype.ext
    simp only [tv, Submodule.coe_add, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  have htv_sub : ∀ v w, tv (v - w) = tv v - tv w := by
    intro v w; apply Subtype.ext
    simp only [tv, Submodule.coe_sub, map_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel
  let rv : (Fin n → ℤ) → Fin o → ℤ := fun v i => bO.repr (tv v) i
  have hr_add : ∀ v w i, rv (v + w) i = rv v i + rv w i := by intro v w i; simp [rv, htv_add]
  have hr_sub : ∀ v w i, rv (v - w) i = rv v i - rv w i := by intro v w i; simp [rv, htv_sub]
  -- the torsion indices: nontrivial factors
  let I := {i : Fin o // (a i).natAbs ≠ 1}
  let eI := Fintype.equivFin I
  set tI := Fintype.card I
  let A : Fin tI → ℤ := fun i => ((a (eI.symm i).1).natAbs : ℤ)
  have hA2 : ∀ i, 2 ≤ A i := by
    intro i
    have h1 := (eI.symm i).2
    have h0 : (a (eI.symm i).1).natAbs ≠ 0 := by simpa using (ha (eI.symm i).1).1
    simp only [A]; omega
  have hgS : (genShort n ℓ : ℤ) = n + n * ℓ := by simp only [genShort]; push_cast; ring
  have hAle : ∀ i, A i ≤ (ℓ : ℤ) ^ n := by
    intro i
    have hle := Int.natAbs_le_of_dvd_ne_zero (ha (eI.symm i).1).2 hdet'
    have : dt.natAbs ≤ ℓ ^ n := by
      have := hdtb
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    have h2 : (a (eI.symm i).1).natAbs ≤ ℓ ^ n := hle.trans this
    simp only [A]
    exact_mod_cast h2
  refine ⟨tI + d, Fin.append (fun i => (a (eI.symm i).1).natAbs) (fun _ => 0),
    Fin.append (fun i => red (bO (eI.symm i).1 : Fin n → ℤ)) u,
    fun v => Fin.append (fun i => rv v (eI.symm i).1 % A i) (cf v), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · -- the coordinates are bounded
    intro v i
    have hsum : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hc0 : (0 : ℤ) ≤ (cfB n ℓ : ℤ) * ∑ j, |v j| := mul_nonneg (Nat.cast_nonneg _) hsum
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      have hA := hA2 i
      have h0 := Int.emod_nonneg (rv v (eI.symm i).1) (by omega : A i ≠ 0)
      have h1 := Int.emod_lt_of_pos (rv v (eI.symm i).1) (by omega : (0 : ℤ) < A i)
      have h2 := hAle i
      refine ⟨?_, fun h => ?_, fun _ => ⟨h0, h1⟩⟩
      · rw [abs_of_nonneg h0]; linarith
      · exfalso; simp only [A] at hA; omega
    · simp only [Fin.append_right]
      refine ⟨?_, fun _ => hleft v k, fun h => absurd rfl h⟩
      refine (hcfb v k).trans ?_
      have hdn : d ≤ n := by simpa using Fintype.card_le_of_injective J hJ
      have hdtn : |dt| ≤ (ℓ : ℤ) ^ n := hdtb
      have hbase : max 1 ((d : ℤ) * |dt|) ≤ max 1 ((n : ℤ) * (ℓ : ℤ) ^ n) :=
        max_le_max le_rfl (mul_le_mul (by exact_mod_cast hdn) hdtn (abs_nonneg _) (by positivity))
      have hpow : max 1 ((d : ℤ) * |dt|) ^ d ≤ max 1 ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n :=
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hbase d).trans
          (pow_le_pow_right₀ (le_max_left _ _) hdn)
      have hlin : (d : ℤ) * Bθ * ∑ j, |v j| ≤ (n : ℤ) * Bθ * ∑ j, |v j| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hdn) hB0) hsum
      have hcast : (cfB n ℓ : ℤ) = max 1 ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n * ((n : ℤ) * Bθ) := by
        simp only [cfB, hBθ]; push_cast; ring
      have hP : (0 : ℤ) ≤ (ℓ : ℤ) ^ n := by positivity
      calc max 1 ((d : ℤ) * |dt|) ^ d * ((d : ℤ) * Bθ * ∑ j, |v j|)
          ≤ max 1 ((n : ℤ) * (ℓ : ℤ) ^ n) ^ n * ((n : ℤ) * Bθ * ∑ j, |v j|) :=
            mul_le_mul hpow hlin (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) hsum)
              (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
        _ = (cfB n ℓ : ℤ) * ∑ j, |v j| := by rw [hcast]; ring
        _ ≤ (ℓ : ℤ) ^ n + (cfB n ℓ : ℤ) * ∑ j, |v j| := by linarith
  · -- the number of factors
    have h1 : tI ≤ o := by
      have := Fintype.card_subtype_le (fun i : Fin o => (a i).natAbs ≠ 1)
      rw [Fintype.card_fin] at this; exact this
    have h2 : o ≤ n0 := by
      have hli : LinearIndependent ℤ (fun i : Fin o => fun s' => (bO i : Fin n → ℤ) (S s')) := by
        rw [linearIndependent_iff']
        intro fs g hg i hi
        set x : N := ∑ i ∈ fs, g i • bO i with hxdef
        have hxS : ∀ s', (x : Fin n → ℤ) (S s') = 0 := by
          intro s'
          have := congrFun hg s'
          simpa [hxdef, Finset.sum_apply] using this
        have hx0 : (x : Fin n → ℤ) = 0 :=
          LatticeFactors.eq_zero_of_theta R r0 S hdet' x ((memN _).1 x.2) hxS
        exact (linearIndependent_iff'.1 bO.linearIndependent) fs g (Subtype.ext hx0) i hi
      simpa using hli.fintype_card_le_finrank
    have h3 : n0 + d ≤ n := by
      have hinj : Function.Injective (Sum.elim S J) := by
        rintro (x | x) (y | y) h
        · simp only [Sum.elim_inl] at h; rw [hS h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd ⟨x, h⟩ (hJS y)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd ⟨y, h.symm⟩ (hJS x)
        · simp only [Sum.elim_inr] at h; rw [hJ h]
      simpa using Fintype.card_le_of_injective _ hinj
    omega
  · -- the orders
    intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      refine ⟨(eI.symm i).2, ?_⟩
      have hle := Int.natAbs_le_of_dvd_ne_zero (ha (eI.symm i).1).2 hdet'
      have : dt.natAbs ≤ ℓ ^ n := by
        have := hdtb
        rw [← Int.natCast_natAbs] at this
        exact_mod_cast this
      exact hle.trans this
    · simp only [Fin.append_right]; exact ⟨by simp, Nat.zero_le _⟩
  · -- the generators are bounded
    intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      set x : Fin n → ℤ := (bO (eI.symm i).1 : Fin n → ℤ)
      have hx := fun j => LatticeFactors.det_mul_eq R r0 S x ((memN x).1 (bO _).2) j
      have hrj : ∀ j, |red x j| ≤ ∑ t, |R (r0 t) j| := by
        intro j
        have e : dt * red x j = ∑ t, (LatticeFactors.qv R r0 S x t % dt) * R (r0 t) j := by
          simp only [red, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
          rw [hx j, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Int.emod_def]; ring
        have h1 : |dt| * |red x j| ≤ |dt| * ∑ t, |R (r0 t) j| := by
          rw [← abs_mul, e, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_of_nonneg (Int.emod_nonneg _ hdet')]
          exact (Int.emod_lt_abs _ hdet').le
        exact le_of_mul_le_mul_left h1 (abs_pos.2 hdet')
      calc ∑ j, |red x j| ≤ ∑ j, ∑ t, |R (r0 t) j| := Finset.sum_le_sum fun j _ => hrj j
        _ = ∑ t, ∑ j, |R (r0 t) j| := Finset.sum_comm
        _ ≤ ∑ _t : Fin n0, (ℓ : ℤ) := Finset.sum_le_sum fun t _ => hR _
        _ = n0 * ℓ := by simp
        _ ≤ n * ℓ := by gcongr
        _ ≤ genShort n ℓ := by
          rw [hgS]
          have : (0 : ℤ) ≤ n := by positivity
          linarith
    · simp only [Fin.append_right]
      refine (hub k).trans ?_
      rw [hgS]
      have h1 : (d : ℤ) ≤ n := by exact_mod_cast hdn
      have h2 : (n0 : ℤ) * ℓ ≤ n * ℓ := by gcongr
      linarith
  · -- the kernel is the row lattice
    intro v
    rw [← memL]
    constructor
    · intro h
      have hcf : cf v = 0 := by
        funext k
        have := h (Fin.natAdd tI k)
        simpa [Fin.append_right] using this
      have htv : (tv v : Fin n → ℤ) = v := by simp [tv, hcf]
      have hL := (hmem (tv v)).2 (fun i => ?_)
      · rwa [htv] at hL
      · by_cases hi : (a i).natAbs = 1
        · exact Int.natAbs_dvd.1 (by rw [hi]; exact one_dvd _)
        · have := h (Fin.castAdd d (eI ⟨i, hi⟩))
          simp only [Fin.append_left, Equiv.symm_apply_apply] at this
          exact Int.natAbs_dvd.1 (Int.dvd_of_emod_eq_zero (by simpa [A] using this))
    · intro hv i
      have hvN : v ∈ N := hLN hv
      have hcf : cf v = 0 := hcf0 v ((memN v).1 hvN)
      have htv : tv v = ⟨v, hvN⟩ := Subtype.ext (by simp [tv, hcf])
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · simp only [Fin.append_left]
        have hd := (hmem ⟨v, hvN⟩).1 hv (eI.symm i).1
        have : rv v (eI.symm i).1 % A i = 0 :=
          Int.emod_eq_zero_of_dvd (Int.natAbs_dvd.2 (by simpa [rv, htv] using hd))
        rw [this]; simp
      · simp [Fin.append_right, hcf]
  · -- additivity
    intro v w i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      rw [hr_add]; exact emod_add_sub _ _ _
    · simp [Fin.append_right, map_add]
  · intro v w i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      rw [hr_sub]; exact emod_sub_sub _ _ _
    · simp [Fin.append_right, map_sub]
  · -- the generators are the unit vectors
    intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · funext i'
      simp only [Fin.append_left]
      set x : Fin n → ℤ := (bO (eI.symm i).1 : Fin n → ℤ)
      have hl : x - red x ∈ L := by
        simp only [red, sub_sub_cancel]
        exact L.sum_mem fun t _ => L.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      have hredN : red x ∈ N := by
        have : red x = x - (x - red x) := by abel
        rw [this]; exact N.sub_mem (bO _).2 (hLN hl)
      have hcf : cf (red x) = 0 := hcf0 _ ((memN _).1 hredN)
      have htv : tv (red x) = bO (eI.symm i).1 - ⟨x - red x, hLN hl⟩ :=
        Subtype.ext (by simp [tv, hcf, x])
      have hdl := (hmem ⟨x - red x, hLN hl⟩).1 hl
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) i'
      · simp only [Fin.append_left]
        have hrv : rv (red x) (eI.symm i').1 =
            bO.repr (bO (eI.symm i).1) (eI.symm i').1 - bO.repr ⟨x - red x, hLN hl⟩ (eI.symm i').1 := by
          simp [rv, htv]
        rw [hrv]
        obtain ⟨c, hc⟩ := hdl (eI.symm i').1
        rw [hc, Module.Basis.repr_self, Finsupp.single_apply]
        have hAc : a (eI.symm i').1 * c = A i' * (if 0 ≤ a (eI.symm i').1 then c else -c) := by
          simp only [A]
          rcases le_or_gt 0 (a (eI.symm i').1) with h0 | h0
          · simp only [h0, ite_true, Int.natCast_natAbs, abs_of_nonneg h0]
          · simp only [not_le.2 h0, ite_false, Int.natCast_natAbs, abs_of_neg h0]; ring
        rw [hAc]
        have hA := hA2 i'
        by_cases hii : i = i'
        · subst hii
          simp only [ite_true, Pi.single_eq_same]
          rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by norm_num) (by omega)
        · have hne : (eI.symm i).1 ≠ (eI.symm i').1 := fun h => hii (eI.symm.injective (Subtype.ext h))
          simp only [hne, Ne.symm hne, ite_false, zero_sub, Pi.single_apply, Fin.castAdd_inj, Ne.symm hii, ite_false]
          rw [← mul_neg]
          exact Int.emod_eq_zero_of_dvd (Dvd.intro _ rfl)
      · simp [Fin.append_right, hcf, natAdd_ne_castAdd']
    · funext i'
      simp only [Fin.append_right]
      have htv : tv (u k) = 0 := Subtype.ext (by
        simp only [tv, hcfu k, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, sub_self, ZeroMemClass.coe_zero])
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) i'
      · simp [Fin.append_left, rv, htv, castAdd_ne_natAdd']
      · simp [Fin.append_right, hcfu k, Pi.single_apply]

namespace LoopGraph

variable {g : LoopGraph} {b : Fin g.nv}

/-- **The cyclic factors of the loop group at `b`, with generating loops of at most `2k (k² + k² c)` arrows**: at
most `k²` cyclic factors of orders at most `facBound k ℓ`, none trivial, with a based generating loop of at most
`genLoopShort k ℓ` arrows for each, and normal coordinates that are additive modulo the orders, characterize equal
loops, bound the derivations of trivial loops, are bounded linearly in the length, and are a map of the counts of a
spanning tree; at an infinite factor the coordinate of a word of length `L` is at most
`(k² c^(k²))^(k²) c L` with `c = max ℓ 1`, and at a finite factor of order `t` it lies in `[0, t)`. -/
theorem exists_loopFactors_short_left (hc : g.Checks) (b : Fin g.nv) {k ℓ : ℕ} (hk : g.nv ≤ k)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ genLoopShort k ℓ) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ Nbound k ℓ w.length, g.StepIn b b M w []) ∧
      (∀ f ∈ fac, f ≠ 1) ∧
      (∀ w i, |normal w i| ≤ (normBound k ℓ : ℤ) * (w.length + 1) ∧
        (fac.get i = 0 → |normal w i| ≤ (((k ^ 2 * max ℓ 1 ^ (k ^ 2)) ^ (k ^ 2) * max ℓ 1 : ℕ) : ℤ) * w.length) ∧
        (fac.get i ≠ 0 → 0 ≤ normal w i ∧ normal w i < fac.get i)) ∧
      ∃ (T : SpanTree g b) (gm : (Fin g.nv × g.Pos → ℤ) → Fin fac.length → ℤ),
        (∀ w, normal w = gm (T.cnt w)) ∧ (∀ v, T.InL v → ∀ i, gm v i % (fac.get i : ℤ) = 0) ∧
        ∀ v v' i, (gm (fun e => v e + v' e) i - (gm v i + gm v' i)) % (fac.get i : ℤ) = 0 := by
  classical
  obtain ⟨T⟩ := exists_spanTree b
  set ℓ' := max ℓ 1
  have hℓ1 : 1 ≤ ℓ' := le_max_right ℓ 1
  have hrow : ∀ i, ∑ j, |T.RC i j| ≤ (ℓ' : ℤ) := by
    intro i
    simp only [SpanTree.RC]
    rw [T.sum_CE (fun e => |T.row (g.rels.dedup.get i) e|)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine (T.sum_abs_row _).trans ?_
    have := hℓ _ (List.mem_dedup.1 (List.get_mem g.rels.dedup i))
    exact_mod_cast this.trans (le_max_left ℓ 1)
  obtain ⟨s, a, G, φ, hs, ha, hG, hker, hadd, hsub, hgen, hφb⟩ := exists_factors_short_left T.RC hℓ1 hrow
  have hlen : (List.ofFn a).length = s := List.length_ofFn
  have hCE : T.CE.card ≤ k ^ 2 := by
    have h1 : T.CE.card ≤ Fintype.card (Fin g.nv × g.Pos) := Finset.card_le_univ _
    rw [card_edge] at h1
    have h2 := Nat.mul_le_mul hk ((card_pos_le hc).trans hk)
    rw [sq]; omega
  have hget : ∀ i : Fin (List.ofFn a).length, (List.ofFn a).get i = a (Fin.cast hlen i) := fun i => by
    rw [List.get_ofFn]
  refine ⟨List.ofFn a, List.ofFn fun i => T.gw (G i), fun w i => φ (T.vecC w) (Fin.cast hlen i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 9
  · -- the normal coordinates are bounded
    intro w i
    obtain ⟨h1, h1z, h1f⟩ := hφb (T.vecC w) (Fin.cast hlen i)
    rw [hget i]
    refine ⟨?_, fun h0 => ?_, fun h0 => h1f h0⟩
    · have h2 := T.sum_abs_vecC_le w
      have hP : (ℓ' : ℤ) ^ T.CE.card ≤ (ℓ' : ℤ) ^ (k ^ 2) := by
        exact_mod_cast Nat.pow_le_pow_right hℓ1 hCE
      have hC : (cfB T.CE.card ℓ' : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := by exact_mod_cast cfB_mono hℓ1 hCE
      have hC0 : (0 : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := Nat.cast_nonneg _
      have hsum : 0 ≤ ∑ j, |T.vecC w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hw : (0 : ℤ) ≤ w.length := Nat.cast_nonneg _
      have hnb : (normBound k ℓ : ℤ) = (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) := by
        have e : normBound k ℓ = ℓ' ^ (k ^ 2) + cfB (k ^ 2) ℓ' := rfl
        rw [e]; push_cast; ring
      have hP0 : (0 : ℤ) ≤ (ℓ' : ℤ) ^ (k ^ 2) := by positivity
      calc |φ (T.vecC w) (Fin.cast hlen i)|
          ≤ (ℓ' : ℤ) ^ T.CE.card + (cfB T.CE.card ℓ' : ℤ) * ∑ j, |T.vecC w j| := h1
        _ ≤ (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) * w.length :=
            add_le_add hP (mul_le_mul hC h2 hsum hC0)
        _ ≤ (normBound k ℓ : ℤ) * (w.length + 1) := by
            rw [hnb]; nlinarith
    · have hX := h1z h0
      have h2 := T.sum_abs_vecC_le w
      have hmono := pow_mul_pow_le hℓ1 hCE
      have hsum : 0 ≤ ∑ j, |T.vecC w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc |φ (T.vecC w) (Fin.cast hlen i)|
          ≤ ((T.CE.card : ℤ) * (ℓ' : ℤ) ^ T.CE.card) ^ T.CE.card * ℓ' * ∑ j, |T.vecC w j| := hX
        _ = (((T.CE.card * ℓ' ^ T.CE.card) ^ T.CE.card * ℓ' : ℕ) : ℤ) * ∑ j, |T.vecC w j| := by push_cast; ring
        _ ≤ (((k ^ 2 * ℓ' ^ (k ^ 2)) ^ (k ^ 2) * ℓ' : ℕ) : ℤ) * w.length :=
            mul_le_mul (by exact_mod_cast hmono) h2 hsum (Nat.cast_nonneg _)
  · -- the normal map on the counts of the spanning tree
    refine ⟨T, fun v i => φ (fun j => v (T.eC.symm j).1) (Fin.cast hlen i), fun w => rfl, ?_, ?_⟩
    · intro v hv i
      obtain ⟨c, hcv⟩ := hv
      have hmem : ∃ c' : Fin g.rels.dedup.length → ℤ, ∀ j,
          (fun j => v (T.eC.symm j).1) j = ∑ i', c' i' * T.RC i' j := ⟨c, fun j => hcv _⟩
      rw [hget]
      exact (hker _).2 hmem (Fin.cast hlen i)
    · intro v v' i
      rw [hget]
      exact hadd _ _ _
  · rw [hlen]; exact hs.trans hCE
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).2.trans (Nat.pow_le_pow_right hℓ1 hCE)
  · simp
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    refine ⟨T.path_gw _, (T.length_gw _).trans ?_⟩
    have h1 : (∑ j, |G i j|).toNat ≤ genShort T.CE.card ℓ' := by
      have := hG i; omega
    calc (∑ j, |G i j|).toNat * (2 * g.nv) ≤ genShort T.CE.card ℓ' * (2 * g.nv) := Nat.mul_le_mul_right _ h1
      _ ≤ genShort (k ^ 2) ℓ' * (2 * k) := Nat.mul_le_mul (genShort_mono hCE) (by omega)
      _ = genLoopShort k ℓ := (genLoopShort_eq k ℓ).symm
  · intro i
    have hi : i.1 < (List.ofFn fun i => T.gw (G i)).length := by simpa [hlen] using (Fin.cast hlen i).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    funext i'
    have : (⟨i.1, by simpa using hi⟩ : Fin s) = Fin.cast hlen i := rfl
    rw [this]
    dsimp only
    rw [T.vecC_gw, hgen]
    simp only [Pi.single_apply, Fin.cast_inj]
  · intro w w' hw hw' i
    rw [hget]
    dsimp only
    rw [T.vecC_append]
    exact hadd _ _ _
  · intro w w' hw hw'
    have hww : g.Path b b (w ++ g.inv w') := Path.append hw (Path.inv hw')
    rw [T.trivial_iff hc hww, T.InL_iff (T.fst_mem hww T.b_mem), T.vecC_append, T.vecC_inv, ← sub_eq_add_neg,
      ← hker]
    simp only [hget]
    rw [forall_cast_iff hlen (fun j => (φ (T.vecC w) j - φ (T.vecC w') j) % (a j : ℤ) = 0)]
    refine forall_congr' fun j => ?_
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (hsub (T.vecC w) (T.vecC w') j)]
  · intro w hw h
    have h' : ∀ j, φ (T.vecC w) j % (a j : ℤ) = 0 := by
      intro j
      have := h (Fin.cast hlen.symm j)
      simpa [hget] using this
    have hin := (T.InL_iff (T.fst_mem hw T.b_mem)).2 ((hker _).1 h')
    obtain ⟨M, hM, hst⟩ := SpanTree.StepLe.nbound T hc hk hℓ hw hin
    exact ⟨M, hM, hst⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).1

/-- **Lemma 44.8 (the exponents of a loop), with the left side of (44.nnrm) in the place of `n_nrm`.** Let a graph
of jumps have at most `k` vertices and a set of relations of length at most `c ≥ 1` that contains (G1) to (G3), and
let `b` be the base vertex. The loop group at `b` is the product of cyclic factors of orders `fac` (`0` for an
infinite factor, none of order `1`, at most `a = k²` of them, a finite one of order at most `c^a`), with generating
loops `gens` and exponents `ε = normal`: the exponents are additive modulo the orders, characterize the element of a
loop, and a loop whose exponents vanish modulo the orders is brought to the empty word by at most `der(L)` steps.
For a loop `μ` of length `L` at `b`:
(a) the exponent at a finite factor, taken in `[0, t)` for the order `t`, is less than `c^a`, and the exponent at
  an infinite factor has absolute value at most `(a c^a)^a c L`, so at most `(a c^a)^a c (L + 1)`;
(b) the reduced grade word of the element of `μ` in the loop group (which depends only on that element) has at
  most `a ((a c^a)^a c (L + 1) + c^a)` letters. -/
theorem exponents_of_loop_left_core (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k) (h1c : 1 ≤ c)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ c) :
    ∃ (fac : List ℕ) (hne : ∀ f ∈ fac, f ≠ 1) (gens : List (List g.Letter))
      (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ c ^ (k ^ 2)) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ Cut.arrowBound k c) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ der k c w.length, g.StepIn b b M w []) ∧
      -- (a)
      (∀ w, g.Path b b w → ∀ i, fac.get i ≠ 0 →
        0 ≤ normal w i % (fac.get i : ℤ) ∧ normal w i % (fac.get i : ℤ) < (c ^ (k ^ 2) : ℕ)) ∧
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 →
        |normal w i| ≤ (((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c : ℕ) : ℤ) * w.length) ∧
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 →
        |normal w i| ≤ (((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c : ℕ) : ℤ) * (w.length + 1)) ∧
      -- (b)
      (∀ w w', g.Path b b w → g.Path b b w' → (∃ N, g.StepIn b b N (w ++ g.inv w') []) →
        Cut.normStr (loopΦ fac hne) (normal w) = Cut.normStr (loopΦ fac hne) (normal w')) ∧
      (∀ w, g.Path b b w →
        (Cut.normStr (loopΦ fac hne) (normal w)).length ≤
          k ^ 2 * ((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c * (w.length + 1) + c ^ (k ^ 2))) := by
  obtain ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    exists_loopFactors_short_left hc b hk hℓ
  have hm : max c 1 = c := max_eq_left h1c
  have h2' : ∀ f ∈ fac, f ≤ c ^ (k ^ 2) := fun f hf => (Cut.facBound_eq h1c) ▸ h2 f hf
  have h10' : ∀ w i,
      (fac.get i = 0 → |normal w i| ≤ (((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c : ℕ) : ℤ) * w.length) ∧
      (fac.get i ≠ 0 → 0 ≤ normal w i ∧ normal w i < fac.get i) := by
    intro w i
    have := (h10 w i).2
    rw [hm] at this
    exact this
  have hk1 : 1 ≤ k := by have := b.isLt; omega
  set X := (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c with hX
  have hcX : c ^ (k ^ 2) ≤ X := by
    have ha : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1
    calc c ^ (k ^ 2) ≤ k ^ 2 * c ^ (k ^ 2) := Nat.le_mul_of_pos_left _ ha
      _ ≤ (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) := Nat.le_self_pow (by omega) _
      _ ≤ X := Nat.le_mul_of_pos_right _ h1c
  have hX0 : (0 : ℤ) ≤ (X : ℤ) := Nat.cast_nonneg _
  have hall : ∀ w i, |normal w i| ≤ ((X * (w.length + 1) : ℕ) : ℤ) := by
    intro w i
    by_cases h0 : fac.get i = 0
    · have := (h10' w i).1 h0
      push_cast
      nlinarith
    · obtain ⟨hlo, hhi⟩ := (h10' w i).2 h0
      have hf : fac.get i ≤ c ^ (k ^ 2) := h2' _ (List.get_mem fac i)
      rw [abs_of_nonneg hlo]
      have : (fac.get i : ℤ) ≤ ((X * (w.length + 1) : ℕ) : ℤ) := by
        exact_mod_cast hf.trans (hcX.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      linarith
  refine ⟨fac, h9, gens, normal, h1, h2', h3, fun v hv => ?_, h5, h6, h7, fun w hw h0 => ?_, fun w _ i hi => ?_,
    fun w _ i hi => (h10' w i).1 hi, fun w _ i hi => ?_, fun w w' hw hw' hd => ?_, fun w _ => ?_⟩
  · rw [Cut.arrowBound_eq_genLoopShort h1c]; exact h4 v hv
  · obtain ⟨M, hM, hs⟩ := h8 w hw h0
    exact ⟨M, (Nbound_eq_der h1c w.length) ▸ hM, hs⟩
  · have hpos : (0 : ℤ) < (fac.get i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hle : fac.get i ≤ c ^ (k ^ 2) := h2' _ (List.get_mem fac i)
    refine ⟨Int.emod_nonneg _ hpos.ne', ?_⟩
    have := Int.emod_lt_of_pos (normal w i) hpos
    have hle' : (fac.get i : ℤ) ≤ ((c ^ (k ^ 2) : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  · have := (h10' w i).1 hi
    nlinarith
  · have hm := (h7 w w' hw hw').2 hd
    unfold Cut.normStr
    congr 1
    funext i
    have hi := hm i
    by_cases h0 : fac.get i = 0
    · have : normal w i = normal w' i := by
        rw [h0] at hi
        simp only [Nat.cast_zero, Int.emod_zero] at hi
        omega
      rw [this]
    · have e : normal w i % (fac.get i : ℤ) = normal w' i % (fac.get i : ℤ) :=
        (Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero hi)).symm
      have h0' : ¬ (loopΦ fac h9).ord i = 0 := h0
      simp only [h0', ite_false]
      rw [e]
  · have hl := Cut.length_normStr_le (Φ := loopΦ fac h9) (normal w)
      (B := X * (w.length + 1)) (fb := c ^ (k ^ 2)) (hall w) (fun i => h2' _ (List.get_mem fac i))
    exact hl.trans (Nat.mul_le_mul_right _ h1)

/-- **Lemma 44.8 (the exponents of a loop)**, with `n_nrm`, from `exponents_of_loop_left` and the inequality
(44.nnrm) `(a c^a)^a c ≤ n_nrm` (`nnrm_ineq'`). -/
theorem exponents_of_loop_nnrm (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k) (h1c : 1 ≤ c)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ c) :
    ∃ (fac : List ℕ) (hne : ∀ f ∈ fac, f ≠ 1) (gens : List (List g.Letter))
      (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ c ^ (k ^ 2)) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ Cut.arrowBound k c) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ der k c w.length, g.StepIn b b M w []) ∧
      -- (a)
      (∀ w, g.Path b b w → ∀ i, fac.get i ≠ 0 →
        0 ≤ normal w i % (fac.get i : ℤ) ∧ normal w i % (fac.get i : ℤ) < (c ^ (k ^ 2) : ℕ)) ∧
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 → |normal w i| ≤ (nnrm k c : ℤ) * (w.length + 1)) ∧
      -- (b)
      (∀ w w', g.Path b b w → g.Path b b w' → (∃ N, g.StepIn b b N (w ++ g.inv w') []) →
        Cut.normStr (loopΦ fac hne) (normal w) = Cut.normStr (loopΦ fac hne) (normal w')) ∧
      (∀ w, g.Path b b w →
        (Cut.normStr (loopΦ fac hne) (normal w)).length ≤ k ^ 2 * (nnrm k c * (w.length + 1) + c ^ (k ^ 2))) := by
  obtain ⟨fac, hne, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, ha1, -, ha2, hb1, hb2⟩ :=
    exponents_of_loop_left_core hc b hk h1c hℓ
  have hk1 : 1 ≤ k := by have := b.isLt; omega
  have hX := nnrm_ineq' hk1 h1c
  refine ⟨fac, hne, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, ha1, fun w hw i hi => ?_, hb1, fun w hw => ?_⟩
  · refine (ha2 w hw i hi).trans ?_
    have : (((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c : ℕ) : ℤ) ≤ (nnrm k c : ℤ) := by exact_mod_cast hX
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · exact (hb2 w hw).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) _))

end LoopGraph

end SymPlGH.Decision.Loops
