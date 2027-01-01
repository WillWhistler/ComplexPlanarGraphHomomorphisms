module

public import SymPlGH.Decision.Loops.Factors

/-!
# Cyclic factors of `ℤ^n / L` with short generators

The lattice step in the proof of Theorem 44.4 (Step 4): every cyclic factor has a generator of absolute sum at most
`d₀ + h₀ c`, from a triangular basis of the free quotient and a reduction modulo the rows.

For integer rows `R` of absolute sum at most `ℓ`, the quotient of `ℤ^n` by the row lattice `L` is a product of cyclic
factors whose generators have absolute sum at most `n + n ℓ` (`exists_factors_short`), with the same orders and
coordinates as in `exists_factors`.

The torsion generators are reduced modulo the basis rows `R0` of `L` as before. For the free part, a lift `u` of a
member of the Hermite basis of the free quotient has `θ u` supported on the `d` columns outside the maximal minor, with
entries in `[0, |det M|]` (`free_decomp_theta`). Reducing `u` modulo the rows `R0`, by the integer parts of its
Cramer coefficients, leaves `θ u / det M` plus fractional multiples of the `n0` rows, so the reduced lift has absolute
sum at most `d + n0 ℓ` (`abs_sum_red_le`). As `d + n0 ≤ n`, every generator has absolute sum at most `n + n ℓ`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-- The bound `n + n ℓ` on the absolute sums of the short factor generators. -/
def genShort (n ℓ : ℕ) : ℕ := n + n * ℓ

/-- The short bound is at most the bound `genB` of `exists_factors`. -/
theorem genShort_le_genB {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) : genShort n ℓ ≤ genB n ℓ := by
  unfold genShort genB
  have h1 : 1 ≤ ℓ ^ n := Nat.one_le_pow _ _ hℓ
  have h2 : n ≤ n * ℓ ^ n := Nat.le_mul_of_pos_right n h1
  omega

/-- **The free decomposition**: for a map `θ` vanishing outside the columns `J`, sending the unit vectors of `J`
to `dt` times themselves, the quotient `ℤ^n / ker θ` has a basis of lifts `u` with coordinates `cf`, such that the
absolute sum of `θ (u k)` is at most `d |dt|`, and the coordinates are bounded linearly in the absolute sum of the
vector. -/
theorem free_decomp_theta {n d : ℕ} (θ : (Fin n → ℤ) →+ (Fin n → ℤ)) (dt : ℤ) (hdt : dt ≠ 0) (J : Fin d → Fin n)
    (hJ : Function.Injective J) (hθJ : ∀ k, θ (Pi.single (J k) 1) = dt • Pi.single (J k) 1)
    (hcov : ∀ j, j ∈ Set.range J ∨ ∀ v, θ v j = 0) (Bθ : ℤ) (hB0 : 0 ≤ Bθ) (hB : ∀ j i, |θ (Pi.single j 1) i| ≤ Bθ) :
    ∃ (u : Fin d → Fin n → ℤ) (cf : (Fin n → ℤ) →+ (Fin d → ℤ)),
      (∀ v, θ (v - ∑ k, cf v k • u k) = 0) ∧ (∀ k, cf (u k) = Pi.single k 1) ∧
      (∀ v, θ v = 0 → cf v = 0) ∧ (∀ k, ∑ j, |θ (u k) j| ≤ d * |dt|) ∧
      ∀ v k, |cf v k| ≤ max 1 ((d : ℤ) * |dt|) ^ d * ((d : ℤ) * Bθ * ∑ j, |v j|) := by
  classical
  set D := |dt| with hDdef
  have hD : 0 < D := abs_pos.2 hdt
  let θJ : (Fin n → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun v k => θ v (J k), map_zero' := by funext k; simp, map_add' := fun v w => by funext k; simp }
  have hθJ_apply : ∀ v k, θJ v k = θ v (J k) := fun _ _ => rfl
  have hθJ1 : ∀ k, θJ (Pi.single (J k) 1) = dt • Pi.single k 1 := by
    intro k; funext k'
    rw [hθJ_apply, hθJ k]
    simp [Pi.single_apply, hJ.eq_iff]
  let K : AddSubgroup (Fin d → ℤ) := θJ.range
  have hK : ∀ k, D • (Pi.single k 1 : Fin d → ℤ) ∈ K := by
    intro k
    rcases abs_choice dt with e | e
    · exact ⟨Pi.single (J k) 1, by rw [hθJ1, hDdef, e]⟩
    · exact ⟨-Pi.single (J k) 1, by rw [map_neg, hθJ1, hDdef, e, neg_smul]⟩
  obtain ⟨b, hbK, hbd, hbex, hbinj⟩ := exists_hermite d K D hD hK
  -- coordinates
  have hex : ∀ v, ∃ c : Fin d → ℤ, θJ v = ∑ k, c k • b k := fun v => hbex _ ⟨v, rfl⟩
  choose cfun hcfun using hex
  have hcadd : ∀ v w, cfun (v + w) = cfun v + cfun w := by
    intro v w
    apply hbinj
    rw [← hcfun, map_add, hcfun, hcfun]
    simp [add_smul, Finset.sum_add_distrib]
  let cf : (Fin n → ℤ) →+ (Fin d → ℤ) :=
    { toFun := cfun
      map_zero' := hbinj _ _ (by rw [← hcfun]; simp)
      map_add' := hcadd }
  -- θ is determined by its `J` coordinates
  have hθeq : ∀ w, θJ w = 0 → θ w = 0 := by
    intro w hw
    funext j
    rcases hcov j with ⟨k, rfl⟩ | h
    · exact congrFun hw k
    · exact h w
  -- bounded lifts
  have hlift : ∀ k, ∃ u : Fin n → ℤ, θJ u = b k ∧ ∑ j, |u j| ≤ n * |dt| + n * (1 + n * Bθ) := by
    intro k
    obtain ⟨x, hx⟩ := hbK k
    let y : Fin n → ℤ := fun j => if j ∈ Set.range J then 0 else x j % D
    have hy : ∀ j, 0 ≤ y j ∧ y j < D := by
      intro j; simp only [y]; split_ifs
      · exact ⟨le_rfl, hD⟩
      · exact ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
    -- `θJ (x - y)` is divisible by `D`
    have hdiv : ∀ k', D ∣ θJ (x - y) k' := by
      intro k'
      rw [map_expand θJ (x - y), Finset.sum_apply]
      refine Finset.dvd_sum fun j _ => ?_
      by_cases hj : j ∈ Set.range J
      · obtain ⟨k'', rfl⟩ := hj
        rw [Pi.smul_apply, hθJ1]
        refine Dvd.dvd.mul_left ?_ _
        simp only [hDdef, abs_dvd, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs <;> simp
      · have : (x - y) j = D * (x j / D) := by
          simp only [Pi.sub_apply, y, hj, ite_false]; rw [Int.emod_def]; ring
        rw [Pi.smul_apply, this, smul_eq_mul, mul_assoc]
        exact Dvd.intro _ rfl
    choose z hz using hdiv
    let sg : ℤ := if 0 ≤ dt then 1 else -1
    have hsg : sg * dt = D := by
      simp only [sg, hDdef]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (by omega)]; ring
    refine ⟨y + ∑ k', (sg * z k') • Pi.single (J k') 1, ?_, ?_⟩
    · rw [map_add, map_sum]
      have : ∑ k', θJ ((sg * z k') • Pi.single (J k') 1) = θJ (x - y) := by
        funext k''
        rw [Finset.sum_apply]
        simp only [map_zsmul, hθJ1, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [hz k'']
        rw [← hsg]; ring
      rw [this, map_sub, ← hx]; abel
    · -- the bound
      have hz' : ∀ k', |z k'| ≤ 1 + n * Bθ := by
        intro k'
        have h1 : D * z k' = b k k' - θJ y k' := by rw [← hz, map_sub, hx]; rfl
        have hbk := hbd k k'
        have hty : |θJ y k'| ≤ ∑ _j : Fin n, D * Bθ := by
          rw [map_expand θJ y, Finset.sum_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, hθJ_apply]
          exact mul_le_mul (by rw [abs_of_nonneg (hy j).1]; exact (hy j).2.le) (hB j (J k'))
            (abs_nonneg _) hD.le
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hty
        have h2 : D * |z k'| ≤ D * (1 + n * Bθ) := by
          rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, h1]
          have := abs_sub (b k k') (θJ y k')
          rw [abs_of_nonneg hbk.1] at this
          nlinarith [hbk.2]
        exact le_of_mul_le_mul_left h2 hD
      have hdn : d ≤ n := by simpa using Fintype.card_le_of_injective J hJ
      have h1 : ∑ j, |y j| ≤ n * |dt| := by
        calc ∑ j, |y j| ≤ ∑ _j : Fin n, D := Finset.sum_le_sum fun j _ => by
              rw [abs_of_nonneg (hy j).1]; exact (hy j).2.le
          _ = n * |dt| := by simp [hDdef]
      have h2 : ∑ j, |(∑ k', (sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j| ≤ ∑ k', |z k'| := by
        calc ∑ j, |(∑ k', (sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j|
            ≤ ∑ j, ∑ k', |((sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j| :=
              Finset.sum_le_sum fun j _ => by rw [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k', ∑ j, |((sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j| := Finset.sum_comm
          _ = ∑ k', |z k'| := by
              refine Finset.sum_congr rfl fun k' _ => ?_
              simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
              rw [Finset.sum_eq_single (J k') (fun j _ hj => by simp [hj]) (by simp)]
              simp only [ite_true, abs_mul]
              have : |sg| = 1 := by simp only [sg]; split_ifs <;> simp
              rw [this, one_mul]
      have h3 : ∑ k', |z k'| ≤ n * (1 + n * Bθ) := by
        calc ∑ k', |z k'| ≤ ∑ _k' : Fin d, (1 + n * Bθ) := Finset.sum_le_sum fun k' _ => hz' k'
          _ = d * (1 + n * Bθ) := by simp
          _ ≤ n * (1 + n * Bθ) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hdn)
              positivity
      calc ∑ j, |(y + ∑ k', (sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j|
          ≤ ∑ j, (|y j| + |(∑ k', (sg * z k') • (Pi.single (J k') 1 : Fin n → ℤ)) j|) :=
            Finset.sum_le_sum fun j _ => abs_add_le _ _
        _ ≤ n * |dt| + n * (1 + n * Bθ) := by rw [Finset.sum_add_distrib]; linarith
  choose u hu hubd using hlift
  have htheta : ∀ k, ∑ j, |θ (u k) j| ≤ d * |dt| := by
    intro k
    have hsub : ∑ j, |θ (u k) j| = ∑ j ∈ Finset.univ.image J, |θ (u k) j| := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      rcases hcov j with ⟨k', rfl⟩ | h
      · exact absurd (Finset.mem_image_of_mem J (Finset.mem_univ k')) hj
      · rw [h, abs_zero]
    rw [hsub, Finset.sum_image fun x _ y _ h => hJ h]
    calc ∑ k', |θ (u k) (J k')| ≤ ∑ _k' : Fin d, D := Finset.sum_le_sum fun k' _ => by
          rw [← hθJ_apply, hu, abs_of_nonneg (hbd k k').1]; exact (hbd k k').2
      _ = d * |dt| := by simp [hDdef]
  refine ⟨u, cf, fun v => ?_, fun k => ?_, fun v hv => ?_, htheta, fun v k => ?_⟩
  rotate_left 3
  · -- the coordinates are bounded (Cramer's rule in the Hermite basis)
    have hrow : ∀ k', ∑ j, |b k' j| ≤ max 1 ((d : ℤ) * |dt|) := by
      intro k'
      refine le_max_of_le_right ?_
      calc ∑ j, |b k' j| ≤ ∑ _j : Fin d, D := Finset.sum_le_sum fun j _ => by
            rw [abs_of_nonneg (hbd k' j).1]; exact (hbd k' j).2
        _ = (d : ℤ) * |dt| := by simp [hDdef]
    have hcoord := abs_coord_le b (le_max_left _ _) hrow hbinj (cfun v) k
    rw [← hcfun v] at hcoord
    refine hcoord.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
    calc ∑ k', |θJ v k'| ≤ ∑ _k' : Fin d, Bθ * ∑ j, |v j| := Finset.sum_le_sum fun k' _ => by
          rw [map_expand θJ v, Finset.sum_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, hθJ_apply]
          exact (le_of_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_right (hB j (J k')) (abs_nonneg _))
      _ = (d : ℤ) * Bθ * ∑ j, |v j| := by simp [mul_assoc]
  · apply hθeq
    rw [map_sub, map_sum, hcfun v]
    simp only [map_zsmul, hu]
    show (∑ k, cfun v k • b k) - ∑ k, cfun v k • b k = 0
    exact sub_self _
  · show cfun (u k) = Pi.single k 1
    apply hbinj
    rw [← hcfun, hu]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · show cfun v = 0
    apply hbinj
    rw [← hcfun]
    have : θJ v = 0 := by funext k; simp [hθJ_apply, hv]
    rw [this]; simp



/-- **The cyclic factors of `ℤ^n / L`, with short generators**, for integer rows of absolute sum at most `ℓ`: at most `n`
factors of orders `a i ≠ 1` (`0` for an infinite factor) at most `ℓ^n`, generators of absolute sum at most
`n + n ℓ` (`genShort n ℓ`), and coordinates `φ`, additive modulo the orders, that vanish modulo the orders exactly on the row
lattice, are the unit vectors at the generators, and are bounded linearly in the absolute sum of the vector. -/
theorem exists_factors_short {m n : ℕ} (R : Fin m → Fin n → ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ (ℓ : ℤ)) :
    ∃ (s : ℕ) (a : Fin s → ℕ) (G : Fin s → Fin n → ℤ) (φ : (Fin n → ℤ) → Fin s → ℤ),
      s ≤ n ∧ (∀ i, a i ≠ 1 ∧ a i ≤ ℓ ^ n) ∧ (∀ i, ∑ j, |G i j| ≤ (genShort n ℓ : ℤ)) ∧
      (∀ v, (∀ i, φ v i % (a i : ℤ) = 0) ↔ ∃ c : Fin m → ℤ, ∀ j, v j = ∑ i, c i * R i j) ∧
      (∀ v w i, (φ (v + w) i - (φ v i + φ w i)) % (a i : ℤ) = 0) ∧
      (∀ v w i, (φ (v - w) i - (φ v i - φ w i)) % (a i : ℤ) = 0) ∧
      (∀ i, φ (G i) = Pi.single i 1) ∧
      ∀ v i, |φ v i| ≤ (ℓ : ℤ) ^ n + (cfB n ℓ : ℤ) * ∑ j, |v j| := by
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
      rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
      have h1 := Int.emod_lt_of_pos (rv v (eI.symm i).1) (by omega : (0 : ℤ) < A i)
      have h2 := hAle i
      linarith
    · simp only [Fin.append_right]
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

end SymPlGH.Decision.Loops
