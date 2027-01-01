module

public import SymPlGH.Decision.Loops.Lattice
public import SymPlGH.Decision.Loops.Hermite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.List.Indexes

/-!
# The cyclic factors of the loop group, with bounded generators (Section 44)

Section 44: Smith reduction with transformation matrices supplies the cyclic factors of the grading, a based
edge word for each factor generator and the normal string for every based word; the free rank is at most `k²`, and the
order of the torsion subgroup is at most `ℓ^{k²}`.

For integer rows `R` (absolute row sums at most `ℓ`) with a row basis `r0` and a nonzero maximal minor `M` on the
columns `S` (`exists_rowBasis`), the map `θ v = det M · v - (v_S adj M) R0` kills exactly the saturation `Ñ` of
the row lattice `L` (`theta_eq_zero_iff`), and `det M · Ñ ⊆ L`. The torsion part `Ñ / L` is decomposed by Smith
normal form inside `Ñ`, with generators reduced modulo `L` to absolute sum at most `n ℓ`; the free part `ℤ^n / Ñ`
has a basis given by bounded lifts of a Hermite basis of `θ(ℤ^n)` on the columns outside `S`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LatticeFactors

open Matrix

variable {m n : ℕ} (R : Fin m → Fin n → ℤ) {n0 : ℕ} (r0 : Fin n0 → Fin m) (S : Fin n0 → Fin n)

/-- The maximal minor. -/
def Mx : Matrix (Fin n0) (Fin n0) ℤ := Matrix.of fun i j => R (r0 i) (S j)

/-- The Cramer coefficients of a vector. -/
def qv (v : Fin n → ℤ) (t : Fin n0) : ℤ := ∑ s, v (S s) * adjugate (Mx R r0 S) s t

/-- **The map killing the row space**: `θ v = det M · v - (v_S adj M) R0`. -/
def theta : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun v j := (Mx R r0 S).det * v j - ∑ t, qv R r0 S v t * R (r0 t) j
  map_zero' := by funext j; simp [qv]
  map_add' v w := by
    funext j
    simp only [qv, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    ring

/-- The map `θ` is the determinant times `v` minus the combination of the selected rows. -/
theorem theta_apply (v : Fin n → ℤ) (j : Fin n) :
    theta R r0 S v j = (Mx R r0 S).det * v j - ∑ t, qv R r0 S v t * R (r0 t) j := rfl

/-- The coefficients `qv` combine the selected rows to the determinant times `v` on the selected
    columns. -/
theorem qv_sum_mul (v : Fin n → ℤ) (s : Fin n0) :
    ∑ t, qv R r0 S v t * R (r0 t) (S s) = (Mx R r0 S).det * v (S s) := by
  simp only [qv, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ s' : Fin n0, ∑ t, v (S s') * adjugate (Mx R r0 S) s' t * R (r0 t) (S s) =
      v (S s') * ((adjugate (Mx R r0 S) * Mx R r0 S) s' s) := by
    intro s'
    simp only [Matrix.mul_apply, Finset.mul_sum, Mx, Matrix.of_apply, mul_assoc]
  simp only [this, adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [mul_comm]

/-- `θ` vanishes on the columns of the minor. -/
theorem theta_S (v : Fin n → ℤ) (s : Fin n0) : theta R r0 S v (S s) = 0 := by
  rw [theta_apply, qv_sum_mul]; ring

/-- `θ` kills the rational span of the basis rows. -/
theorem theta_eq_zero_of_span (v : Fin n → ℤ)
    (hv : castV v ∈ Submodule.span ℚ (Set.range fun t => castV (R (r0 t)))) : theta R r0 S v = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
  have hcj : ∀ j, ∑ t, c t * (R (r0 t) j : ℚ) = (v j : ℚ) := by
    intro j
    have := congrFun hc j
    simpa [castV, Finset.sum_apply] using this
  have hq : ∀ t, (qv R r0 S v t : ℚ) = c t * ((Mx R r0 S).det : ℚ) := by
    intro t
    simp only [qv, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_congr rfl fun s _ => by rw [← hcj (S s)]]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have key : ∀ t' : Fin n0, ∑ s, c t' * (R (r0 t') (S s) : ℚ) * ((adjugate (Mx R r0 S) s t : ℤ) : ℚ) =
        c t' * ((Mx R r0 S * adjugate (Mx R r0 S)) t' t : ℤ) := by
      intro t'
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Mx, Matrix.of_apply, mul_assoc]
    simp only [key, mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  funext j
  have h : ((theta R r0 S v j : ℤ) : ℚ) = 0 := by
    rw [theta_apply]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, hq]
    rw [← hcj j, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun t _ => by ring
  exact_mod_cast h

/-- A vector killed by `θ` has `det M` times itself in the row lattice. -/
theorem det_mul_eq (v : Fin n → ℤ) (hv : theta R r0 S v = 0) (j : Fin n) :
    (Mx R r0 S).det * v j = ∑ t, qv R r0 S v t * R (r0 t) j := by
  have := congrFun hv j
  rw [theta_apply] at this
  simpa using (sub_eq_zero.1 this)

/-- `θ` on a unit vector outside the minor's columns. -/
theorem theta_single_notS (j : Fin n) (hj : j ∉ Set.range S) :
    theta R r0 S (Pi.single j 1) = (Mx R r0 S).det • Pi.single j 1 := by
  have hq : ∀ t, qv R r0 S (Pi.single j 1) t = 0 := by
    intro t
    refine Finset.sum_eq_zero fun s _ => ?_
    have : S s ≠ j := fun h => hj ⟨s, h⟩
    simp [this]
  funext i
  simp [theta_apply, hq]

/-- A vector killed by `θ` and vanishing on the minor's columns is zero. -/
theorem eq_zero_of_theta (hdet : (Mx R r0 S).det ≠ 0) (v : Fin n → ℤ) (hv : theta R r0 S v = 0)
    (hS : ∀ s, v (S s) = 0) : v = 0 := by
  funext j
  have h := det_mul_eq R r0 S v hv j
  have hq : ∀ t, qv R r0 S v t = 0 := fun t => Finset.sum_eq_zero fun s _ => by simp [hS s]
  simp only [hq, zero_mul, Finset.sum_const_zero, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h hdet
  · exact h

end LatticeFactors

/-! ### Torsion: Smith normal form inside the saturation -/

/-- **The torsion decomposition**: if `dt ≠ 0` multiplies `N` into `L ≤ N`, then `N` has a basis in which `L` is
cut out by divisibility of the coordinates by nonzero divisors `a i` of `dt`. -/
theorem torsion_decomp {n : ℕ} (L N : Submodule ℤ (Fin n → ℤ)) (hLN : L ≤ N) (dt : ℤ) (hdt : dt ≠ 0)
    (hD : ∀ x ∈ N, dt • x ∈ L) :
    ∃ (o : ℕ) (bO : Module.Basis (Fin o) ℤ N) (a : Fin o → ℤ), (∀ i, a i ≠ 0 ∧ a i ∣ dt) ∧
      ∀ x : N, ((x : Fin n → ℤ) ∈ L ↔ ∀ i, a i ∣ bO.repr x i) := by
  classical
  obtain ⟨n', o, hno, bO, bN, a, snf⟩ :=
    Submodule.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin n)) L N hLN
  -- membership in `L` through the coordinates
  have memL : ∀ x : N, (x : Fin n → ℤ) ∈ L → ∃ z : Fin n' → ℤ, bO.repr x = ∑ i, (z i * a i) • Finsupp.single (Fin.castLE hno i) 1 := by
    intro x hx
    refine ⟨fun i => bN.repr ⟨x, hx⟩ i, ?_⟩
    have hsum := congrArg Subtype.val (bN.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    have hx' : x = ∑ i, (bN.repr ⟨x, hx⟩ i * a i) • bO (Fin.castLE hno i) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, mul_smul]
      refine hsum.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [snf i]
    conv_lhs => rw [hx']
    simp [map_sum, map_smul]
  have hcover : n' = o := by
    refine le_antisymm hno (not_lt.1 fun hlt => ?_)
    set j : Fin o := ⟨n', hlt⟩
    obtain ⟨z, hz⟩ := memL (dt • bO j) (by simpa using hD _ (bO j).2)
    have := congrArg (fun f => f j) hz
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Finsupp.coe_finsetSum, Finset.sum_apply, ite_true, mul_one] at this
    rw [Finset.sum_eq_zero fun i _ => ?_] at this
    · exact hdt this
    · have : Fin.castLE hno i ≠ j := fun h => by
        have := congrArg Fin.val h; simp [j] at this; omega
      simp [this, Ne.symm this]
  subst hcover
  have hcl : ∀ i : Fin n', Fin.castLE hno i = i := fun i => Fin.ext rfl
  have memL' : ∀ x : N, (x : Fin n → ℤ) ∈ L ↔ ∀ i, a i ∣ bO.repr x i := by
    intro x
    constructor
    · intro hx i
      obtain ⟨z, hz⟩ := memL x hx
      refine ⟨z i, ?_⟩
      rw [hz]
      simp only [hcl, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · intro h
      choose z hz using h
      have hx : x = ∑ i, z i • (⟨(bN i : Fin n → ℤ), hLN (bN i).2⟩ : N) := by
        conv_lhs => rw [← bO.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => ?_
        apply Subtype.ext
        simp only [Submodule.coe_smul, snf i, hcl, hz i, mul_smul]
        rw [smul_comm]
      have : (x : Fin n → ℤ) = ∑ i, z i • (bN i : Fin n → ℤ) := by
        rw [hx]; simp
      rw [this]
      exact L.sum_mem fun i _ => L.smul_mem _ (bN i).2
  refine ⟨n', bO, a, fun i => ?_, memL'⟩
  have hdiv : a i ∣ dt := by
    have := (memL' (dt • bO i)).1 (by simpa using hD _ (bO i).2) i
    simpa using this
  exact ⟨fun h0 => hdt (by simpa [h0] using hdiv), hdiv⟩

/-! ### The free part: bounded lifts of a Hermite basis -/

/-- Every integer vector is the combination of the unit vectors with its entries. -/
theorem sum_single_smul {n : ℕ} (v : Fin n → ℤ) : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℤ) := by
  funext i; simp [Finset.sum_apply, Pi.single_apply]

/-- An additive map is determined by its values on the unit vectors. -/
theorem map_expand {n p : ℕ} (θ : (Fin n → ℤ) →+ (Fin p → ℤ)) (v : Fin n → ℤ) :
    θ v = ∑ j, v j • θ (Pi.single j 1) := by
  conv_lhs => rw [sum_single_smul v]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_zsmul θ _ _

/-- **Coordinates in an independent family are bounded** (Cramer's rule): for `d` rows of absolute sum at most
`ρ ≥ 1`, independent over `ℤ`, the coordinates of `x = Σ_k c_k b_k` are at most `ρ^d Σ_j |x_j|`. -/
theorem abs_coord_le {d : ℕ} (b : Fin d → Fin d → ℤ) {ρ : ℤ} (hρ : 1 ≤ ρ) (hrow : ∀ k, ∑ j, |b k j| ≤ ρ)
    (hinj : ∀ c c' : Fin d → ℤ, ∑ j, c j • b j = ∑ j, c' j • b j → c = c') (c : Fin d → ℤ) (k : Fin d) :
    |c k| ≤ ρ ^ d * ∑ j, |(∑ i, c i • b i) j| := by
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
  exact mul_le_mul_of_nonneg_right (abs_adjugate_le B hρ (fun i => hrow i) j k) (abs_nonneg _)

/-- **The free decomposition**: for a map `θ` vanishing outside the columns `J`, sending the unit vectors of `J`
to `dt` times themselves, the quotient `ℤ^n / ker θ` has a basis of bounded lifts `u` with coordinates `cf`, and the
coordinates are bounded linearly in the absolute sum of the vector. -/
theorem free_decomp {n d : ℕ} (θ : (Fin n → ℤ) →+ (Fin n → ℤ)) (dt : ℤ) (hdt : dt ≠ 0) (J : Fin d → Fin n)
    (hJ : Function.Injective J) (hθJ : ∀ k, θ (Pi.single (J k) 1) = dt • Pi.single (J k) 1)
    (hcov : ∀ j, j ∈ Set.range J ∨ ∀ v, θ v j = 0) (Bθ : ℤ) (hB0 : 0 ≤ Bθ) (hB : ∀ j i, |θ (Pi.single j 1) i| ≤ Bθ) :
    ∃ (u : Fin d → Fin n → ℤ) (cf : (Fin n → ℤ) →+ (Fin d → ℤ)),
      (∀ v, θ (v - ∑ k, cf v k • u k) = 0) ∧ (∀ k, cf (u k) = Pi.single k 1) ∧
      (∀ v, θ v = 0 → cf v = 0) ∧ (∀ k, ∑ j, |u k j| ≤ n * |dt| + n * (1 + n * Bθ)) ∧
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
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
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
  refine ⟨u, cf, fun v => ?_, fun k => ?_, fun v hv => ?_, hubd, fun v k => ?_⟩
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

/-! ### The factor data -/

/-- Reduction modulo `A` is additive up to multiples of `A`. -/
theorem emod_add_sub (x y A : ℤ) : ((x + y) % A - (x % A + y % A)) % A = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rw [Int.emod_def, Int.emod_def x, Int.emod_def y]
  exact ⟨x / A + y / A - (x + y) / A, by ring⟩

/-- Reduction modulo `A` commutes with subtraction up to multiples of `A`. -/
theorem emod_sub_sub (x y A : ℤ) : ((x - y) % A - (x % A - y % A)) % A = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rw [Int.emod_def, Int.emod_def x, Int.emod_def y]
  exact ⟨x / A - y / A - (x - y) / A, by ring⟩

/-- An index of the first block differs from every index of the second. -/
theorem castAdd_ne_natAdd' {p q : ℕ} (i : Fin p) (k : Fin q) : Fin.castAdd q i ≠ Fin.natAdd p k := fun h => by
  have := congrArg Fin.val h; simp at this; omega

/-- An index of the second block differs from every index of the first. -/
theorem natAdd_ne_castAdd' {p q : ℕ} (i : Fin p) (k : Fin q) : Fin.natAdd p k ≠ Fin.castAdd q i :=
  (castAdd_ne_natAdd' i k).symm

/-- The bound on the absolute sums of the factor generators. -/
def genB (n ℓ : ℕ) : ℕ := n * ℓ + n * ℓ ^ n + n * (1 + n * (ℓ ^ n + n * (n * ℓ ^ n) * ℓ))

/-- The bound on the coordinates at the infinite factors per unit of absolute sum. -/
def cfB (n ℓ : ℕ) : ℕ := max 1 (n * ℓ ^ n) ^ n * (n * (ℓ ^ n + n * (n * ℓ ^ n) * ℓ))

/-- For `ℓ ≥ 1`, the factor bound `cfB n ℓ` is monotone in `n`. -/
theorem cfB_mono {n n' ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : n ≤ n') : cfB n ℓ ≤ cfB n' ℓ := by
  unfold cfB
  have p : ℓ ^ n ≤ ℓ ^ n' := Nat.pow_le_pow_right hℓ h
  have q : n * ℓ ^ n ≤ n' * ℓ ^ n' := Nat.mul_le_mul h p
  have r : max 1 (n * ℓ ^ n) ^ n ≤ max 1 (n' * ℓ ^ n') ^ n' :=
    (Nat.pow_le_pow_left (max_le_max le_rfl q) n).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) h)
  exact Nat.mul_le_mul r (Nat.mul_le_mul h (Nat.add_le_add p
    (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul h p)) le_rfl)))

/-- **The cyclic factors of `ℤ^n / L`** (Section 44) for integer rows of absolute sum at most `ℓ`: at most `n`
factors of orders `a i ≠ 1` (`0` for an infinite factor) at most `ℓ^n`, generators of absolute sum at most
`genB n ℓ`, and coordinates `φ`, additive modulo the orders, that vanish modulo the orders exactly on the row
lattice, are the unit vectors at the generators, and are bounded linearly in the absolute sum of the vector. -/
theorem exists_factors {m n : ℕ} (R : Fin m → Fin n → ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ (ℓ : ℤ)) :
    ∃ (s : ℕ) (a : Fin s → ℕ) (G : Fin s → Fin n → ℤ) (φ : (Fin n → ℤ) → Fin s → ℤ),
      s ≤ n ∧ (∀ i, a i ≠ 1 ∧ a i ≤ ℓ ^ n) ∧ (∀ i, ∑ j, |G i j| ≤ (genB n ℓ : ℤ)) ∧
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
  obtain ⟨u, cf, ht, hcfu, hcf0, hub, hcfb⟩ := free_decomp θ dt hdet' J hJ hθJ hcov Bθ hB0 hB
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
  let red : (Fin n → ℤ) → Fin n → ℤ := fun x => x - ∑ t, (LatticeFactors.qv R r0 S x t / dt) • R (r0 t)
  have hgen0 : (0 : ℤ) ≤ (n : ℤ) * (ℓ : ℤ) ^ n + n * (1 + n * Bθ) := by positivity
  have hgenB : (genB n ℓ : ℤ) = n * ℓ + (n * (ℓ : ℤ) ^ n + n * (1 + n * Bθ)) := by
    simp only [genB, hBθ]; push_cast; ring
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
        _ ≤ genB n ℓ := by rw [hgenB]; linarith
    · simp only [Fin.append_right]
      refine (hub k).trans ?_
      rw [hgenB]
      have : (n : ℤ) * |dt| ≤ n * (ℓ : ℤ) ^ n := by gcongr
      have : (0 : ℤ) ≤ n * ℓ := by positivity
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
          simp only [hne, Ne.symm hne, ite_false, zero_sub, Pi.single_apply, Fin.castAdd_inj, hii, Ne.symm hii, ite_false]
          rw [← mul_neg]
          exact Int.emod_eq_zero_of_dvd (Dvd.intro _ rfl)
      · simp [Fin.append_right, hcf, natAdd_ne_castAdd']
    · funext i'
      simp only [Fin.append_right]
      have htv : tv (u k) = 0 := Subtype.ext (by
        simp only [tv, hcfu k, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, sub_self, ZeroMemClass.coe_zero])
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) i'
      · simp [Fin.append_left, rv, htv, castAdd_ne_natAdd']
      · simp [Fin.append_right, hcfu k, Pi.single_apply]

end SymPlGH.Decision.Loops
