module

public import SymPlGH.Decision.Arithmetic.Specialize
public import Mathlib.NumberTheory.Fermat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Data.Int.Range
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# The specialization has exactly the relations of the entries

See Lemmas 18.4 and 17.29. The free generators are sent to the
Fermat numbers `F_k = 2^(2^k) + 1`. They are pairwise coprime and larger than
one, hence multiplicatively independent (`target_indep`, by the `p`-adic
valuation at a prime factor of `F_k`); this is all that Section 18 uses of the primes being distinct.

* `isRelC_spec_iff`: given a unimodular change of coordinates `U V = 1` and a
  set `F` with `(V v)_F = 0` for every relation `v` and `z^{U e_k}` torsion
  off `F`, the specialized numbers have exactly the relations of `z`.
* `spec_split`: every specialized number is a root of unity times a positive
  rational.
* `exists_cert`: such `U`, `V`, `F` exist, by the Smith normal form of the
  relation lattice (Mathlib `Submodule.smithNormalForm`): if `aᵢ b_{f i}` is a
  basis of the relations, `z^{b_{f i}}` is torsion and every relation has zero
  coordinates off the range of `f`.
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open Matrix

/-! ### The targets -/

/-- The specialization target of the `k`-th free generator: the Fermat number `F_k`. -/
def target (k : ℕ) : ℕ := Nat.fermatNumber k

/-- Every target value (the Fermat number `F_k = 2^(2^k) + 1`) is larger than one. -/
theorem one_lt_target (k : ℕ) : 1 < target k := by
  have h := Nat.fermatNumber_strictMono.monotone (Nat.zero_le k)
  simp only [Nat.fermatNumber_zero] at h
  unfold target; omega

/-- The `p`-adic valuation of a product of integer powers of nonzero rationals is the weighted sum
    of the valuations. -/
theorem padicValRat_prod_zpow (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (r : ι → ℚ)
    (hr : ∀ i, r i ≠ 0) (w : ι → ℤ) :
    padicValRat p (∏ i ∈ s, r i ^ w i) = ∑ i ∈ s, w i * padicValRat p (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      padicValRat.mul (zpow_ne_zero _ (hr j))
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hr i)), padicValRat.zpow, ih]

/-- **The Fermat numbers are multiplicatively independent.** -/
theorem target_indep {n : ℕ} (F : Finset (Fin n)) (w : Fin n → ℤ)
    (h : ∏ k ∈ F, ((target k : ℕ) : ℚ) ^ w k = 1) : ∀ k ∈ F, w k = 0 := by
  intro k hk
  have hk1 := one_lt_target k
  have hp : (target k).minFac.Prime := Nat.minFac_prime (by omega)
  have : Fact (target k).minFac.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat (target k).minFac) h
  rw [padicValRat_prod_zpow _ F _ (fun i => by have := one_lt_target i; positivity) w,
    padicValRat.one] at hv
  rw [Finset.sum_eq_single k (fun j _ hjk => ?_) (fun h => absurd hk h)] at hv
  · have h1 : 1 ≤ padicValNat (target k).minFac (target k) :=
      by rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd (by omega) (Nat.minFac_dvd _)
    rw [padicValRat.of_nat] at hv
    have : ((multiplicity (target k).minFac (target k) : ℕ) : ℤ) ≠ 0 := by
      rw [← Nat.padicValNat_def]; omega
    exact (mul_eq_zero.1 hv).resolve_right this
  · rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd, Nat.cast_zero, mul_zero]
    intro hd
    have hcop : Nat.Coprime (target j) (target k) :=
      Nat.coprime_fermatNumber_fermatNumber (Fin.val_ne_of_ne hjk)
    have h1 : (target k).minFac ∣ Nat.gcd (target j) (target k) :=
      Nat.dvd_gcd hd (Nat.minFac_dvd _)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h1
    exact hp.one_lt.ne' h1

/-! ### Torsion -/

/-- An integer power of a complex number of finite order has finite order. -/
theorem isOfFinOrder_zpowC {x : ℂ} (hx : IsOfFinOrder x) (e : ℤ) : IsOfFinOrder (x ^ e) := by
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hxm,
    _root_.one_zpow]

/-- A finite product of complex numbers of finite order has finite order. -/
theorem isOfFinOrder_prodC {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsOfFinOrder (f i)) : IsOfFinOrder (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (by simp)).mul (ih fun i hi => h i (by simp [hi]))

/-- A root of unity times a positive rational is one only if both are. -/
theorem eq_one_of_tors_mul {t : ℂ} (ht : IsOfFinOrder t) {q : ℚ} (hq : 0 < q)
    (h : t * (q : ℂ) = 1) : q = 1 ∧ t = 1 := by
  obtain ⟨m, hm, htm⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
  have h1 : ((q ^ m : ℚ) : ℂ) = 1 := by
    have := congrArg (· ^ m) h
    simp only [mul_pow, htm, one_mul, one_pow] at this
    push_cast; exact this
  have h2 : q ^ m = 1 := by exact_mod_cast h1
  have hq1 : q = 1 := (pow_eq_one_iff_of_nonneg hq.le hm.ne').1 h2
  refine ⟨hq1, ?_⟩
  rw [hq1, Rat.cast_one, mul_one] at h
  exact h

/-! ### The specialized numbers -/

variable {n : ℕ}

/-- The specialized generators: `F_k` on `F`, the torsion generator `z^{U e_k}` off `F`. -/
noncomputable def gen (z : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n))
    (k : Fin n) : ℂ :=
  if k ∈ F then ((target k : ℕ) : ℂ) else pw z (col U k)

/-- The specialized numbers `∏_k gen_k ^ V k i`. -/
noncomputable def spec (z : Fin n → ℂ) (U V : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n))
    (i : Fin n) : ℂ :=
  specVal z U V F (fun k => ((target k : ℕ) : ℂ)) i

/-- For nonzero `zᵢ`, every monomial is nonzero. -/
theorem pw_ne_zero (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (v : Fin n → ℤ) : pw z v ≠ 0 :=
  prod_zpow_ne_zero v hz

/-- For nonzero `zᵢ`, every specialized generator `gen z U F k` is nonzero. -/
theorem gen_ne_zero (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (U : Matrix (Fin n) (Fin n) ℤ)
    (F : Finset (Fin n)) (k : Fin n) : gen z U F k ≠ 0 := by
  unfold gen
  split_ifs
  · have := one_lt_target k
    exact_mod_cast (show target k ≠ 0 by omega)
  · exact pw_ne_zero z hz _

/-- Splitting a product of powers of the generators into its torsion part and
its positive rational part. -/
theorem prod_gen_split (z : Fin n → ℂ) (U : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n))
    (e : Fin n → ℤ) :
    ∏ k, gen z U F k ^ e k =
      (∏ k ∈ Finset.univ.filter (· ∉ F), pw z (col U k) ^ e k) *
        ((∏ k ∈ F, ((target k : ℕ) : ℚ) ^ e k : ℚ) : ℂ) := by
  classical
  rw [← Finset.prod_filter_not_mul_prod_filter (Finset.univ) (· ∈ F)]
  congr 1
  · exact Finset.prod_congr rfl fun k hk => by
      rw [Finset.mem_filter] at hk
      simp [gen, hk.2]
  · push_cast
    have : Finset.univ.filter (· ∈ F) = F := by ext k; simp
    rw [this]
    exact Finset.prod_congr rfl fun k hk => by simp [gen, hk]

/-- Every product of integer powers of the target values over a finite set is a positive rational. -/
theorem pos_prod_target (F : Finset (Fin n)) (e : Fin n → ℤ) :
    0 < ∏ k ∈ F, ((target k : ℕ) : ℚ) ^ e k :=
  Finset.prod_pos fun k _ => zpow_pos (by have := one_lt_target k; positivity) _

section Cert

variable (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1)
  (F : Finset (Fin n)) (htor : ∀ k ∉ F, IsOfFinOrder (pw z (col U k)))

include hz in
/-- The monomial of the specialized numbers at `v` is the product of the generators raised to the
    coordinates of `V *ᵥ v`. -/
theorem pw_spec (v : Fin n → ℤ) : pw (spec z U V F) v = ∏ k, gen z U F k ^ (V *ᵥ v) k :=
  pw_specVal z U V F _ (gen_ne_zero z hz U F) v

include hz hUV in
/-- If `V *ᵥ v` vanishes on the free part, the monomial of the specialized numbers at `v` equals
    that of the original numbers. -/
theorem pw_spec_eq (v : Fin n → ℤ) (hF : ∀ k ∈ F, (V *ᵥ v) k = 0) :
    pw (spec z U V F) v = pw z v := by
  rw [pw_spec z hz, pw_decompose z hz U V hUV]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ F
  · rw [hF k hk, zpow_zero, zpow_zero]
  · simp [gen, hk]

include hz hUV htor in
/-- **The specialization has exactly the relations of `z`.** -/
theorem isRelC_spec_iff (hrel : ∀ v, IsRelC z v → ∀ k ∈ F, (V *ᵥ v) k = 0)
    (v : Fin n → ℤ) : IsRelC (spec z U V F) v ↔ IsRelC z v := by
  constructor
  · intro h
    have h' : pw (spec z U V F) v = 1 := h
    rw [pw_spec z hz, prod_gen_split] at h'
    obtain ⟨hq, -⟩ := eq_one_of_tors_mul
      (isOfFinOrder_prodC _ _ fun k hk => isOfFinOrder_zpowC
        (htor k (Finset.mem_filter.1 hk).2) _) (pos_prod_target F _) h'
    have hF := target_indep F _ hq
    have := pw_spec_eq z hz U V hUV F v hF
    change pw z v = 1
    rw [← this]; exact h
  · intro h
    change pw (spec z U V F) v = 1
    rw [pw_spec_eq z hz U V hUV F v (hrel v h)]
    exact h

include htor in
/-- Every specialized number is a root of unity times a positive rational. -/
theorem spec_split (i : Fin n) : ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧
    spec z U V F i = φ * c := by
  have h : spec z U V F i = ∏ k, gen z U F k ^ V k i := rfl
  rw [prod_gen_split] at h
  exact ⟨_, _, isOfFinOrder_prodC _ _ fun k hk => isOfFinOrder_zpowC
    (htor k (Finset.mem_filter.1 hk).2) _, pos_prod_target F _, h⟩

include hz in
/-- Every specialized number `spec z U V F i` is nonzero. -/
theorem spec_ne_zero (i : Fin n) : spec z U V F i ≠ 0 :=
  show ∏ k, gen z U F k ^ V k i ≠ 0 from Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (gen_ne_zero z hz U F k)

end Cert

/-! ### Existence of the certificate -/

/-- The lattice of relations among nonzero numbers. -/
noncomputable def relLattice (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | IsRelC z v}
  add_mem' {v w} hv hw := by
    change pw z (v + w) = 1
    rw [pw_add z hz, show pw z v = 1 from hv, show pw z w = 1 from hw, one_mul]
  zero_mem' := pw_zero z
  smul_mem' c v hv := by
    change pw z (c • v) = 1
    rw [pw_smul, show pw z v = 1 from hv, _root_.one_zpow]

/-- **A certificate exists** (Smith normal form of the relation lattice). -/
theorem exists_cert (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n)), U * V = 1 ∧
      (∀ v, IsRelC z v → ∀ k ∈ F, (V *ᵥ v) k = 0) ∧
      ∀ k ∉ F, IsOfFinOrder (pw z (col U k)) := by
  classical
  obtain ⟨m, snf⟩ := (relLattice z hz).smithNormalForm (Pi.basisFun ℤ (Fin n))
  let U : Matrix (Fin n) (Fin n) ℤ := fun i k => snf.bM k i
  let V : Matrix (Fin n) (Fin n) ℤ := fun k i => snf.bM.repr (Pi.single i 1) k
  have hV : ∀ v : Fin n → ℤ, V *ᵥ v = snf.bM.repr v := by
    intro v
    ext k
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, V]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨U, V, (Finset.univ.filter fun k => k ∉ Set.range snf.f), ?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (snf.bM.sum_repr (Pi.single j 1)) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Pi.single_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro v hv k hk
    rw [hV]
    exact snf.repr_eq_zero_of_notMem_range ⟨v, hv⟩ (Finset.mem_filter.1 hk).2
  · intro k hk
    have hk' : k ∈ Set.range snf.f := by simpa using hk
    obtain ⟨i, rfl⟩ := hk'
    have hmem : (snf.bN i : Fin n → ℤ) ∈ relLattice z hz := (snf.bN i).2
    rw [snf.snf] at hmem
    have h1 : pw z (col U (snf.f i)) ^ snf.a i = 1 := by
      rw [← pw_smul]
      exact hmem
    have ha : snf.a i ≠ 0 := by
      intro h0
      have := snf.snf i
      rw [h0, zero_smul] at this
      exact snf.bN.ne_zero i (Subtype.ext this)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨(snf.a i).natAbs, Int.natAbs_pos.2 ha, ?_⟩
    rcases Int.natAbs_eq (snf.a i) with h | h
    · rw [h] at h1; exact_mod_cast h1
    · rw [h, _root_.zpow_neg, inv_eq_one] at h1; exact_mod_cast h1

end SymPlGH.Decision.Arithmetic
