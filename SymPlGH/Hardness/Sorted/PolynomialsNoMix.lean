module

public import SymPlGH.Hardness.Sorted.PolynomialsFactor

/-!
# The factorization when no prime factor mixes two groups

See Theorem 27.6. The one-edge form Lemma 27.7 at every
edge shows that every occurring parameter `z_{ag}` lies in exactly one
prime factor of `Z`, with degree one and multiplicity `m g`
(`prime_factor_of_oneEdgeForm`). If moreover no prime factor of `Z`
involves parameters of two groups (`NoMixedPrime`), the prime factors of
each group have pairwise disjoint sets of variables, and their product
`L g` is multi-affine in the parameters of `g` and free of the others:
`Z = c ∏_g L g ^ m g` (`exists_factorization_of_noMixedPrime`). No
linkage between edges is used; it enters only through `NoMixedPrime`.

* `NoMixedPrime Z`: every prime factor of `Z` involves the parameters of
  one group only.
* `exists_factorization_of_noMixedPrime`: the factorization of Theorem 27.6.
* `Net.nonempty_factorization_of_noMixedPrime`: for a plane network over
  the class, the normalized factorization of Theorem 27.6
  (`Net.Factorization`), with `Z(0) = 1` (Section 27).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted

open MvPolynomial

section NoMix

variable {E Γ K : Type} [Field K] [Fintype Γ]

/-- No prime factor of `Z` involves parameters of two different groups. -/
def NoMixedPrime (Z : MvPolynomial (E × Γ) K) : Prop :=
  ∀ P, Prime P → P ∣ Z → ∀ v w : E × Γ, degreeOf v P ≠ 0 → degreeOf w P ≠ 0 → v.2 = w.2

omit [Fintype Γ] in
/-- A polynomial of degree zero in every variable is a constant. -/
theorem eq_C_of_degreeOf_eq_zero {σ : Type} {D : MvPolynomial σ K} (h : ∀ v, degreeOf v D = 0) :
    D = C (D.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  exact Finset.eq_empty_of_forall_notMem fun v hv => (mem_vars_iff_degreeOf_ne_zero.mp hv) (h v)

/-- The inductive step: a divisor `D` of `Z` that contains the full power
`P ^ m g` of each of its prime factors is a constant times a product of
multi-affine group polynomials, each involving only variables of `D`. -/
theorem exists_factorization_of_noMixedPrime_aux {m : Γ → ℕ} {Z : MvPolynomial (E × Γ) K}
    (hZ : Z ≠ 0) (form : ∀ a, OneEdgeForm m Z a) (hmix : NoMixedPrime Z) :
    ∀ n (D : MvPolynomial (E × Γ) K), totalDegree D = n → D ∣ Z →
      (∀ P, Prime P → P ∣ D → ∀ v, degreeOf v P ≠ 0 → P ^ m v.2 ∣ D) →
      ∃ (c : K) (L : Γ → MvPolynomial (E × Γ) K), D = C c * ∏ g, L g ^ m g ∧
        (∀ g a, degreeOf (a, g) (L g) ≤ 1) ∧ (∀ g a h, h ≠ g → degreeOf (a, h) (L g) = 0) ∧
        ∀ g w, degreeOf w (L g) ≠ 0 → degreeOf w D ≠ 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hDZ hpow
  have hD0 : D ≠ 0 := fun h => hZ (zero_dvd_iff.mp (h ▸ hDZ))
  by_cases hconst : ∀ v, degreeOf v D = 0
  · refine ⟨D.coeff 0, fun _ => 1, ?_, fun _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ w h => by simp at h⟩
    rw [eq_C_of_degreeOf_eq_zero hconst]
    simp
  push Not at hconst
  obtain ⟨⟨a, g⟩, hv⟩ := hconst
  obtain ⟨P, hP, hPD, hPv⟩ := exists_prime_dvd_of_degreeOf_ne_zero hD0 hv
  have hPZ : P ∣ Z := hPD.trans hDZ
  have an := prime_factor_of_oneEdgeForm hZ (form a) hP hPZ hPv
  -- every variable of `P` lies in the group `g`
  have hgrp : ∀ w, degreeOf w P ≠ 0 → w.2 = g := fun w hw =>
    (hmix P hP hPZ (a, g) w hPv hw).symm
  -- `P` has degree at most one in every variable
  have hP1 : ∀ w, degreeOf w P ≤ 1 := by
    intro w
    by_cases hw : degreeOf w P = 0
    · omega
    · exact le_of_eq (prime_factor_of_oneEdgeForm hZ (form w.1) hP hPZ (g := w.2) hw).1
  have hmg : m g ≠ 0 := by
    intro h0
    apply an.2.2.2.1
    rw [h0, zero_add, pow_one]
    exact hPZ
  obtain ⟨D', hD'⟩ := hpow P hP hPD (a, g) hPv
  dsimp only at hD'
  have hD'0 : D' ≠ 0 := fun h => hD0 (by rw [hD', h, mul_zero])
  have hPD' : ¬ P ∣ D' := by
    intro h
    apply an.2.2.2.1
    refine dvd_trans ?_ hDZ
    rw [hD', pow_succ]
    exact mul_dvd_mul_left _ h
  -- the uniqueness of the prime factor through a variable
  have huniq : ∀ Q w, Prime Q → Q ∣ D → degreeOf w P ≠ 0 → degreeOf w Q ≠ 0 → Associated P Q :=
    fun Q w hQ hQD hwP hwQ => (prime_factor_of_oneEdgeForm hZ (form w.1) hP hPZ (g := w.2) hwP).2.2.2.2
      Q hQ (hQD.trans hDZ) hwQ
  have hdeg : totalDegree D' < n := by
    have hPm : P ^ m g ≠ 0 := pow_ne_zero _ hP.ne_zero
    have h1 := totalDegree_mul_of_isDomain hPm hD'0
    rw [← hD', hn] at h1
    have h2 : 1 ≤ totalDegree (P ^ m g) := by
      have := degreeOf_le_totalDegree (P ^ m g) (a, g)
      have h3 : degreeOf (a, g) (P ^ m g) = m g := by
        rw [degreeOf_pow_eq _ _ _ hP.ne_zero, an.1, mul_one]
      omega
    omega
  have hD'Z : D' ∣ Z := (Dvd.intro_left _ hD'.symm).trans hDZ
  have hpow' : ∀ Q, Prime Q → Q ∣ D' → ∀ v, degreeOf v Q ≠ 0 → Q ^ m v.2 ∣ D' := by
    intro Q hQ hQD' v hvQ
    have hQD : Q ∣ D := hQD'.trans (Dvd.intro_left _ hD'.symm)
    have hnot : ¬ Q ∣ P ^ m g := by
      intro h
      have hQP : Q ∣ P := hQ.dvd_of_dvd_pow h
      have hass : Associated Q P := hQ.associated_of_dvd hP hQP
      exact hPD' (hass.symm.dvd.trans hQD')
    have := hpow Q hQ hQD v hvQ
    rw [hD'] at this
    exact hQ.pow_dvd_of_dvd_mul_left _ hnot this
  obtain ⟨c, L, hL, haff, hfree, hvars⟩ := ih _ hdeg D' rfl hD'Z hpow'
  -- the variables of the group polynomials avoid `P`
  have hdisj : ∀ h w, degreeOf w (L h) ≠ 0 → degreeOf w P = 0 := by
    intro h w hw
    by_contra hwP
    obtain ⟨Q, hQ, hQD', hQw⟩ := exists_prime_dvd_of_degreeOf_ne_zero hD'0 (hvars h w hw)
    have hass := huniq Q w hQ (hQD'.trans (Dvd.intro_left _ hD'.symm)) hwP hQw
    exact hPD' (hass.dvd.trans hQD')
  let L' : Γ → MvPolynomial (E × Γ) K := Function.update L g (P * L g)
  have hLg0 : L g ≠ 0 := by
    intro h0
    apply hD'0
    rw [hL, Finset.prod_eq_zero (Finset.mem_univ g) (by rw [h0, zero_pow hmg]), mul_zero]
  refine ⟨c, L', ?_, ?_, ?_, ?_⟩
  · rw [hD', hL]
    have hprod : ∏ h, L' h ^ m h = P ^ m g * ∏ h, L h ^ m h := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g),
        ← Finset.mul_prod_erase _ (fun h => L h ^ m h) (Finset.mem_univ g)]
      have hrest : ∏ h ∈ Finset.univ.erase g, L' h ^ m h = ∏ h ∈ Finset.univ.erase g, L h ^ m h :=
        Finset.prod_congr rfl fun h hh => by
          simp only [L', Function.update_of_ne (Finset.ne_of_mem_erase hh)]
      rw [hrest]
      simp only [L', Function.update_self, mul_pow]
      ring
    rw [hprod]
    ring
  · intro h b
    by_cases hh : h = g
    · subst hh
      simp only [L', Function.update_self]
      rw [degreeOf_mul_eq hP.ne_zero hLg0]
      by_cases hbP : degreeOf (b, h) P = 0
      · rw [hbP, zero_add]
        exact haff h b
      · have : degreeOf (b, h) (L h) = 0 := by
          by_contra hne
          exact hbP (hdisj h (b, h) hne)
        rw [this, add_zero]
        exact hP1 _
    · simp only [L', Function.update_of_ne hh]
      exact haff h b
  · intro h b h' hh'
    by_cases hh : h = g
    · subst hh
      simp only [L', Function.update_self]
      rw [degreeOf_mul_eq hP.ne_zero hLg0, hfree h b h' hh']
      by_contra hne
      exact hh' (hgrp (b, h') (by omega))
    · simp only [L', Function.update_of_ne hh]
      exact hfree h b h' hh'
  · intro h w hw
    have hD'D : D' ∣ D := Dvd.intro_left _ hD'.symm
    by_cases hh : h = g
    · subst hh
      simp only [L', Function.update_self] at hw
      rw [degreeOf_mul_eq hP.ne_zero hLg0] at hw
      by_cases hwP : degreeOf w P = 0
      · rw [hwP, zero_add] at hw
        have := degreeOf_le_of_dvd hD'D hD0 (v := w)
        have := hvars h w hw
        omega
      · have := degreeOf_le_of_dvd hPD hD0 (v := w)
        omega
    · simp only [L', Function.update_of_ne hh] at hw
      have := degreeOf_le_of_dvd hD'D hD0 (v := w)
      have := hvars h w hw
      omega

/-- **The factorization of Lemma 27.8 without linkage**: if the one-edge
form holds at every edge and no prime factor of `Z` mixes two groups, then
`Z = c ∏_g L g ^ m g` with `L g` of degree at most one in each parameter of
`g` and free of the parameters of the other groups. -/
theorem exists_factorization_of_noMixedPrime {m : Γ → ℕ} {Z : MvPolynomial (E × Γ) K}
    (hZ : Z ≠ 0) (form : ∀ a, OneEdgeForm m Z a) (hmix : NoMixedPrime Z) :
    ∃ (c : K) (L : Γ → MvPolynomial (E × Γ) K), Z = C c * ∏ g, L g ^ m g ∧
      (∀ g a, degreeOf (a, g) (L g) ≤ 1) ∧ (∀ g a h, h ≠ g → degreeOf (a, h) (L g) = 0) := by
  obtain ⟨c, L, h1, h2, h3, -⟩ := exists_factorization_of_noMixedPrime_aux hZ form hmix _ Z rfl
    dvd_rfl fun P hP hPZ v hv => (prime_factor_of_oneEdgeForm hZ (form v.1) hP hPZ (g := v.2) hv).2.2.1
  exact ⟨c, L, h1, h2, h3⟩

end NoMix

namespace Cycles

open PlanarHom.Boolean SymPlGH.IsingProbes SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable {N : Net Lk Cn V} {group : Fin e → G}

/-- **(Theorem 27.6) for a plane network with no mixed prime factor**:
the factorization `Z = ∏_g L_g^{m_g}` with `L_g(0) = 1`, `L_g` multi-affine in
the parameters of its group and free of the others. -/
theorem nonempty_factorization_of_noMixedPrime [Fintype G] [DecidableEq Lk]
    {K : PlaneClass group} (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (hcut : CutBinaries K) (he : 0 < e)
    (hmix : NoMixedPrime (N.Z group A)) : Nonempty (N.Factorization group A) := by
  have h1 : constantCoeff (N.Z group A) = 1 := N.constantCoeff_Z hA
  have hZ : N.Z group A ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  have form := N.oneEdgeForm P A hQ hcut he hZ
  obtain ⟨c, L, hZL, haff, hfree⟩ := exists_factorization_of_noMixedPrime hZ form hmix
  have hmult : ∀ g, fiberCount group g = mult group g := fun g => by
    unfold fiberCount mult
    congr
  -- the product over the groups in use
  have hprod : ∏ g, L g ^ fiberCount group g = ∏ x : Grp group, L x.1 ^ mult group x.1 := by
    let T : Finset G := Finset.univ.filter fun g => ∃ i, group i = g
    have hmemT : ∀ g, g ∈ T ↔ ∃ i, group i = g := fun g => by simp [T]
    rw [← Finset.prod_subset (Finset.subset_univ T) fun g _ hg => by
      have : fiberCount group g = 0 := by
        rw [hmult, mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ hi => hg ((hmemT g).mpr ⟨i, hi⟩)
      rw [this, pow_zero]]
    rw [Finset.prod_subtype T hmemT]
    exact Finset.prod_congr rfl fun x _ => by rw [hmult]
  rw [hprod] at hZL
  obtain ⟨L', hL'eq, hL'⟩ := normalize_factorization (L := fun x : Grp group => L x.1) hZL h1
  exact ⟨⟨L', hL'eq, fun x => (hL' x).1, fun x a => ((hL' x).2 (a, x.1)).trans (haff x.1 a),
    fun x a h hh => Nat.le_zero.mp (((hL' x).2 (a, h)).trans (le_of_eq (hfree x.1 a h hh)))⟩⟩

end Net

end Cycles

end SymPlGH.Hardness.Sorted
