module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Prime.Lemmas
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Polynomials: factorization of a network polynomial at an Ising unit

The algebraic core of Theorem 27.6, over any field.

The network polynomial `Z` lives in `MvPolynomial (E × Γ) K`: the
variable `(a, g)` is the parameter `z_{ag}` of the marked edge `a` in the
group `g` of tied bits, with multiplicity `m g`. The plane network enters
only through three kinds of facts, which are the hypotheses here.

* `OneEdgeForm m Z a` (Lemma 27.7, one edge): after clearing a nonzero
  denominator free of the parameters of `a`, `Z` is a constant times
  `∏ g, (A g + B g z_{ag})^{m g}` with all of `c, A, B` free of `a`.
* Occurrence of a variable (Theorem 27.6, the subdivision): `degreeOf v Z ≠ 0`;
  `degreeOf_ne_zero_of_eval_ne` derives it from two evaluations.
* Linkage (Lemma 27.8, the plane augmentation): one prime factor of `Z`
  involves two given parameters of one group; `linked_of_eval` derives it
  from the criterion of Lemma 27.7 (a specialization `c (A + B u v)^m`).

Main results.

* `prime_factor_of_oneEdgeForm` (Lemma 27.7): a prime
  factor `P` of `Z` involving `z_{ag}` has degree one in it, involves no
  other parameter of the edge `a`, occurs with multiplicity exactly
  `m g`, and is the only prime factor involving `z_{ag}` up to units.
  The text argues by separability over the fraction field; the proof here
  needs only that `P` divides the linear factor `A g + B g z_{ag}`, and
  holds in every characteristic.
* `factorization_of_linked`: if every base parameter occurs and the base
  edges are linked within each group, then
  `Z = W * ∏ g, L g ^ m g` with `W` free of all base parameters and each
  `L g` multi-affine in the base parameters of its group and free of the
  base parameters of the other groups.
* `specialize_factorization` (Theorem 27.6): specializing all
  non-base parameters to constants gives form, `C c * ∏ g, L g ^ m g`
  with `L g` multi-affine in the base parameters of group `g` only.
* (Section 27): `eq_of_pow_eq_of_constantCoeff` (normalized roots are unique),
  `normalize_factorization` (`Z(0) = 1` allows `c = 1`, `L g (0) = 1`),
  `coeff_nsmul_pow_of_multiAffine` and `coeff_mul_of_free` (the
  coefficient of `∏_{a∈S} z_{ag}^{m g}` is the `m g`-th power of the
  coefficient of `∏_{a∈S} z_{ag}` in `L g`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open MvPolynomial

section Degree

variable {σ K : Type} [Field K]

/-- The degree in a variable of a divisor of a nonzero polynomial is at most that of the
    polynomial. -/
theorem degreeOf_le_of_dvd {v : σ} {p q : MvPolynomial σ K} (h : p ∣ q) (hq : q ≠ 0) :
    degreeOf v p ≤ degreeOf v q := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  omega

/-- A unit polynomial has degree zero in every variable. -/
theorem degreeOf_eq_zero_of_isUnit {v : σ} {u : MvPolynomial σ K} (hu : IsUnit u) :
    degreeOf v u = 0 := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have := degreeOf_mul_eq (n := v) hu0 hw0
  rw [hw, degreeOf_one] at this
  omega

/-- Associated polynomials have the same degree in every variable. -/
theorem degreeOf_eq_of_associated {v : σ} {p q : MvPolynomial σ K} (h : Associated p q) :
    degreeOf v p = degreeOf v q := by
  obtain ⟨u, rfl⟩ := h
  by_cases hp : p = 0
  · simp [hp]
  · rw [degreeOf_mul_eq hp (Units.ne_zero u), degreeOf_eq_zero_of_isUnit u.isUnit, add_zero]

/-- A nonzero polynomial involving `v` has a prime factor involving `v`. -/
theorem exists_prime_dvd_of_degreeOf_ne_zero {v : σ} {Z : MvPolynomial σ K} (hZ : Z ≠ 0)
    (hv : degreeOf v Z ≠ 0) : ∃ P, Prime P ∧ P ∣ Z ∧ degreeOf v P ≠ 0 := by
  induction Z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hZ
  | h₂ x hx => exact absurd (degreeOf_eq_zero_of_isUnit hx) hv
  | h₃ a p ha hp ih =>
      by_cases hpv : degreeOf v p = 0
      · have hav : degreeOf v a ≠ 0 := by
          rw [degreeOf_mul_eq hp.ne_zero ha, hpv, zero_add] at hv
          exact hv
        obtain ⟨P, hP, hPa, hPv⟩ := ih ha hav
        exact ⟨P, hP, hPa.mul_left p, hPv⟩
      · exact ⟨p, hp, dvd_mul_right p a, hpv⟩

/-- Evaluation ignores the coordinates of variables that do not occur. -/
theorem eval_eq_of_agree {p : MvPolynomial σ K} {s t : σ → K}
    (h : ∀ v, degreeOf v p ≠ 0 → s v = t v) : eval s p = eval t p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i ((mem_vars_iff_degreeOf_ne_zero).mp hi)) rfl

/-- Changing a variable of degree zero does not change the evaluation. -/
theorem eval_update_of_degreeOf_eq_zero [DecidableEq σ] {p : MvPolynomial σ K} {v : σ}
    (hv : degreeOf v p = 0) (s : σ → K) (y : K) : eval (Function.update s v y) p = eval s p := by
  apply eval_eq_of_agree
  intro w hw
  have : w ≠ v := by
    rintro rfl
    exact hw hv
  exact Function.update_of_ne this y s

end Degree

section Network

variable {E Γ K : Type} [Field K] [Fintype Γ]

/-- `p` does not involve any parameter of the marked edge `a`. -/
def EdgeFree (a : E) (p : MvPolynomial (E × Γ) K) : Prop := ∀ g, degreeOf (a, g) p = 0

/-- **One-edge form** (Lemma 27.7). Removing the
edge `a` exposes a binary of the Ising unit; pairing it with the edge
kernel gives `∏ g (A g + B g z_{ag})^{m g}` up to a factor free of `a`.
Clearing denominators, `d Z = c ∏ g (A g + B g z_{ag})^{m g}` with
`d ≠ 0` and `d, c, A g, B g` free of the parameters of `a`. -/
def OneEdgeForm (m : Γ → ℕ) (Z : MvPolynomial (E × Γ) K) (a : E) : Prop :=
  ∃ (d c : MvPolynomial (E × Γ) K) (A B : Γ → MvPolynomial (E × Γ) K),
    d ≠ 0 ∧ EdgeFree a d ∧ EdgeFree a c ∧ (∀ g, EdgeFree a (A g)) ∧ (∀ g, EdgeFree a (B g)) ∧
      d * Z = c * ∏ g, (A g + B g * X (a, g)) ^ m g

omit [Fintype Γ] in
/-- A polynomial linear in `(a, g)` with edge-free coefficients has degree at most one in `(a, g)`. -/
theorem degreeOf_linear_self_le {a : E} {A B : MvPolynomial (E × Γ) K} (hA : EdgeFree a A)
    (hB : EdgeFree a B) (g : Γ) : degreeOf (a, g) (A + B * X (a, g)) ≤ 1 := by
  have h1 := degreeOf_add_le (a, g) A (B * X (a, g))
  have h2 := degreeOf_mul_le (a, g) B (X (a, g))
  rw [hA g] at h1
  rw [hB g, degreeOf_X_self] at h2
  omega

omit [Fintype Γ] in
/-- A polynomial `A + B · X (a, g)` whose coefficients `A` and `B` are free of the edge `a` has
    degree zero in `(a, h)` for every `h ≠ g`. -/
theorem degreeOf_linear_ne {a : E} {A B : MvPolynomial (E × Γ) K} (hA : EdgeFree a A)
    (hB : EdgeFree a B) {g h : Γ} (hh : h ≠ g) : degreeOf (a, h) (A + B * X (a, g)) = 0 := by
  have h1 := degreeOf_add_le (a, h) A (B * X (a, g))
  have h2 := degreeOf_mul_le (a, h) B (X (a, g))
  rw [hA h] at h1
  rw [hB h, degreeOf_X_of_ne (fun e => hh (Prod.ext_iff.mp e).2)] at h2
  omega

/-- The prime factor analysis at one edge (Lemma 27.7). -/
theorem prime_factor_of_oneEdgeForm {m : Γ → ℕ} {Z : MvPolynomial (E × Γ) K} {a : E}
    (hZ : Z ≠ 0) (form : OneEdgeForm m Z a) {P : MvPolynomial (E × Γ) K} (hP : Prime P)
    (hPZ : P ∣ Z) {g : Γ} (hg : degreeOf (a, g) P ≠ 0) :
    degreeOf (a, g) P = 1 ∧ (∀ h, h ≠ g → degreeOf (a, h) P = 0) ∧ P ^ m g ∣ Z ∧
      ¬ P ^ (m g + 1) ∣ Z ∧
      ∀ P', Prime P' → P' ∣ Z → degreeOf (a, g) P' ≠ 0 → Associated P P' := by
  classical
  obtain ⟨d, c, A, B, hd, hdf, hcf, hAf, hBf, heq⟩ := form
  let x : Γ → MvPolynomial (E × Γ) K := fun h => A h + B h * X (a, h)
  have heq' : d * Z = c * ∏ h, x h ^ m h := heq
  have hxself : ∀ h, degreeOf (a, h) (x h) ≤ 1 := fun h => degreeOf_linear_self_le (hAf h) (hBf h) h
  have hxne : ∀ h h', h' ≠ h → degreeOf (a, h') (x h) = 0 :=
    fun h h' hh => degreeOf_linear_ne (hAf h) (hBf h) hh
  have hprod : c * ∏ h, x h ^ m h ≠ 0 := by
    rw [← heq']
    exact mul_ne_zero hd hZ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hprod
  have hxpow : ∀ h, x h ^ m h ≠ 0 := fun h =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod)) h (Finset.mem_univ h)
  have hdivx : ∀ Q h, Prime Q → Q ∣ x h ^ m h → x h ≠ 0 ∧ Q ∣ x h := by
    intro Q h hQ hQh
    have hm : m h ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hQh
      exact hQ.not_isUnit (isUnit_of_dvd_one hQh)
    exact ⟨fun h0 => hxpow h (by rw [h0, zero_pow hm]), hQ.dvd_of_dvd_pow hQh⟩
  -- A prime factor of `Z` involving `z_{ag}` divides the linear factor of `g`.
  have key : ∀ Q, Prime Q → Q ∣ Z → degreeOf (a, g) Q ≠ 0 → Q ∣ x g ^ m g := by
    intro Q hQ hQZ hQg
    have hQ' : Q ∣ c * ∏ h, x h ^ m h := heq' ▸ hQZ.mul_left d
    rcases hQ.dvd_or_dvd hQ' with hQc | hQp
    · exact absurd (Nat.le_zero.mp ((degreeOf_le_of_dvd hQc hc0).trans (le_of_eq (hcf g)))) hQg
    · obtain ⟨h, -, hQh⟩ := (Prime.dvd_finsetProd_iff hQ _).mp hQp
      obtain ⟨hx0, hQx⟩ := hdivx Q h hQ hQh
      by_cases hgh : g = h
      · rw [hgh]
        exact hQh
      · have := degreeOf_le_of_dvd (v := (a, g)) hQx hx0
        rw [hxne h g hgh] at this
        omega
  obtain ⟨hx0, hPx⟩ := hdivx P g hP (key P hP hPZ hg)
  have hdeg1 : degreeOf (a, g) P = 1 := by
    have := (degreeOf_le_of_dvd (v := (a, g)) hPx hx0).trans (hxself g)
    omega
  obtain ⟨y, hy⟩ := hPx
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ hx0)
  have hydeg : degreeOf (a, g) y = 0 := by
    have h1 := degreeOf_mul_eq (n := (a, g)) hP.ne_zero hy0
    have h2 := hxself g
    rw [← hy] at h1
    omega
  have hPy : ¬ P ∣ y := fun h' => by
    have := degreeOf_le_of_dvd (v := (a, g)) h' hy0
    omega
  have hPd : ¬ P ∣ d := fun h' => by
    have := degreeOf_le_of_dvd (v := (a, g)) h' hd
    rw [hdf g] at this
    omega
  refine ⟨hdeg1, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have := degreeOf_le_of_dvd (v := (a, h)) ⟨y, hy⟩ hx0
    rw [hxne g h hh] at this
    omega
  · apply hP.pow_dvd_of_dvd_mul_left (m g) hPd
    rw [heq']
    refine Dvd.dvd.mul_left ?_ c
    exact (pow_dvd_pow_of_dvd ⟨y, hy⟩ (m g)).trans
      (Finset.dvd_prod_of_mem (fun h => x h ^ m h) (Finset.mem_univ g))
  · intro hdiv
    have h1 : P ^ (m g + 1) ∣ (c * (∏ h ∈ Finset.univ.erase g, x h ^ m h) * y ^ m g) * P ^ m g := by
      have : (c * (∏ h ∈ Finset.univ.erase g, x h ^ m h) * y ^ m g) * P ^ m g = d * Z := by
        rw [heq', ← Finset.prod_erase_mul _ _ (Finset.mem_univ g)]
        change _ = c * ((∏ h ∈ Finset.univ.erase g, x h ^ m h) * x g ^ m g)
        rw [hy, mul_pow]
        ring
      rw [this]
      exact hdiv.mul_left d
    rw [pow_succ, mul_comm (P ^ m g) P] at h1
    have h2 : P ∣ c * (∏ h ∈ Finset.univ.erase g, x h ^ m h) * y ^ m g :=
      (mul_dvd_mul_iff_right (pow_ne_zero _ hP.ne_zero)).mp h1
    rcases hP.dvd_or_dvd h2 with h3 | h3
    · rcases hP.dvd_or_dvd h3 with h4 | h4
      · have := degreeOf_le_of_dvd (v := (a, g)) h4 hc0
        rw [hcf g] at this
        omega
      · obtain ⟨h, hh, h5⟩ := (Prime.dvd_finsetProd_iff hP _).mp h4
        have hne : g ≠ h := fun e => Finset.ne_of_mem_erase hh e.symm
        obtain ⟨hxh0, hPxh⟩ := hdivx P h hP h5
        have := degreeOf_le_of_dvd (v := (a, g)) hPxh hxh0
        rw [hxne h g hne] at this
        omega
    · exact hPy (hP.dvd_of_dvd_pow h3)
  · intro P' hP' hP'Z hP'g
    obtain ⟨-, hP'x⟩ := hdivx P' g hP' (key P' hP' hP'Z hP'g)
    by_contra hna
    have hP'P : ¬ P' ∣ P := fun h' => hna (hP'.associated_of_dvd hP h').symm
    have hP'y : P' ∣ y := by
      rw [hy] at hP'x
      exact (hP'.dvd_or_dvd hP'x).resolve_left hP'P
    have := degreeOf_le_of_dvd (v := (a, g)) hP'y hy0
    omega

/-- Two edges are **linked** in group `g`: one prime factor of `Z`
involves both parameters (Lemmas 27.7 and 27.8: the criterion and the
plane augmentation). -/
def Linked (Z : MvPolynomial (E × Γ) K) (g : Γ) (a b : E) : Prop :=
  ∃ P, Prime P ∧ P ∣ Z ∧ degreeOf (a, g) P ≠ 0 ∧ degreeOf (b, g) P ≠ 0

end Network

section Specialize

variable {σ K : Type} [Field K]

/-- Degree in `w` after a substitution that is free of `w` except at `w`
itself, where it has degree at most `k`. -/
theorem degreeOf_aeval_le (f : σ → MvPolynomial σ K) (w : σ) (k : ℕ)
    (hf : ∀ v, v ≠ w → degreeOf w (f v) = 0) (hw : degreeOf w (f w) ≤ k)
    (p : MvPolynomial σ K) : degreeOf w (aeval f p) ≤ k * degreeOf w p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun mono hm => ?_)
  rw [aeval_monomial]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [algebraMap_eq, degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  have hterm : ∀ i ∈ mono.support, degreeOf w (f i ^ mono i) ≤ if i = w then k * mono w else 0 := by
    intro i _
    refine (degreeOf_pow_le _ _ _).trans ?_
    by_cases hi : i = w
    · subst hi
      simp only [↓reduceIte]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hw
    · simp only [hi, ↓reduceIte]
      rw [hf i hi, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)
  · exact Nat.zero_le _

/-- A substitution by constants on the variables of `p`. -/
theorem aeval_eq_C_of_free (f : σ → MvPolynomial σ K) (s : σ → K) (p : MvPolynomial σ K)
    (hf : ∀ v, degreeOf v p ≠ 0 → f v = C (s v)) : aeval f p = C (eval s p) := by
  have h1 : aeval f p = aeval (fun v => C (s v)) p := by
    rw [aeval_def, aeval_def]
    exact eval₂Hom_congr' rfl (fun i hi _ => hf i ((mem_vars_iff_degreeOf_ne_zero).mp hi)) rfl
  rw [h1]
  have h2 : (aeval (fun v => C (s v)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) =
      (Algebra.ofId K (MvPolynomial σ K)).comp (aeval s) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Algebra.ofId_apply, algebraMap_eq]
  rw [h2]
  simp [Algebra.ofId_apply, algebraMap_eq]

end Specialize

section BaseForm

variable {E Γ K : Type} [Field K] [Fintype Γ]

end BaseForm

section Criterion

variable {σ K : Type} [Field K] [DecidableEq σ]

/-- **The linkage criterion** (Lemma 27.7). If a specialization leaving just
`u, v` free gives `c (A + B u v)^m` with `c A B ≠ 0` and `m ≥ 1`, some
prime factor of `Z` involves both variables. -/
theorem linked_of_eval {Z : MvPolynomial σ K} {u v : σ} (huv : u ≠ v) (s : σ → K)
    {c A B : K} {m : ℕ} (hm : 0 < m) (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ x y : K,
      eval (Function.update (Function.update s u x) v y) Z = c * (A + B * x * y) ^ m) :
    ∃ P, Prime P ∧ P ∣ Z ∧ degreeOf u P ≠ 0 ∧ degreeOf v P ≠ 0 := by
  by_contra hno
  push Not at hno
  have hZ : Z ≠ 0 := by
    rintro rfl
    have := h 0 0
    simp only [map_zero, mul_zero, add_zero] at this
    exact pow_ne_zero m hA (mul_left_cancel₀ hc (by rw [← this, mul_zero]))
  -- `Z = F * G` with `F` free of `v` and `G` free of `u`.
  have split : ∀ Y, Y ∣ Z → ∃ F G : MvPolynomial σ K, Y = F * G ∧ degreeOf v F = 0 ∧
      degreeOf u G = 0 := by
    intro Y
    induction Y using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro hY; exact absurd (zero_dvd_iff.mp hY) hZ
    | h₂ x hx =>
        intro _
        exact ⟨x, 1, (mul_one x).symm, degreeOf_eq_zero_of_isUnit hx, degreeOf_one _⟩
    | h₃ a p ha hp ih =>
        intro hY
        obtain ⟨F, G, rfl, hF, hG⟩ := ih ((dvd_mul_left a p).trans hY)
        by_cases hpu : degreeOf u p = 0
        · refine ⟨F, p * G, by ring, hF, ?_⟩
          have := degreeOf_mul_le u p G
          omega
        · have hpv := hno p hp ((dvd_mul_right p _).trans hY) hpu
          refine ⟨p * F, G, by ring, ?_, hG⟩
          have := degreeOf_mul_le v p F
          omega
  obtain ⟨F, G, hFG, hF, hG⟩ := split Z dvd_rfl
  let e : K → K → σ → K := fun x y => Function.update (Function.update s u x) v y
  have hFe : ∀ x y, eval (e x y) F = eval (e x 0) F := fun x y => by
    simp only [e, eval_update_of_degreeOf_eq_zero hF]
  have hGe : ∀ x y, eval (e x y) G = eval (e 0 y) G := fun x y => by
    have hcomm : ∀ x', e x' y = Function.update (Function.update s v y) u x' :=
      fun x' => Function.update_comm huv x' y s
    rw [hcomm x, hcomm 0, eval_update_of_degreeOf_eq_zero hG, eval_update_of_degreeOf_eq_zero hG]
  have hval : ∀ x y, eval (e x 0) F * eval (e 0 y) G = c * (A + B * x * y) ^ m := by
    intro x y
    rw [← hFe x y, ← hGe x y, ← map_mul, ← hFG]
    exact h x y
  have h00 := hval 0 0
  have hx0 : ∀ x, eval (e x 0) F * eval (e 0 0) G = c * A ^ m := fun x => by
    rw [hval x 0]; ring
  have h0y : eval (e 0 0) F * eval (e 0 1) G = c * A ^ m := by
    rw [hval 0 1]; ring
  have hcA : c * A ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero m hA)
  set x1 : K := -A * B⁻¹
  have hzero : eval (e x1 0) F * eval (e 0 1) G = 0 := by
    rw [hval x1 1]
    have hBx : B * x1 = -A := by
      simp only [x1]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hB, mul_one]
    have : A + B * x1 * 1 = 0 := by
      rw [mul_one, hBx, add_neg_cancel]
    rw [this, zero_pow hm.ne', mul_zero]
  have hF1 : eval (e x1 0) F ≠ 0 := fun h0 => hcA (by rw [← hx0 x1, h0, zero_mul])
  have hG1 : eval (e 0 1) G ≠ 0 := fun h0 => hcA (by rw [← h0y, h0, mul_zero])
  exact mul_ne_zero hF1 hG1 hzero

end Criterion

section Normalization

variable {σ K : Type} [Field K]

/-- **Normalized roots are unique** (Section 27). Two polynomials with equal
`m`-th powers, `m ≥ 1`, and equal nonzero constant terms are equal, in
characteristic zero. -/
theorem eq_of_pow_eq_of_constantCoeff [CharZero K] {L L' : MvPolynomial σ K} {m : ℕ}
    (hm : 0 < m) (h : L ^ m = L' ^ m) (h0 : constantCoeff L = constantCoeff L')
    (hne : constantCoeff L ≠ 0) : L = L' := by
  have hgeom := geom_sum₂_mul L L' m
  rw [h, sub_self] at hgeom
  have hsum : constantCoeff (∑ i ∈ Finset.range m, L ^ i * L' ^ (m - 1 - i)) ≠ 0 := by
    rw [map_sum]
    simp only [map_mul, map_pow, ← h0]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (m - 1 - i) = m - 1 by have := Finset.mem_range.mp hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hne)
  have : L - L' = 0 := by
    rcases mul_eq_zero.mp hgeom with h1 | h1
    · exact absurd (by rw [h1, map_zero]) hsum
    · exact h1
  exact sub_eq_zero.mp this

/-- **Normalization** (for Theorem 27.6). If `Z(0) = 1` the factorization can be
taken with `c = 1` and every `L g (0) = 1`, without raising any degree. -/
theorem normalize_factorization {Γ : Type} [Fintype Γ] {m : Γ → ℕ} {Z : MvPolynomial σ K}
    {c : K} {L : Γ → MvPolynomial σ K} (hZ : Z = C c * ∏ g, L g ^ m g)
    (h1 : constantCoeff Z = 1) :
    ∃ L' : Γ → MvPolynomial σ K, Z = ∏ g, L' g ^ m g ∧
      ∀ g, constantCoeff (L' g) = 1 ∧ ∀ w, degreeOf w (L' g) ≤ degreeOf w (L g) := by
  classical
  let L' : Γ → MvPolynomial σ K := fun g =>
    if constantCoeff (L g) = 0 then 1 else C (constantCoeff (L g))⁻¹ * L g
  have hc : c * ∏ g, constantCoeff (L g) ^ m g = 1 := by
    rw [← h1, hZ, map_mul, constantCoeff_C, map_prod]
    simp only [map_pow]
  have hzero : ∀ g, constantCoeff (L g) = 0 → m g = 0 := by
    intro g hg
    by_contra hm
    have : ∏ g, constantCoeff (L g) ^ m g = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ g) (by rw [hg, zero_pow hm])
    rw [this, mul_zero] at hc
    exact zero_ne_one hc
  have hfac : ∀ g, L g ^ m g = C (constantCoeff (L g) ^ m g) * L' g ^ m g := by
    intro g
    by_cases hg : constantCoeff (L g) = 0
    · simp [L', hg, hzero g hg]
    · show L g ^ m g = C (constantCoeff (L g) ^ m g) *
        (if constantCoeff (L g) = 0 then 1 else C (constantCoeff (L g))⁻¹ * L g) ^ m g
      simp only [hg, ↓reduceIte]
      rw [mul_pow, ← mul_assoc, ← map_pow C, ← map_mul C, ← mul_pow, mul_inv_cancel₀ hg, one_pow,
        map_one, one_mul]
  refine ⟨L', ?_, fun g => ⟨?_, fun w => ?_⟩⟩
  · rw [hZ, Finset.prod_congr rfl fun g _ => hfac g, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← map_mul, hc, map_one, one_mul]
  · by_cases hg : constantCoeff (L g) = 0
    · simp [L', hg]
    · simp only [L', hg, ↓reduceIte, map_mul, constantCoeff_C]
      exact inv_mul_cancel₀ hg
  · by_cases hg : constantCoeff (L g) = 0
    · simp only [L', hg, ↓reduceIte, degreeOf_one]
      exact Nat.zero_le _
    · simp only [L', hg, ↓reduceIte]
      exact degreeOf_C_mul_le _ _ _

/-- The coefficient of a product with a factor free of the variables of
the monomial is the coefficient of the other factor times the constant
term. -/
theorem coeff_mul_of_free (n : σ →₀ ℕ) (p q : MvPolynomial σ K)
    (hq : ∀ v ∈ n.support, degreeOf v q = 0) :
    (p * q).coeff n = p.coeff n * constantCoeff q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [constantCoeff_eq]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    simp only at hxy
    by_cases hy : y = 0
    · subst hy
      rw [add_zero] at hxy
      subst hxy
      exact absurd rfl hne
    · obtain ⟨v, hv⟩ : ∃ v, y v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy (Finsupp.ext hall)
      have hvn : v ∈ n.support := by
        rw [Finsupp.mem_support_iff, ← hxy, Finsupp.add_apply]
        omega
      by_cases hcy : q.coeff y = 0
      · simp only at hcy ⊢
        rw [hcy, mul_zero]
      · have := monomial_le_degreeOf v (Finsupp.mem_support_iff.mpr hcy)
        rw [hq v hvn] at this
        omega
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

/-- **Coefficient of a multi-affine power** (Section 27). If `L` has degree at
most one in each variable of the squarefree monomial `e`, the coefficient
of `e^n` in `L^n` is the `n`-th power of the coefficient of `e` in `L`. -/
theorem coeff_nsmul_pow_of_multiAffine (e : σ →₀ ℕ) (he : ∀ v, e v ≤ 1) (L : MvPolynomial σ K)
    (hL : ∀ v ∈ e.support, degreeOf v L ≤ 1) (n : ℕ) :
    (L ^ n).coeff (n • e) = L.coeff e ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', succ_nsmul', coeff_mul, Finset.sum_eq_single (e, n • e), ih, pow_succ']
      · rintro ⟨x, y⟩ hxy hne
        rw [Finset.mem_antidiagonal] at hxy
        simp only at hxy
        by_cases hx : L.coeff x = 0
        · simp only at hx ⊢
          rw [hx, zero_mul]
        by_cases hy : (L ^ n).coeff y = 0
        · simp only at hy ⊢
          rw [hy, mul_zero]
        exfalso
        apply hne
        have hdx := fun v => monomial_le_degreeOf v (Finsupp.mem_support_iff.mpr hx)
        have hdy := fun v => (monomial_le_degreeOf v (Finsupp.mem_support_iff.mpr hy)).trans
          (degreeOf_pow_le v L n)
        have hpt : ∀ v, x v = e v ∧ y v = n * e v := by
          intro v
          have hsum : x v + y v = e v + n * e v := by
            have := congrArg (fun f : σ →₀ ℕ => f v) hxy
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
            exact this
          by_cases hv : e v = 0
          · rw [hv] at hsum ⊢
            omega
          · have hv1 : e v = 1 := by have := he v; omega
            have h1 := hL v (Finsupp.mem_support_iff.mpr hv)
            have h2 := hdx v
            have h3 := hdy v
            rw [hv1] at hsum ⊢
            have : n * degreeOf v L ≤ n := by
              calc n * degreeOf v L ≤ n * 1 := Nat.mul_le_mul_left _ h1
                _ = n := mul_one n
            constructor <;> nlinarith
        refine Prod.ext (Finsupp.ext fun v => (hpt v).1) (Finsupp.ext fun v => ?_)
        rw [(hpt v).2, Finsupp.smul_apply, smul_eq_mul]
      · intro h
        exact absurd (Finset.mem_antidiagonal.mpr (by simp only)) h

/-- **The coefficient read in Lemma 27.9.** In `∏ h, L h ^ m h` with
`L g` multi-affine in the squarefree monomial `e` and every other `L h`
free of its variables, the coefficient of `e^{m g}` is
`(coeff e (L g))^{m g}` times the constant terms of the other factors. -/
theorem coeff_groupMonomial {Γ : Type} [Fintype Γ] [DecidableEq Γ] (L : Γ → MvPolynomial σ K)
    (m : Γ → ℕ) (g : Γ) (e : σ →₀ ℕ) (he : ∀ v, e v ≤ 1)
    (hLg : ∀ v ∈ e.support, degreeOf v (L g) ≤ 1)
    (hfree : ∀ h, h ≠ g → ∀ v ∈ e.support, degreeOf v (L h) = 0) :
    (∏ h, L h ^ m h).coeff (m g • e) =
      (L g).coeff e ^ m g * ∏ h ∈ Finset.univ.erase g, constantCoeff (L h) ^ m h := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g), coeff_mul_of_free,
    coeff_nsmul_pow_of_multiAffine e he (L g) hLg, map_prod]
  · simp only [map_pow]
  · intro v hv
    have hv' : v ∈ e.support := Finsupp.support_smul hv
    apply Nat.le_zero.mp
    refine (degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun h hh => (degreeOf_pow_le v (L h) (m h))).trans ?_
    rw [Finset.sum_eq_zero fun h hh => by rw [hfree h (Finset.ne_of_mem_erase hh) v hv', mul_zero]]

end Normalization

end SymPlGH.Hardness.Sorted
