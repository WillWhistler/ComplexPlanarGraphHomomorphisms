module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The two forms of the affine class of Boolean #CSP

Theorem 2.6 describes the affine class by functions
`c · [x ∈ 𝒜] · i^{L_1(x) + ⋯ + L_k(x)}`, with `𝒜` an affine subspace of `𝔽₂ⁿ`
and each `L_t` an affine form over `𝔽₂` whose value is read as the integer
`0` or `1`. The source describes it by functions `c · [x ∈ 𝒜] · i^{Q(x)}`, with
`Q` a polynomial of degree at most two with coefficients modulo four whose
mixed coefficients are even, evaluated at the point `x` read as a vector of
integers `0`, `1`.

The two families are equal (`affineClass_forms_iff`). Already the exponents
agree: a function `𝔽₂ⁿ → ℤ/4` is a sum of affine forms read as integers if and
only if it is such a polynomial on `{0,1}ⁿ` (`exists_affineForms_iff_evenMixedQuadratic`).
One way, the value of an affine form is the square of an integer affine form
modulo four, which is a quadratic with even mixed coefficients. The other way,
the constant `1`, a coordinate `x_j` and `2 x_j x_k ≡ x_j + x_k + 3 (x_j + x_k mod 2)`
are sums of such values; a monomial of degree at most two takes on `{0,1}ⁿ` the
value of a constant, of a coordinate, or of a product of two coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Core
open scoped BigOperators

variable {n : ℕ}

instance fact_one_lt_four : Fact (1 < 4) := ⟨by norm_num⟩

/-! ### The two descriptions -/

/-- The integer exponent `L_1(x) + ⋯ + L_k(x)` of a list of affine forms over `𝔽₂`,
each value `0` or `1` read as an integer. -/
def affineFormsExponent (forms : List ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2))
    (x : Fin n → ZMod 2) : ℕ :=
  (forms.map fun form => (form x).val).sum

/-- The value `Q(x)` modulo four of a polynomial with coefficients modulo four at
the point `x ∈ 𝔽₂ⁿ` read as a vector of integers `0`, `1`. -/
def booleanEval (Q : MvPolynomial (Fin n) (ZMod 4)) (x : Fin n → ZMod 2) : ZMod 4 :=
  MvPolynomial.eval (fun j => ((x j).val : ZMod 4)) Q

/-- A polynomial of degree at most two with coefficients modulo four whose mixed
coefficients, those of `x_j x_k` with `j ≠ k`, are even. -/
def EvenMixedQuadratic (Q : MvPolynomial (Fin n) (ZMod 4)) : Prop :=
  Q.totalDegree ≤ 2 ∧
    ∀ j k : Fin n, j ≠ k → Even (Q.coeff (Finsupp.single j 1 + Finsupp.single k 1))

/-! ### Even mixed quadratics -/

theorem evenMixedQuadratic_zero : EvenMixedQuadratic (0 : MvPolynomial (Fin n) (ZMod 4)) :=
  ⟨by simp, fun _ _ _ => by simp⟩

theorem EvenMixedQuadratic.add {Q R : MvPolynomial (Fin n) (ZMod 4)}
    (hQ : EvenMixedQuadratic Q) (hR : EvenMixedQuadratic R) : EvenMixedQuadratic (Q + R) :=
  ⟨(MvPolynomial.totalDegree_add Q R).trans (max_le hQ.1 hR.1),
    fun j k hjk => (hQ.2 j k hjk).add (hR.2 j k hjk)⟩

theorem evenMixedQuadratic_sum {ι : Type*} (s : Finset ι) (Q : ι → MvPolynomial (Fin n) (ZMod 4))
    (h : ∀ i ∈ s, EvenMixedQuadratic (Q i)) : EvenMixedQuadratic (∑ i ∈ s, Q i) :=
  Finset.sum_induction _ EvenMixedQuadratic (fun _ _ => EvenMixedQuadratic.add)
    evenMixedQuadratic_zero h

private theorem single_add_single_ne_zero (j k : Fin n) :
    Finsupp.single j 1 + Finsupp.single k 1 ≠ 0 := by
  intro h
  have := congrArg (fun m : Fin n →₀ ℕ => m j) h
  simp at this

theorem evenMixedQuadratic_C (a : ZMod 4) :
    EvenMixedQuadratic (MvPolynomial.C a : MvPolynomial (Fin n) (ZMod 4)) := by
  refine ⟨by simp, fun j k _ => ?_⟩
  rw [MvPolynomial.coeff_C_of_ne_zero (single_add_single_ne_zero j k)]
  exact ⟨0, (add_zero 0).symm⟩

theorem evenMixedQuadratic_C_mul_X (a : ZMod 4) (i : Fin n) :
    EvenMixedQuadratic (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 4)) := by
  refine ⟨?_, fun j k _ => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    norm_num
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · exfalso
      have := congrArg (fun m : Fin n →₀ ℕ => m.sum fun _ e => e) h
      simp [Finsupp.sum_add_index'] at this
    · rw [mul_zero]
      exact ⟨0, (add_zero 0).symm⟩

theorem evenMixedQuadratic_C_mul_X_mul_X {a : ZMod 4} (ha : Even a) (i i' : Fin n) :
    EvenMixedQuadratic
      (MvPolynomial.C a * MvPolynomial.X i * MvPolynomial.X i' : MvPolynomial (Fin n) (ZMod 4)) := by
  refine ⟨?_, fun j k _ => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  · rw [mul_assoc, MvPolynomial.coeff_C_mul]
    exact ha.mul_right _

/-! ### Values on Boolean points -/

theorem z4OfF2_eq_val (b : ZMod 2) : z4OfF2 b = ((b.val : ℕ) : ZMod 4) := rfl

private theorem z4OfF2_pow {b : ZMod 2} {e : ℕ} (he : e ≠ 0) : z4OfF2 b ^ e = z4OfF2 b := by
  have hb : z4OfF2 b = 0 ∨ z4OfF2 b = 1 := by fin_cases b <;> decide
  rcases hb with h | h <;> rw [h]
  · exact zero_pow he
  · exact one_pow e

private theorem evenLift_mul_mul (b u v : ZMod 2) :
    evenLift (b * u * v) = evenLift b * z4OfF2 u * z4OfF2 v := by
  fin_cases b <;> fin_cases u <;> fin_cases v <;> decide

private theorem evenLift_half (r : ZMod 4) : evenLift ((r.val : ℕ) : ZMod 2) = r + r := by
  fin_cases r <;> decide

/-- The polynomial with coefficients modulo four of a Cai--Fu coefficient record:
the constant, the unary terms and the even mixed terms `2 b_{jk} x_j x_k`, `j < k`. -/
def caiFuPolynomialMv (P : CaiFuAffinePolynomial n) :
    MvPolynomial (Fin n) (ZMod 4) :=
  MvPolynomial.C P.constant +
    ((∑ j : Fin n, MvPolynomial.C (P.unary j) * MvPolynomial.X j) +
      ∑ pair ∈ affinePolynomialPairs n,
        MvPolynomial.C (evenLift (P.cross pair.1 pair.2)) * MvPolynomial.X pair.1 *
          MvPolynomial.X pair.2)

theorem evenMixedQuadratic_caiFuPolynomialMv (P : CaiFuAffinePolynomial n) :
    EvenMixedQuadratic (caiFuPolynomialMv P) := by
  refine (evenMixedQuadratic_C _).add ((evenMixedQuadratic_sum _ _ fun j _ =>
    evenMixedQuadratic_C_mul_X _ j).add (evenMixedQuadratic_sum _ _ fun pair _ =>
      evenMixedQuadratic_C_mul_X_mul_X ?_ _ _))
  exact ⟨z4OfF2 (P.cross pair.1 pair.2), by rw [evenLift, two_mul]⟩

theorem booleanEval_caiFuPolynomialMv (P : CaiFuAffinePolynomial n)
    (x : Fin n → ZMod 2) : booleanEval (caiFuPolynomialMv P) x = P.rawExponent x := by
  simp only [booleanEval, caiFuPolynomialMv, CaiFuAffinePolynomial.rawExponent,
    map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, evenLift_mul_mul,
    z4OfF2_eq_val]

/-! ### Exponents realised by affine forms -/

/-- The exponent functions `𝔽₂ⁿ → ℤ/4` that are sums of affine forms read as integers. -/
def AffineFormsRealizable (φ : (Fin n → ZMod 2) → ZMod 4) : Prop :=
  ∃ forms : List ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2),
    ∀ x, φ x = (affineFormsExponent forms x : ZMod 4)

/-- The affine form of one printed parity term. -/
def parityTermAffineMap (term : AffineParityCoefficientTerm n) :
    (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2 :=
  (affineCoefficientLinear term.coeff).toAffineMap + AffineMap.const (ZMod 2) _ term.offset

theorem parityTermAffineMap_apply (term : AffineParityCoefficientTerm n)
    (x : Fin n → ZMod 2) :
    parityTermAffineMap term x = affineCoefficientLinear term.coeff x + term.offset := rfl

/-- The parity term of one affine form. -/
def affineFormTerm (form : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) : AffineParityCoefficientTerm n where
  coeff i := form.linear (Pi.single i 1)
  offset := form 0

theorem affineFormTerm_value (form : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (x : Fin n → ZMod 2) :
    affineCoefficientLinear (affineFormTerm form).coeff x + (affineFormTerm form).offset =
      form x := by
  have hx : form x = form.linear x + form 0 := by
    have := form.map_vadd 0 x
    simpa [vadd_eq_add] using this
  rw [hx]
  congr 1
  simp only [affineCoefficientLinear, affineFormTerm, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ form.linear x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

private theorem rawExponent_eq_listSum (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent terms x =
      (terms.map fun term => z4OfF2 (affineCoefficientLinear term.coeff x + term.offset)).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem affineFormsExponent_cast (forms : List ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2))
    (x : Fin n → ZMod 2) :
    (affineFormsExponent forms x : ZMod 4) = (forms.map fun form => z4OfF2 (form x)).sum := by
  unfold affineFormsExponent
  rw [Nat.cast_list_sum, List.map_map]
  rfl

/-- The printed parity terms give the exponent of their affine forms. -/
theorem rawExponent_eq_affineFormsExponent (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent terms x =
      (affineFormsExponent (terms.map parityTermAffineMap) x : ZMod 4) := by
  rw [rawExponent_eq_listSum, affineFormsExponent_cast, List.map_map]
  rfl

/-- The affine forms give the exponent of their parity terms. -/
theorem affineFormsExponent_eq_rawExponent (forms : List ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2))
    (x : Fin n → ZMod 2) :
    (affineFormsExponent forms x : ZMod 4) =
      affineCoefficientRawExponent (forms.map affineFormTerm) x := by
  rw [rawExponent_eq_listSum, affineFormsExponent_cast, List.map_map]
  congr 1
  refine List.map_congr_left fun form _ => ?_
  simp only [Function.comp_apply, affineFormTerm_value]

theorem affineFormsRealizable_of_terms (φ : (Fin n → ZMod 2) → ZMod 4)
    (terms : List (AffineParityCoefficientTerm n)) (h : ∀ x, φ x = affineCoefficientRawExponent terms x) :
    AffineFormsRealizable φ :=
  ⟨terms.map parityTermAffineMap, fun x => by
    rw [h, rawExponent_eq_affineFormsExponent]⟩

theorem affineFormsRealizable_of_polynomial (φ : (Fin n → ZMod 2) → ZMod 4)
    (P : CaiFuAffinePolynomial n) (h : ∀ x, φ x = P.rawExponent x) : AffineFormsRealizable φ :=
  affineFormsRealizable_of_terms φ (affinePolynomialTerms P) fun x => by
    rw [h, affinePolynomialTerms_rawExponent]

theorem affineFormsRealizable_zero : AffineFormsRealizable (fun _ : Fin n → ZMod 2 => (0 : ZMod 4)) :=
  ⟨[], fun _ => by simp [affineFormsExponent]⟩

theorem AffineFormsRealizable.add {φ ψ : (Fin n → ZMod 2) → ZMod 4}
    (hφ : AffineFormsRealizable φ) (hψ : AffineFormsRealizable ψ) :
    AffineFormsRealizable (φ + ψ) := by
  obtain ⟨L, hL⟩ := hφ
  obtain ⟨M, hM⟩ := hψ
  refine ⟨L ++ M, fun x => ?_⟩
  simp only [Pi.add_apply, hL, hM, affineFormsExponent, List.map_append, List.sum_append,
    Nat.cast_add]

theorem affineFormsRealizable_sum {ι : Type*} (s : Finset ι) (φ : ι → (Fin n → ZMod 2) → ZMod 4)
    (h : ∀ i ∈ s, AffineFormsRealizable (φ i)) : AffineFormsRealizable (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ AffineFormsRealizable (fun _ _ => AffineFormsRealizable.add)
    affineFormsRealizable_zero h

/-- A constant is a sum of affine forms: copies of the form `1`. -/
theorem affineFormsRealizable_const (c : ZMod 4) :
    AffineFormsRealizable (fun _ : Fin n → ZMod 2 => c) :=
  affineFormsRealizable_of_polynomial _ ⟨c, 0, fun _ _ => 0⟩ fun x => by
    simp [CaiFuAffinePolynomial.rawExponent]

/-- A multiple of a coordinate is a sum of affine forms: copies of `x_j`. -/
theorem affineFormsRealizable_coord (c : ZMod 4) (j : Fin n) :
    AffineFormsRealizable (fun x : Fin n → ZMod 2 => c * z4OfF2 (x j)) :=
  affineFormsRealizable_of_polynomial _ ⟨0, Pi.single j c, fun _ _ => 0⟩ fun x => by
    simp [CaiFuAffinePolynomial.rawExponent, Pi.single_apply, ite_mul]

/-- An even multiple of a product of two coordinates is a sum of affine forms. -/
theorem affineFormsRealizable_cross (b : ZMod 2) {j k : Fin n} (hjk : j < k) :
    AffineFormsRealizable (fun x : Fin n → ZMod 2 => evenLift b * z4OfF2 (x j) * z4OfF2 (x k)) := by
  classical
  refine affineFormsRealizable_of_polynomial _
    ⟨0, 0, fun a a' => if a = j ∧ a' = k then b else 0⟩ fun x => ?_
  simp only [CaiFuAffinePolynomial.rawExponent, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single (j, k)]
  · simp [evenLift_mul_mul]
  · rintro ⟨a, a'⟩ _ hne
    rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hne rfl)]
    simp
  · intro h
    exact absurd (by simp [affinePolynomialPairs, hjk]) h

/-! ### A monomial of degree at most two on Boolean points -/

private theorem card_support_le_degree (m : Fin n →₀ ℕ) :
    m.support.card ≤ m.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

private theorem monomial_boolean (m : Fin n →₀ ℕ) (x : Fin n → ZMod 2) :
    (m.prod fun i e => ((x i).val : ZMod 4) ^ e) = ∏ i ∈ m.support, z4OfF2 (x i) := by
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun i hi => ?_
  exact z4OfF2_pow (Finsupp.mem_support_iff.1 hi)

/-- A monomial of degree at most two, with an even coefficient if it is mixed, is a
sum of affine forms on Boolean points. -/
private theorem affineFormsRealizable_monomial (m : Fin n →₀ ℕ) (c : ZMod 4)
    (hdeg : (m.sum fun _ e => e) ≤ 2)
    (heven : ∀ j k : Fin n, j ≠ k → m = Finsupp.single j 1 + Finsupp.single k 1 → Even c) :
    AffineFormsRealizable (booleanEval (MvPolynomial.monomial m c)) := by
  classical
  have hval : ∀ x, booleanEval (MvPolynomial.monomial m c) x = c * ∏ i ∈ m.support, z4OfF2 (x i) :=
    fun x => by rw [booleanEval, MvPolynomial.eval_monomial, monomial_boolean]
  have hcard := (card_support_le_degree m).trans hdeg
  have hsum : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rcases Nat.lt_or_ge m.support.card 2 with hlt | hge
  · rcases Nat.lt_or_ge m.support.card 1 with h0 | h1
    · have hempty : m.support = ∅ := Finset.card_eq_zero.1 (by omega)
      refine ⟨(affineFormsRealizable_const c).choose, fun x => ?_⟩
      rw [hval, hempty, Finset.prod_empty, mul_one]
      exact (affineFormsRealizable_const c).choose_spec x
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by omega : m.support.card = 1)
      obtain ⟨L, hL⟩ := affineFormsRealizable_coord c j
      refine ⟨L, fun x => ?_⟩
      rw [hval, hj, Finset.prod_singleton]
      exact hL x
  · obtain ⟨j, k, hjk, hjks⟩ := Finset.card_eq_two.1 (by omega : m.support.card = 2)
    have hj : m j ≠ 0 := Finsupp.mem_support_iff.1 (by rw [hjks]; simp)
    have hk : m k ≠ 0 := Finsupp.mem_support_iff.1 (by rw [hjks]; simp)
    have hmjk : m j + m k ≤ 2 := by
      rw [hsum, hjks, Finset.sum_pair hjk] at hdeg
      exact hdeg
    have hm : m = Finsupp.single j 1 + Finsupp.single k 1 := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [hjk]
        omega
      · by_cases hik : i = k
        · subst hik
          simp [Ne.symm hjk]
          omega
        · have : i ∉ m.support := by rw [hjks]; simp [hij, hik]
          rw [Finsupp.notMem_support_iff.1 this]
          simp [Ne.symm hij, Ne.symm hik]
    obtain ⟨r, hr⟩ := heven j k hjk hm
    have hc : c = evenLift ((r.val : ℕ) : ZMod 2) := by rw [evenLift_half, hr]
    have hprod : ∀ x : Fin n → ZMod 2,
        c * ∏ i ∈ m.support, z4OfF2 (x i) =
          evenLift ((r.val : ℕ) : ZMod 2) * z4OfF2 (x j) * z4OfF2 (x k) := fun x => by
      rw [hjks, Finset.prod_pair hjk, hc, mul_assoc]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · obtain ⟨L, hL⟩ := affineFormsRealizable_cross ((r.val : ℕ) : ZMod 2) hlt
      exact ⟨L, fun x => by rw [hval, hprod]; exact hL x⟩
    · obtain ⟨L, hL⟩ := affineFormsRealizable_cross ((r.val : ℕ) : ZMod 2) hgt
      exact ⟨L, fun x => by rw [hval, hprod, mul_right_comm]; exact hL x⟩

/-! ### The equivalence -/

/-- **The exponents of the two forms of the affine class agree.** A function
`𝔽₂ⁿ → ℤ/4` is `L_1 + ⋯ + L_k` for affine forms `L_t` over `𝔽₂` read as integers
`0`, `1` if and only if it is `Q` on `{0,1}ⁿ` for a polynomial `Q` of degree at most
two with coefficients modulo four and even mixed coefficients. -/
theorem exists_affineForms_iff_evenMixedQuadratic (φ : (Fin n → ZMod 2) → ZMod 4) :
    AffineFormsRealizable φ ↔
      ∃ Q : MvPolynomial (Fin n) (ZMod 4), EvenMixedQuadratic Q ∧ ∀ x, φ x = booleanEval Q x := by
  constructor
  · rintro ⟨forms, hforms⟩
    let P := affineCoefficientPolynomial (forms.map affineFormTerm)
    refine ⟨caiFuPolynomialMv P, evenMixedQuadratic_caiFuPolynomialMv P, fun x => ?_⟩
    rw [booleanEval_caiFuPolynomialMv, affineCoefficientPolynomial_rawExponent, hforms,
      affineFormsExponent_eq_rawExponent]
  · rintro ⟨Q, hQ, hφ⟩
    have hsum : booleanEval Q = ∑ m ∈ Q.support, booleanEval (MvPolynomial.monomial m (Q.coeff m)) := by
      funext x
      conv_lhs => rw [Q.as_sum]
      simp only [booleanEval, map_sum, Finset.sum_apply]
    have hreal : AffineFormsRealizable (booleanEval Q) := by
      rw [hsum]
      refine affineFormsRealizable_sum _ _ fun m hm => affineFormsRealizable_monomial m _ ?_ ?_
      · exact (MvPolynomial.le_totalDegree hm).trans hQ.1
      · rintro j k hjk rfl
        exact hQ.2 j k hjk
    obtain ⟨L, hL⟩ := hreal
    exact ⟨L, fun x => by rw [hφ, hL]⟩

private theorem I_pow_eq (N : ℕ) : Complex.I ^ N = Complex.I ^ ((N : ZMod 4).val) := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div N 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

open Classical in
/-- **The two forms of the affine class of Theorem 2.6.** A function
`f : 𝔽₂ⁿ → ℂ` is a scalar times `i^{L_1 + ⋯ + L_k}` on an affine subspace and zero
off it, with affine forms `L_t` over `𝔽₂` whose values are read as the integers
`0`, `1`, if and only if it is `c · [x ∈ 𝒜] · i^{Q(x)}` for an affine subspace
`𝒜` and a polynomial `Q` of degree at most two with coefficients modulo four whose
mixed coefficients are even. -/
theorem affineClass_forms_iff (f : (Fin n → ZMod 2) → ℂ) :
    (∃ (c : ℂ) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
        (forms : List ((Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)),
        ∀ x, f x = if x ∈ A then c * Complex.I ^ affineFormsExponent forms x else 0) ↔
      ∃ (c : ℂ) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
        (Q : MvPolynomial (Fin n) (ZMod 4)), EvenMixedQuadratic Q ∧
        ∀ x, f x = if x ∈ A then c * Complex.I ^ (booleanEval Q x).val else 0 := by
  constructor
  · rintro ⟨c, A, forms, hf⟩
    obtain ⟨Q, hQ, hφ⟩ := (exists_affineForms_iff_evenMixedQuadratic
      fun x => (affineFormsExponent forms x : ZMod 4)).1 ⟨forms, fun _ => rfl⟩
    refine ⟨c, A, Q, hQ, fun x => ?_⟩
    rw [hf, I_pow_eq, hφ]
  · rintro ⟨c, A, Q, hQ, hf⟩
    obtain ⟨forms, hforms⟩ := (exists_affineForms_iff_evenMixedQuadratic (booleanEval Q)).2
      ⟨Q, hQ, fun _ => rfl⟩
    refine ⟨c, A, forms, fun x => ?_⟩
    rw [hf, I_pow_eq (affineFormsExponent forms x), hforms]

end SymPlGH.Paper
