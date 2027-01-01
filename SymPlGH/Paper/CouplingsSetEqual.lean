module

public import SymPlGH.Paper.CouplingsSetEqualClosure
public import SymPlGH.Statement.QbarComplexEmbedding

/-!
# All couplings set equal (Lemma 34.7)

At a host that is not `#P`-hard let `Y` be an even gadget value on indices that is real, has
nonnegative entries, is positive semidefinite and has no zero row, with a nonnegative endpoint
`E` (the bijections of the Ising test). Then `Y^[τ]` lies in the closure of the words in the
entrywise powers of `Y` for every `τ`, and it is insertable for every `τ` with algebraic
coordinates; `Y^(z)` lies in that closure for every complex number `z` and is insertable for every
algebraic number `z`.

A complex matrix on indices is insertable (`Insertable`) when it is the complex reading of an
adjoinable class matrix over `Qbar`, the class-level notion of insertability of the development
(`ClassAdjoinable`); for real matrices with algebraic entries this is `ExactAdjoinable`.

Insertability:
* for `τ` with rational values in `(−1, 1)`, `Y^[τ]` is real and positive on the components, and
  it is insertable as a point of the closure of the words of the normalised entrywise powers with
  their common zero pattern (`exactAdjoinable_couplingKernel_rat`);
* for one coupling value `x` and an algebraic number `ω`, the matrix `Y^[ω δ_x]` is a product
  specialisation of `Y^[δ_x / 3]`: on the components the entries of the second are
  `t⁻¹ 2^{-e} (4/3)^α (2/3)^β`, those of the first `t⁻¹ 2^{-e} (1+ω)^α (1−ω)^β`, with the numbers
  `α`, `β` of agreeing and disagreeing bits of coupling `x` (`insertable_single`);
* for `τ` and `τ'` vanishing at complementary couplings, `Y^[τ + τ']` is a multiple of the
  entrywise product of `Y^[τ]` and `Y^[τ']`; induction over the couplings gives every algebraic
  `τ` (`insertable_couplingKernel`);
* `Y^(z)` is a product specialisation of `Y^(1/2)`, whose entries are `t⁻¹ 2^{-d}`
  (`insertable_isoKernel`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CouplingsSetEqual

open SymPlGH SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open PlanarHom.ProductCompatibility
open scoped BigOperators Matrix
open Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Insertable complex matrices on indices**: the complex reading of an adjoinable class
matrix. -/
def Insertable (L : OrdLift P) (M : Matrix (Fin L.order) (Fin L.order) ℂ) : Prop :=
  ∃ R, ClassAdjoinable L R ∧ ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b

/-! ### Product specialisations by exponents -/

theorem list_prod_exponents {I K : Type} [CommSemiring K] (A : I → K) (α β : I → ℕ) (c p r : K)
    (xs : List I) (hA : ∀ i ∈ xs, A i = c * p ^ α i * r ^ β i) :
    (xs.map A).prod = c ^ xs.length * p ^ (xs.map α).sum * r ^ (xs.map β).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons, hA i (List.mem_cons_self ..),
      ih fun j hj => hA j (List.mem_cons_of_mem _ hj)]
    simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ, pow_add]
    ring

/-- A table whose nonzero entries are `c · p^α · r^β` has product maps to a table
`c' · p'^α · r'^β` with the same exponents, when every relation `p^x r^y = p^x' r^y'` holds for
`p'` and `r'`. -/
theorem compatible_of_exponents {I K : Type} [Field K] (A B : I → K) (α β : I → ℕ)
    (c p r c' p' r' : K) (hc : c ≠ 0)
    (hA : ∀ i, A i ≠ 0 → A i = c * p ^ α i * r ^ β i)
    (hB : ∀ i, A i ≠ 0 → B i = c' * p' ^ α i * r' ^ β i)
    (inj : ∀ x y x' y' : ℕ, p ^ x * r ^ y = p ^ x' * r ^ y' → p' ^ x * r' ^ y = p' ^ x' * r' ^ y') :
    Compatible A B := by
  intro xs ys hlen hxs hys heq
  rw [list_prod_exponents A α β c p r xs fun i hi => hA i (hxs i hi),
    list_prod_exponents A α β c p r ys fun i hi => hA i (hys i hi), hlen, mul_assoc,
    mul_assoc] at heq
  have h := inj _ _ _ _ (mul_left_cancel₀ (pow_ne_zero _ hc) heq)
  rw [list_prod_exponents B α β c' p' r' xs fun i hi => hB i (hxs i hi),
    list_prod_exponents B α β c' p' r' ys fun i hi => hB i (hys i hi), hlen, mul_assoc,
    mul_assoc, h]

theorem two_three_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have h2 := congrArg (fun n => Nat.factorization n 2) h
  have h3 := congrArg (fun n => Nat.factorization n 3) h
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h2 h3
  exact ⟨h2, h3⟩

/-- `(4/3)^x (2/3)^y` determines `x` and `y`. -/
theorem four_two_thirds_inj {K : Type} [Field K] [CharZero K] (x y x' y' : ℕ)
    (h : (4 / 3 : K) ^ x * (2 / 3) ^ y = (4 / 3) ^ x' * (2 / 3) ^ y') : x = x' ∧ y = y' := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have e : ∀ x y : ℕ, (4 / 3 : K) ^ x * (2 / 3) ^ y =
      ((2 ^ (2 * x + y) : ℕ) : K) / ((3 ^ (x + y) : ℕ) : K) := by
    intro x y
    push_cast
    rw [div_pow, div_pow, pow_add, pow_add, pow_mul, div_mul_div_comm]
    norm_num
  have hn : ∀ k : ℕ, ((3 ^ k : ℕ) : K) ≠ 0 := fun k => by
    exact_mod_cast (pow_ne_zero k (by norm_num : (3 : ℕ) ≠ 0))
  rw [e, e, div_eq_div_iff (hn _) (hn _)] at h
  have h' := two_three_inj (by exact_mod_cast h : 2 ^ (2 * x + y) * 3 ^ (x' + y') =
    2 ^ (2 * x' + y') * 3 ^ (x + y))
  omega

/-- `(1/2)^x` determines `x`. -/
theorem half_pow_inj {K : Type} [Field K] [CharZero K] (x x' : ℕ)
    (h : (1 / 2 : K) ^ x * (1 : K) ^ 0 = (1 / 2) ^ x' * (1 : K) ^ 0) : x = x' := by
  simp only [pow_zero, mul_one, one_div, inv_pow] at h
  have h' : ((2 ^ x : ℕ) : K) = ((2 ^ x' : ℕ) : K) := by
    push_cast
    exact inv_injective h
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h')

/-! ### Products of conditional factors -/

theorem prod_ite_ite {e : ℕ} {K : Type} [CommMonoid K] (c₁ c₂ : Fin e → Prop) [DecidablePred c₁]
    [DecidablePred c₂] (a b : K) :
    ∏ l, (if c₁ l then (if c₂ l then a else b) else 1) =
      a ^ (Finset.univ.filter fun l => c₁ l ∧ c₂ l).card *
        b ^ (Finset.univ.filter fun l => c₁ l ∧ ¬ c₂ l).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, Finset.filter_filter, Finset.filter_filter]

/-! ### The kernels over `Qbar` -/

section Qbar

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}

/-- The sign `±1` of agreement, in `Qbar`. -/
def agreeQ (x y : ZMod 2) : Qbar := if x = y then 1 else -1

/-- `Y^[ω]` over `Qbar`, for `ω` a function of the couplings. -/
def couplingKernelQ (E : NonnegEndpoint X) (ω : ℝ → Qbar) : Matrix n n Qbar := fun u v =>
  if E.supp u v then ((E.t : Qbar))⁻¹ * ∏ l, (1 + agreeQ (E.φ u l) (E.φ v l) * ω (E.ρ u l)) / 2
  else 0

theorem couplingKernelQ_read (E : NonnegEndpoint X) (ω : ℝ → Qbar) (u v : n) :
    SymPlGH.Bridge.qbarComplexEmbedding (couplingKernelQ E ω u v) =
      couplingKernel E (fun y => SymPlGH.Bridge.qbarComplexEmbedding (ω y)) u v := by
  simp only [couplingKernelQ, couplingKernel]
  split_ifs
  · simp only [map_mul, map_inv₀, map_natCast, map_prod, map_div₀, map_add, map_one, map_ofNat]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [agreeQ, CubeChart.agree]
    split_ifs <;> simp
  · simp

/-- Only the values at the couplings matter. -/
theorem couplingKernelQ_congr (E : NonnegEndpoint X) {ω ω' : ℝ → Qbar}
    (h : ∀ u l, ω (E.ρ u l) = ω' (E.ρ u l)) : couplingKernelQ E ω = couplingKernelQ E ω' := by
  ext u v
  simp only [couplingKernelQ, h]

/-- **Entrywise products** of kernels at parameters vanishing at complementary couplings. -/
theorem couplingKernelQ_add (E : NonnegEndpoint X) (ω ω' : ℝ → Qbar)
    (h : ∀ u l, ω (E.ρ u l) = 0 ∨ ω' (E.ρ u l) = 0) :
    couplingKernelQ E (ω + ω') = ((E.t : Qbar) * 2 ^ E.e) •
      Matrix.of fun u v => couplingKernelQ E ω u v * couplingKernelQ E ω' u v := by
  ext u v
  simp only [couplingKernelQ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.add_apply]
  split_ifs with huv
  · have ht : (E.t : Qbar) ≠ 0 := by exact_mod_cast E.t_pos.ne'
    have hfac : ∀ l, (1 + agreeQ (E.φ u l) (E.φ v l) * (ω (E.ρ u l) + ω' (E.ρ u l))) / 2 =
        2 * ((1 + agreeQ (E.φ u l) (E.φ v l) * ω (E.ρ u l)) / 2 *
          ((1 + agreeQ (E.φ u l) (E.φ v l) * ω' (E.ρ u l)) / 2)) := by
      intro l
      rcases h u l with h0 | h0 <;> rw [h0] <;> ring
    rw [Finset.prod_congr rfl fun l _ => hfac l, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib]
    field_simp
  · simp

/-- The entries of `Y^[ω δ_x]` on a component: `t⁻¹ 2^{-e} (1+ω)^α (1−ω)^β`. -/
theorem couplingKernelQ_single (E : NonnegEndpoint X) (x : ℝ) (ω : Qbar) (u v : n)
    (huv : E.supp u v) :
    couplingKernelQ E (fun y => if y = x then ω else 0) u v =
      ((E.t : Qbar))⁻¹ * (1 / 2) ^ E.e *
        (1 + ω) ^ (Finset.univ.filter fun l => E.ρ u l = x ∧ E.φ u l = E.φ v l).card *
        (1 - ω) ^ (Finset.univ.filter fun l => E.ρ u l = x ∧ ¬ E.φ u l = E.φ v l).card := by
  simp only [couplingKernelQ, huv, ↓reduceIte]
  have hfac : ∀ l, (1 + agreeQ (E.φ u l) (E.φ v l) * (if E.ρ u l = x then ω else 0)) / 2 =
      1 / 2 * (if E.ρ u l = x then (if E.φ u l = E.φ v l then 1 + ω else 1 - ω) else 1) := by
    intro l
    simp only [agreeQ]
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun l _ => hfac l, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    prod_ite_ite (fun l => E.ρ u l = x) (fun l => E.φ u l = E.φ v l)]
  ring

/-- `Y^(z)` over `Qbar`. -/
def isoKernelQ (E : NonnegEndpoint X) (z : Qbar) : Matrix n n Qbar := fun u v =>
  if E.supp u v then ((E.t : Qbar))⁻¹ * ∏ l, (if E.φ u l = E.φ v l then 1 else z) else 0

theorem isoKernelQ_read (E : NonnegEndpoint X) (z : Qbar) (u v : n) :
    SymPlGH.Bridge.qbarComplexEmbedding (isoKernelQ E z u v) =
      isoKernel E (SymPlGH.Bridge.qbarComplexEmbedding z) u v := by
  simp only [isoKernelQ, isoKernel]
  split_ifs
  · simp only [map_mul, map_inv₀, map_natCast, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · simp

theorem isoKernelQ_entry (E : NonnegEndpoint X) (z : Qbar) (u v : n) (huv : E.supp u v) :
    isoKernelQ E z u v = ((E.t : Qbar))⁻¹ *
      z ^ (Finset.univ.filter fun l => ¬ E.φ u l = E.φ v l).card * (1 : Qbar) ^ 0 := by
  simp only [isoKernelQ, huv, ↓reduceIte, pow_zero, mul_one]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

end Qbar

/-! ### Rational parameters in `(−1, 1)` -/

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The real kernel `Y^[τ]` for real parameters. -/
theorem couplingKernel_ofReal (E : NonnegEndpoint X) (τ : ℝ → ℝ) (u v : Fin L.order) :
    couplingKernel E (fun y => (τ y : ℂ)) u v =
      ((endChart E).kern (fun u l => τ (E.ρ u l)) u v : ℂ) :=
  kernC_ofReal (endChart E) (fun u l => τ (E.ρ u l)) u v

/-- **`Y^[τ]` is insertable for rational `τ` with values in `(−1, 1)` at the couplings**: it is
real, positive on the components, has rational entries, and is a point of the closure of the words
of the normalised entrywise powers, which share its zero pattern. -/
theorem exactAdjoinable_couplingKernel_rat (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (τ : ℝ → ℚ)
    (hτ : ∀ u l, -1 < (τ (E.ρ u l) : ℝ) ∧ (τ (E.ρ u l) : ℝ) < 1) :
    ExactAdjoinable L ((endChart E).kern (fun u l => (τ (E.ρ u l) : ℝ))) := by
  set K := endChart E
  set I := endIsingOn E
  set c := E.c
  have hc : 0 < c := E.c_pos
  set u₀ : Fin L.order := ⟨0, L.order_pos⟩ with hu₀
  obtain ⟨g, a, hclos⟩ := exists_couplingKernel_mem_closure nh hX nn E
  have eT0 := exactAdjoinable_normalized hX nn E
  have epow : ∀ m : ℕ, ExactAdjoinable L (fun a b => (c⁻¹ * X a b) ^ (m + 1)) := by
    intro m
    induction m with
    | zero => simpa using eT0
    | succ m ih =>
      exact exactAdjoinable_of_eq (ih.had eT0) fun a b => by ring
  have nnpow (m : ℕ) (a b : Fin L.order) : 0 ≤ (c⁻¹ * X a b) ^ (m + 1) :=
    pow_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (nn a b)) _
  have pospow (m : ℕ) (a : Fin L.order) : 0 < ∑ b, (c⁻¹ * X a b) ^ (m + 1) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ => nnpow m a b) (Finset.mem_univ a))
    rw [E.diag, inv_mul_cancel₀ hc.ne', one_pow]
    exact one_pos
  have hsum (m : ℕ) (a : Fin L.order) :
      ∑ b, (c⁻¹ * X a b) ^ (m + 1) = c⁻¹ ^ (m + 1) * ∑ b, X a b ^ (m + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_pow _ _ _
  have hpos : ∀ a, 0 < X a a := fun a => by rw [E.diag]; exact E.c_pos
  have rows : ∀ m : ℕ, ∀ u, ∑ v, X u v ^ (m + 1) = ∑ v, X u₀ v ^ (m + 1) := fun m u =>
    classActual_rowMoments_eq nh hX nn hpos (m + 1) (Nat.succ_pos m) u u₀
  let Bs : Fin (g + 1) → Matrix (Fin L.order) (Fin L.order) ℝ :=
    fun k => IsingOn.powerMatrix X u₀ (a k)
  have eB : ∀ k, ExactAdjoinable L (Bs k) := by
    intro k
    refine exactAdjoinable_of_eq (exactAdjoinable_rowNormalize (epow (a k)) u₀) fun u v => ?_
    simp only [Bs, IsingOn.powerMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [hsum, mul_pow]
    have hσ : (∑ v, X u₀ v ^ (a k + 1)) ≠ 0 := by
      have := pospow (a k) u₀
      rw [hsum] at this
      exact fun h0 => by rw [h0, mul_zero] at this; exact lt_irrefl _ this
    field_simp
  have hkern : ∀ k, Bs k = K.kern (fun u l => stackRatio (I.ρ u l) (a k + 1)) := fun k =>
    I.powerMatrix_eq_kern u₀ (a k) (rows (a k))
  have hTk : ∀ k u l, 0 < stackRatio (I.ρ u l) (a k + 1) ∧ stackRatio (I.ρ u l) (a k + 1) < 1 :=
    fun k u l => stackRatio_mem (I.ρ_pos u l) (I.ρ_lt_one u l) (a k)
  have hTconst : ∀ k, K.ClassConst (fun u l => stackRatio (I.ρ u l) (a k + 1)) := by
    intro k u w huw
    show (fun l => stackRatio (I.ρ u l) (a k + 1)) = fun l => stackRatio (I.ρ w l) (a k + 1)
    rw [I.ρ_const u w huw]
  have hwords : ∀ i w, ∃ T : Fin L.order → Fin E.e → ℝ, K.ClassConst T ∧
      (∀ u l, 0 < T u l ∧ T u l < 1) ∧ wordProductReal Bs (i :: w) = K.kern T := by
    intro i w
    induction w generalizing i with
    | nil =>
      exact ⟨_, hTconst i, hTk i, by rw [wordProductReal, wordProductReal, Matrix.mul_one, hkern]⟩
    | cons j w ih =>
      obtain ⟨T, hT, hT01, hw⟩ := ih j
      refine ⟨_ * T, (hTconst i).mul K hT, fun u l => ?_, ?_⟩
      · obtain ⟨h0, h1⟩ := hTk i u l
        obtain ⟨h0', h1'⟩ := hT01 u l
        exact ⟨mul_pos h0 h0', by
          show stackRatio (I.ρ u l) (a i + 1) * T u l < 1
          nlinarith⟩
      · rw [wordProductReal, hw, hkern, K.kern_mul _ _ hT]
  let M : Matrix (Fin L.order) (Fin L.order) ℝ := K.kern (fun u l => (τ (E.ρ u l) : ℝ))
  have hfacpos : ∀ u v l, 0 < (1 + CubeChart.agree (K.φ u l) (K.φ v l) * (τ (E.ρ u l) : ℝ)) / 2 := by
    intro u v l
    have := hτ u l
    unfold CubeChart.agree
    split_ifs <;> linarith
  have hMrat : ∀ u v, ∃ qv : ℚ, (qv : ℝ) = M u v := by
    intro u v
    refine ⟨if K.F u v then (K.h : ℚ)⁻¹ *
      ∏ l, (1 + (if K.φ u l = K.φ v l then 1 else -1) * τ (E.ρ u l)) / 2 else 0, ?_⟩
    simp only [M, CubeChart.kern, CubeChart.agree]
    split_ifs
    · push_cast
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> push_cast <;> ring
    · simp
  have hMalg : ∀ u v, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = M u v := by
    intro u v
    obtain ⟨qv, hqv⟩ := hMrat u v
    exact ⟨(qv : Qbar), by rw [map_ratCast, ← hqv, Complex.ofReal_ratCast]⟩
  have hMS : RealAdjoinable L M := by
    refine RealAdjoinable.stack Bs (fun k => (eB k).real_adjoinable)
      (fun k => (exactAdjoinable_iff.mp (eB k)).2) (fun u v => K.F u v) ?_ ?_ ?_ ?_ ?_
    · intro i w u v
      obtain ⟨T, -, hT01, hw⟩ := hwords i w
      rw [hw]
      exact kern_ne_zero_iff K hT01 u v
    · intro u v huv
      simp only [M, CubeChart.kern, huv, ↓reduceIte]
    · intro u v huv
      simp only [M, CubeChart.kern, huv, ↓reduceIte]
      exact mul_pos (inv_pos.mpr (by exact_mod_cast K.h_pos))
        (Finset.prod_pos fun l _ => hfacpos u v l)
    · exact hMalg
    · have hmem := hclos (fun y => ((τ y : ℝ) : ℂ))
      have e : (fun p : Fin L.order × Fin L.order =>
          couplingKernel E (fun y => ((τ y : ℝ) : ℂ)) p.1 p.2) =
          fun p => (M p.1 p.2 : ℂ) := by
        funext p
        exact couplingKernel_ofReal E (fun y => (τ y : ℝ)) p.1 p.2
      rw [e] at hmem
      refine SymPlGH.polynomialClosure_mono ?_ hmem
      rintro _ ⟨m, rfl⟩
      obtain ⟨i, w, hiw⟩ := ofFn_pow_mem_words Bs m
      exact ⟨_, ⟨i, w, hiw⟩, by funext p; rfl⟩
  obtain ⟨R, hR, read⟩ := hMS.exists_exact hMalg
  exact ⟨R, hR, read⟩

/-! ### Insertability -/

/-- An exact adjoinable real matrix is insertable. -/
theorem ExactAdjoinable.insertable {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : ExactAdjoinable L M) : Insertable L (fun a b => (M a b : ℂ)) := h

/-- The real kernel at rational parameters, read in `Qbar`. -/
theorem couplingKernelQ_rat_read (E : NonnegEndpoint X) (τ : ℝ → ℚ) (u v : Fin L.order) :
    SymPlGH.Bridge.qbarComplexEmbedding (couplingKernelQ E (fun y => ((τ y : ℚ) : Qbar)) u v) =
      ((endChart E).kern (fun u l => (τ (E.ρ u l) : ℝ)) u v : ℂ) := by
  rw [couplingKernelQ_read]
  have e : (fun y => SymPlGH.Bridge.qbarComplexEmbedding ((τ y : ℚ) : Qbar)) =
      fun y => (((τ y : ℚ) : ℝ) : ℂ) := by
    funext y
    simp
  rw [e]
  exact couplingKernel_ofReal E (fun y => (τ y : ℝ)) u v

/-- At rational parameters in `(−1, 1)` the kernel over `Qbar` is adjoinable. -/
theorem classAdjoinable_couplingKernelQ_rat (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (τ : ℝ → ℚ)
    (hτ : ∀ u l, -1 < (τ (E.ρ u l) : ℝ) ∧ (τ (E.ρ u l) : ℝ) < 1) :
    ClassAdjoinable L (couplingKernelQ E (fun y => ((τ y : ℚ) : Qbar))) := by
  obtain ⟨R, hR, read⟩ := exactAdjoinable_couplingKernel_rat nh hX nn E τ hτ
  have e : R = couplingKernelQ E (fun y => ((τ y : ℚ) : Qbar)) := by
    ext u v
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [read, couplingKernelQ_rat_read]
  rw [← e]
  exact hR

/-- **One coupling at an algebraic value**: `Y^[ω δ_x]` is adjoinable, as a product
specialisation of `Y^[δ_x / 3]`. -/
theorem insertable_single (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (x : ℝ) (ω : Qbar) :
    ClassAdjoinable L (couplingKernelQ E (fun y => if y = x then ω else 0)) := by
  let τ₀ : ℝ → ℚ := fun y => if y = x then 1 / 3 else 0
  have hτ₀ : ∀ u l, -1 < (τ₀ (E.ρ u l) : ℝ) ∧ (τ₀ (E.ρ u l) : ℝ) < 1 := by
    intro u l
    simp only [τ₀]
    split_ifs <;> norm_num
  have hA := classAdjoinable_couplingKernelQ_rat nh hX nn E τ₀ hτ₀
  have eA : couplingKernelQ E (fun y => ((τ₀ y : ℚ) : Qbar)) =
      couplingKernelQ E (fun y => if y = x then (1 / 3 : Qbar) else 0) := by
    congr 1
    funext y
    simp only [τ₀]
    split_ifs <;> simp
  rw [eA] at hA
  have ht : (E.t : Qbar) ≠ 0 := by exact_mod_cast E.t_pos.ne'
  have hc : ((E.t : Qbar))⁻¹ * (1 / 2) ^ E.e ≠ 0 :=
    mul_ne_zero (inv_ne_zero ht) (pow_ne_zero _ (by norm_num))
  have hsupp : ∀ u v, couplingKernelQ E (fun y => if y = x then (1 / 3 : Qbar) else 0) u v ≠ 0 →
      E.supp u v := by
    intro u v h
    by_contra hn
    exact h (by simp [couplingKernelQ, hn])
  refine .compatible hA (fun u v h => ?_) ?_
  · by_cases huv : E.supp u v
    · exfalso
      rw [couplingKernelQ_single E x _ u v huv] at h
      exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num)) h
    · simp [couplingKernelQ, huv]
  · refine compatible_of_exponents _ _
      (fun p : Fin L.order × Fin L.order =>
        (Finset.univ.filter fun l => E.ρ p.1 l = x ∧ E.φ p.1 l = E.φ p.2 l).card)
      (fun p => (Finset.univ.filter fun l => E.ρ p.1 l = x ∧ ¬ E.φ p.1 l = E.φ p.2 l).card)
      (((E.t : Qbar))⁻¹ * (1 / 2) ^ E.e) (4 / 3) (2 / 3) (((E.t : Qbar))⁻¹ * (1 / 2) ^ E.e)
      (1 + ω) (1 - ω) hc (fun p h => ?_) (fun p h => ?_) (fun x y x' y' h => ?_)
    · rw [couplingKernelQ_single E x _ p.1 p.2 (hsupp _ _ h)]
      norm_num
    · rw [couplingKernelQ_single E x _ p.1 p.2 (hsupp _ _ h)]
    · obtain ⟨rfl, rfl⟩ := four_two_thirds_inj (K := Qbar) x y x' y' h
      rfl

/-- **`Y^[τ]` is insertable for every `τ` with algebraic values at the couplings**, over `Qbar`:
by induction over a finite set of couplings, from one coupling at a time. -/
theorem classAdjoinable_couplingKernelQ (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (ω : ℝ → Qbar) :
    ClassAdjoinable L (couplingKernelQ E ω) := by
  have step : ∀ S : Finset ℝ, ClassAdjoinable L (couplingKernelQ E fun y => if y ∈ S then ω y else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h := insertable_single nh hX nn E 0 0
      convert h using 2
      funext y
      simp
    | @insert x S hx ih =>
      have hsplit : (fun y => if y ∈ insert x S then ω y else 0) =
          (fun y => if y ∈ S then ω y else 0) + (fun y => if y = x then ω x else 0) := by
        funext y
        simp only [Finset.mem_insert, Pi.add_apply]
        by_cases hyx : y = x
        · subst hyx
          simp [hx]
        · simp [hyx]
      rw [hsplit, couplingKernelQ_add]
      · exact ((ih.parallel (insertable_single nh hX nn E x (ω x))).smul _)
      · intro u l
        by_cases hyx : E.ρ u l = x
        · left
          rw [hyx]
          simp [hx]
        · right
          simp [hyx]
  have h := step (Finset.univ.image fun p : Fin L.order × Fin E.e => E.ρ p.1 p.2)
  rwa [couplingKernelQ_congr E (ω := ω) (ω' := fun y => if y ∈ Finset.univ.image
      (fun p : Fin L.order × Fin E.e => E.ρ p.1 p.2) then ω y else 0) (fun u l => by
    simp only [show E.ρ u l ∈ Finset.univ.image (fun p : Fin L.order × Fin E.e => E.ρ p.1 p.2) from
      Finset.mem_image.mpr ⟨(u, l), Finset.mem_univ _, rfl⟩, ↓reduceIte])]

/-- **`Y^[τ]` is insertable for every `τ` with algebraic coordinates** (Lemma 34.7). -/
theorem insertable_couplingKernel (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (τ : ℝ → ℂ)
    (hτ : ∀ u l, IsAlgebraic ℚ (τ (E.ρ u l))) : Insertable L (couplingKernel E τ) := by
  have pre : ∀ y, ∃ γ : Qbar, IsAlgebraic ℚ (τ y) → SymPlGH.Bridge.qbarComplexEmbedding γ = τ y := by
    intro y
    by_cases h : IsAlgebraic ℚ (τ y)
    · obtain ⟨γ, hγ⟩ := SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ _ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ω hω using pre
  refine ⟨couplingKernelQ E ω, classAdjoinable_couplingKernelQ nh hX nn E ω, fun u v => ?_⟩
  rw [couplingKernelQ_read]
  simp only [couplingKernel]
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hω _ (hτ u l)]
  · rfl

/-- **`Y^(z)` is insertable for every algebraic number `z`** (Lemma 34.7), as a product
specialisation of `Y^(1/2)`. -/
theorem insertable_isoKernel (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    Insertable L (isoKernel E z) := by
  obtain ⟨ζ, hζ⟩ := SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ _ hz
  obtain ⟨R₀, hR₀, read₀⟩ := exactAdjoinable_endIso nh hX nn E (1 / 2) (by norm_num)
  have e₀ : R₀ = isoKernelQ E (1 / 2) := by
    ext u v
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [read₀, isoKernelQ_read]
    simp only [endIso, isoKernel]
    split_ifs
    · push_cast
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> simp [map_ofNat]
    · simp
  rw [e₀] at hR₀
  have ht : (E.t : Qbar) ≠ 0 := by exact_mod_cast E.t_pos.ne'
  have hsupp : ∀ u v, isoKernelQ E (1 / 2) u v ≠ 0 → E.supp u v := by
    intro u v h
    by_contra hn
    exact h (by simp [isoKernelQ, hn])
  refine ⟨isoKernelQ E ζ, .compatible hR₀ (fun u v h => ?_) ?_, fun u v => by
    rw [isoKernelQ_read, hζ]⟩
  · by_cases huv : E.supp u v
    · exfalso
      rw [isoKernelQ_entry E _ u v huv] at h
      simp [ht] at h
    · simp [isoKernelQ, huv]
  · refine compatible_of_exponents _ _
      (fun p : Fin L.order × Fin L.order => (Finset.univ.filter fun l => ¬ E.φ p.1 l = E.φ p.2 l).card)
      (fun _ => 0) ((E.t : Qbar))⁻¹ (1 / 2) 1 ((E.t : Qbar))⁻¹ ζ 1 (inv_ne_zero ht)
      (fun p h => isoKernelQ_entry E _ p.1 p.2 (hsupp _ _ h))
      (fun p h => isoKernelQ_entry E _ p.1 p.2 (hsupp _ _ h)) ?_
    intro x y x' y' h
    simp only [one_pow, mul_one] at h ⊢
    have := half_pow_inj (K := Qbar) x x' (by simpa using h)
    rw [this]

/-- **All couplings set equal** (Lemma 34.7). If the problem is not `#P`-hard, let `Y` be an even
gadget value on indices that is real and has nonnegative entries, and `E` a nonnegative endpoint
of `Y`: the bijections of the Ising test, which gives one for every such `Y` that is positive
semidefinite and has no zero row (`nonnegEndpoint_of_classActual`). Then

* `Y^[τ]` lies in the closure of the words in the entrywise powers of `Y` for every `τ` (a complex
  number for each coupling), and it is insertable for every `τ` with algebraic coordinates;
* `Y^(z)` lies in that closure for every complex number `z`, and it is insertable for every
  algebraic number `z`. -/
theorem couplingsSetEqual (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) :
    (∀ τ : ℝ → ℂ, (fun p : Fin L.order × Fin L.order => couplingKernel E τ p.1 p.2) ∈
      polynomialClosure (entrywiseWords X)) ∧
    (∀ τ : ℝ → ℂ, (∀ u l, IsAlgebraic ℚ (τ (E.ρ u l))) → Insertable L (couplingKernel E τ)) ∧
    (∀ z : ℂ, (fun p : Fin L.order × Fin L.order => isoKernel E z p.1 p.2) ∈
      polynomialClosure (entrywiseWords X)) ∧
    (∀ z : ℂ, IsAlgebraic ℚ z → Insertable L (isoKernel E z)) :=
  ⟨couplingKernel_mem_closure nh hX nn E, insertable_couplingKernel nh hX nn E,
    isoKernel_mem_closure nh hX nn E, insertable_isoKernel nh hX nn E⟩

end SymPlGH.Paper.CouplingsSetEqual
