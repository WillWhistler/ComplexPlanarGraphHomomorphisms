module

public import SymPlGH.Hardness.Sorted.Polynomials
public import SymPlGH.Problem.Tied.TiedFrameDiagonalTest
public import SymPlGH.Problem.AllOnesFrameAbsorption

/-!
# The one-edge form from absorption

Lemma 27.7, one edge: removing the marked edge `a`
exposes a binary `B`; if the polynomial in the parameters of `a` is
nonzero, `B` pairs nontrivially with the Walsh kernel of `a` (a tied
product diagonal), so by absorption `B̂` is a tied product diagonal and
the pairing is `κ ∏_g (w_g(0) + w_g(1) z_{ag})^{m_g}`.

* `walshPairing`: `∑_α B̂(α, α) ∏_i z_{g_i}^{α_i}`, the contraction of `B`
  with the Walsh kernel of eigenvalues `(1, z_{g})` on the bits of `g`
  (`walshKernel_pairing`).
* `walshPairing_of_tied`: at a tied product diagonal the pairing is
  `κ ∏_i (w(g_i, 0) + w(g_i, 1) z_{g_i})`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open MvPolynomial PlanarHom.Boolean SymPlGH.IsingProbes SymPlGH.TwoSorted
open scoped BigOperators Classical Matrix

variable {d : ℕ} {G : Type} (group : Fin d → G)

/-- The contraction of a binary with the Walsh kernel whose eigenvalue on
the bits of the group `g` is `z g`. -/
def walshPairing (B : CubeMatrix d ℂ) (z : G → ℂ) : ℂ :=
  ∑ α : Cube d, binaryFourier B α α * ∏ i, (if α i then z (group i) else 1)

/-- The pairing at a tied product diagonal. -/
theorem walshPairing_of_tied {B : CubeMatrix d ℂ} {κ : ℂ} {w : G → Bool → ℂ}
    (hB : binaryFourier B = Matrix.diagonal (fun x => κ * ∏ i, w (group i) (x i))) (z : G → ℂ) :
    walshPairing group B z = κ * ∏ i, (w (group i) false + w (group i) true * z (group i)) := by
  rw [walshPairing, hB]
  simp only [Matrix.diagonal_apply_eq]
  have expand : ∀ α : Cube d, κ * (∏ i, w (group i) (α i)) * ∏ i, (if α i then z (group i) else 1) =
      κ * ∏ i, (if α i then w (group i) true * z (group i) else w (group i) false) := by
    intro α
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases α i <;> simp
  simp_rw [expand, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ
    (fun i (b : Bool) => if b then w (group i) true * z (group i) else w (group i) false)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [add_comm]

/-! ### The one-edge form from its pointwise shape -/

section Pointwise

variable {E : Type} [DecidableEq E] [Fintype G] [DecidableEq G]

/-- The number of bits in the group `g`. -/
def fiberCount (g : G) : ℕ := (Finset.univ.filter fun i => group i = g).card

/-- Keep the parameters of the edge `a` and evaluate all others at `x`. -/
def restrictAt (a : E) (x : E × G → ℂ) : MvPolynomial (E × G) ℂ →ₐ[ℂ] MvPolynomial (E × G) ℂ :=
  aeval fun v => if v.1 = a then X v else C (x v)

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- Evaluating an algebra substitution is evaluating at the evaluated substitutes. -/
theorem eval_aeval_general (φ : E × G → MvPolynomial (E × G) ℂ) (y : E × G → ℂ)
    (p : MvPolynomial (E × G) ℂ) : eval y (aeval φ p) = eval (fun v => eval y (φ v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

omit [Fintype G] [DecidableEq G] in
/-- Evaluating a polynomial restricted at a link uses the new values on that link and the old
    values elsewhere. -/
theorem eval_restrictAt (a : E) (x y : E × G → ℂ) (p : MvPolynomial (E × G) ℂ) :
    eval y (restrictAt a x p) = eval (fun v => if v.1 = a then y v else x v) p := by
  rw [restrictAt, eval_aeval_general]
  have : (fun v : E × G => eval y (if v.1 = a then X v else C (x v))) =
      (fun v => if v.1 = a then y v else x v) := funext fun v => by split_ifs <;> simp
  rw [this]

omit [Fintype G] [DecidableEq G] in
/-- Restriction at `a` replaces a variable off `a` by its value. -/
theorem restrictAt_X_of_ne (a : E) (x : E × G → ℂ) {v : E × G} (hv : v.1 ≠ a) :
    restrictAt a x (X v) = C (x v) := by
  simp [restrictAt, hv]

omit [Fintype G] [DecidableEq G] in
/-- Restriction at `a` keeps the variables on `a`. -/
theorem restrictAt_X_of_eq (a : E) (x : E × G → ℂ) {v : E × G} (hv : v.1 = a) :
    restrictAt a x (X v) = X v := by
  simp [restrictAt, hv]

omit [Fintype G] in
/-- Restriction at `a` commutes with differentiation in a variable on `a`. -/
theorem restrictAt_pderiv (a : E) (x : E × G → ℂ) (g : G) (p : MvPolynomial (E × G) ℂ) :
    restrictAt a x (pderiv (a, g) p) = pderiv (a, g) (restrictAt a x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    congr 1
    by_cases hv : v.1 = a
    · rw [restrictAt_X_of_eq a x hv, pderiv_X]
      congr 1
      by_cases hvg : v = (a, g)
      · subst hvg; simp
      · simp [hvg]
    · rw [restrictAt_X_of_ne a x hv, pderiv_X, pderiv_C]
      have hne : v ≠ (a, g) := fun h => hv (by rw [h])
      simp [hne]

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- The Leibniz rule for evaluating the derivative of a product. -/
theorem eval_pderiv_prod (v : E × G) (y : E × G → ℂ) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (E × G) ℂ) :
    eval y (pderiv v (∏ i ∈ s, f i)) =
      ∑ i ∈ s, eval y (pderiv v (f i)) * ∏ j ∈ s.erase i, eval y (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, ih, Finset.sum_insert hb, Finset.erase_insert hb, Finset.mul_sum, add_comm]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
    · rw [map_prod]; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i ≠ b := fun h => hb (h ▸ hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hib), Finset.prod_insert
        (fun h => hb (Finset.mem_of_mem_erase h))]
      ring

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- The product over `i` of the products omitting `i` is the full product to the power `n - 1`. -/
theorem prod_prod_erase {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    ∏ i, ∏ j ∈ Finset.univ.erase i, f j = (∏ j, f j) ^ (Fintype.card ι - 1) := by
  have h (i : ι) : ∏ j ∈ Finset.univ.erase i, f j = ∏ j, (if j = i then 1 else f j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [ite_true, mul_one]
    exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  simp_rw [h]
  rw [Finset.prod_comm]
  have h2 (j : ι) : ∏ i, (if j = i then 1 else f j) = f j ^ (Fintype.card ι - 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have : (Finset.univ.filter fun x => ¬ j = x) = Finset.univ.erase j := by
      ext x; simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  simp_rw [h2, Finset.prod_pow]

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- Products omitting two indices with equal values agree. -/
theorem prod_erase_eq_of_eq {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) {i i' : ι}
    (h : f i = f i') : ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ Finset.univ.erase i', f j := by
  by_cases hii : i = i'
  · rw [hii]
  refine Finset.prod_bij (fun j _ => Equiv.swap i i' j) ?_ ?_ ?_ ?_
  · intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro e
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
    exact hji e
  · intro j _ k _ e
    exact (Equiv.swap i i').injective e
  · intro k hk
    refine ⟨Equiv.swap i i' k, ?_, Equiv.swap_apply_self _ _ _⟩
    have hki : k ≠ i' := Finset.ne_of_mem_erase hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro e
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
    exact hki e
  · intro j _
    rcases eq_or_ne j i with rfl | h1
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne j i' with rfl | h2
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq E] in
/-- A product of powers by the fibre counts is the product over the bits. -/
theorem prod_pow_fiberCount {M : Type} [CommMonoid M] (f : G → M) :
    ∏ g, f g ^ fiberCount group g = ∏ i, f (group i) := by
  rw [← Finset.prod_fiberwise' Finset.univ group f]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Finset.prod_const]
  rfl

/-- **The one-edge form** (Lemma 27.7) from its pointwise shape: if at
every point the restriction of `Z` to the parameters of `a` is
`κ ∏_i (w₀(g_i) + w₁(g_i) z_{a g_i})`, then `Z` has the one-edge form. -/
theorem oneEdgeForm_of_pointwise (hd : 0 < d) (Z : MvPolynomial (E × G) ℂ) (a : E) (hZ : Z ≠ 0)
    (T : Set ℂ) (hT : T.Infinite)
    (point : ∀ x : E × G → ℂ, (∀ v, x v ∈ T) → ∃ (κ : ℂ) (w₀ w₁ : G → ℂ), restrictAt a x Z =
      C κ * ∏ i, (C (w₀ (group i)) + C (w₁ (group i)) * X (a, group i))) :
    OneEdgeForm (fiberCount group) Z a := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, eval x₀ Z ≠ 0 := by
    by_contra h
    push Not at h
    exact hZ (MvPolynomial.funext fun x => by rw [h x, map_zero])
  let σ : E × G → MvPolynomial (E × G) ℂ := fun v => if v.1 = a then C (x₀ v) else X v
  let Z₀ := aeval σ Z
  let D (g : G) := aeval σ (pderiv (a, g) Z)
  let A (g : G) := Z₀ - C (x₀ (a, g) * (fiberCount group g : ℂ)⁻¹) * D g
  let B (g : G) := C ((fiberCount group g : ℂ)⁻¹) * D g
  have free (p : MvPolynomial (E × G) ℂ) : EdgeFree a (aeval σ p) := by
    intro g
    have := degreeOf_aeval_le σ (a, g) 0 (fun v hv => by
      by_cases h : v.1 = a
      · simp [σ, h]
      · simp only [σ, h, ite_false]
        rw [degreeOf_X_of_ne (Ne.symm hv)]) (by simp [σ]) p
    omega
  have shift (y : E × G → ℂ) (p : MvPolynomial (E × G) ℂ) :
      eval y (aeval σ p) = eval (fun v => if v.1 = a then x₀ v else y v) p := by
    rw [eval_aeval_general]
    have : (fun v : E × G => eval y (σ v)) = (fun v => if v.1 = a then x₀ v else y v) :=
      funext fun v => by by_cases h : v.1 = a <;> simp [σ, h]
    rw [this]
  have Z₀ne : Z₀ ≠ 0 := by
    intro h
    apply hx₀
    have := shift x₀ Z
    rw [show aeval σ Z = Z₀ from rfl, h, map_zero] at this
    rw [show (fun v : E × G => if v.1 = a then x₀ v else x₀ v) = x₀ from funext fun v => by
      split_ifs <;> rfl] at this
    exact this.symm
  have freeC (c : ℂ) : EdgeFree a (C c : MvPolynomial (E × G) ℂ) := fun g => degreeOf_C _ _
  have freeMul {p q : MvPolynomial (E × G) ℂ} (hp : EdgeFree a p) (hq : EdgeFree a q) :
      EdgeFree a (p * q) := fun g => by
    have := degreeOf_mul_le (a, g) p q
    rw [hp g, hq g] at this
    omega
  have freeSub {p q : MvPolynomial (E × G) ℂ} (hp : EdgeFree a p) (hq : EdgeFree a q) :
      EdgeFree a (p - q) := fun g => by
    have := degreeOf_sub_le (a, g) p q
    rw [hp g, hq g] at this
    simpa using this
  refine ⟨Z₀ ^ (d - 1), 1, A, B, pow_ne_zero _ Z₀ne, ?_, freeC 1,
    fun g => freeSub (free Z) (freeMul (freeC _) (free _)),
    fun g => freeMul (freeC _) (free _), ?_⟩
  · intro g
    have := degreeOf_pow_le (a, g) Z₀ (d - 1)
    rw [free Z g, mul_zero] at this
    omega
  · apply MvPolynomial.funext_set (fun _ => T) (fun _ => hT)
    intro y hyT
    obtain ⟨κ, w₀, w₁, hy⟩ := point y fun v => hyT v (Set.mem_univ v)
    let y' : E × G → ℂ := fun v => if v.1 = a then x₀ v else y v
    let ℓ (i : Fin d) : ℂ := w₀ (group i) + w₁ (group i) * x₀ (a, group i)
    let zz (i : Fin d) : ℂ := w₀ (group i) + w₁ (group i) * y (a, group i)
    have readAt (u : E × G → ℂ) (hu : ∀ v, v.1 ≠ a → u v = y v) :
        eval u Z = κ * ∏ i, (w₀ (group i) + w₁ (group i) * u (a, group i)) := by
      have := congrArg (eval u) hy
      rw [eval_restrictAt] at this
      have hfun : (fun v : E × G => if v.1 = a then u v else y v) = u :=
        funext fun v => by by_cases h : v.1 = a <;> simp [h, hu v]
      rw [hfun] at this
      rw [this]
      simp
    have evZ : eval y Z = κ * ∏ i, zz i := readAt y fun _ _ => rfl
    have evZ₀ : eval y Z₀ = κ * ∏ i, ℓ i := by
      rw [show Z₀ = aeval σ Z from rfl, shift, readAt y' fun v hv => by simp [y', hv]]
      simp [y', ℓ]
    have evD (g : G) : eval y (D g) =
        κ * ∑ i, (if group i = g then w₁ g else 0) * ∏ j ∈ Finset.univ.erase i, ℓ j := by
      rw [show D g = aeval σ (pderiv (a, g) Z) from rfl, shift]
      have h1 := congrArg (eval y') (congrArg (pderiv (a, g)) hy)
      rw [← restrictAt_pderiv, eval_restrictAt] at h1
      have hfun : (fun v : E × G => if v.1 = a then y' v else y v) = y' :=
        funext fun v => by by_cases h : v.1 = a <;> simp [y', h]
      rw [hfun] at h1
      rw [h1, pderiv_C_mul, map_mul, eval_C, eval_pderiv_prod]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      · rw [Derivation.map_add, pderiv_C, zero_add, pderiv_C_mul, pderiv_X, map_mul, eval_C]
        by_cases hg : group i = g
        · subst hg; simp
        · have : (a, group i) ≠ (a, g) := fun h => hg (Prod.ext_iff.mp h).2
          simp [this, hg]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [y', ℓ]
    have factor (i : Fin d) : eval y (A (group i) + B (group i) * X (a, group i)) =
        κ * (∏ j ∈ Finset.univ.erase i, ℓ j) * zz i := by
      have mpos : (fiberCount group (group i) : ℂ) ≠ 0 := by
        have : 0 < fiberCount group (group i) :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        exact_mod_cast this.ne'
      have sumR : ∑ i', (if group i' = group i then w₁ (group i) else 0) *
          ∏ j ∈ Finset.univ.erase i', ℓ j =
          (fiberCount group (group i) : ℂ) * w₁ (group i) * ∏ j ∈ Finset.univ.erase i, ℓ j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' => group i' = group i)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i' => ¬ group i' = group i)
          (fun i' hi' => by simp [(Finset.mem_filter.mp hi').2]), add_zero]
        rw [Finset.sum_congr rfl fun i' hi' => by
          rw [show (if group i' = group i then w₁ (group i) else 0) = w₁ (group i) by
            simp [(Finset.mem_filter.mp hi').2], prod_erase_eq_of_eq ℓ
            (show ℓ i' = ℓ i by simp [ℓ, (Finset.mem_filter.mp hi').2])]]
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        rfl
      simp only [A, B, map_add, map_sub, map_mul, eval_C, eval_X, evZ₀, evD, sumR]
      rw [← Finset.mul_prod_erase Finset.univ ℓ (Finset.mem_univ i)]
      field_simp
      simp only [ℓ, zz]
      ring
    rw [map_mul, map_pow, evZ₀, evZ, one_mul, map_prod]
    simp_rw [map_pow]
    rw [prod_pow_fiberCount group (fun g => eval y (A g + B g * X (a, g)))]
    simp_rw [factor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_prod_erase, Fintype.card_fin, mul_pow]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

end Pointwise

end SymPlGH.Hardness.Sorted
