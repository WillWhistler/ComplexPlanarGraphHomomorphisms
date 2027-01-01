module

public import SymPlGH.Hardness.Sorted.ThreadTensor

/-!
# Block compressions and the identity of Theorem 29.2

Theorem 29.2 and Section 28. The outer sums of the
threaded gadget (fields and labels of the inner old rows, column classes,
the coordinates `u` of the terminals) are the same for `G` and for the
threaded gadget; they enter through a finite family `Ω` with weights `W`
(`compT`, `compG`). For the terminals `r₁, r₂` labelled `(l, x₁)`,
`(l, x₂)` in one block `l`:

* `compT_cross_zero`, `compT_cross_pure`: crossing order (`λ_h = λ_0 = r₁`,
  `G` separated): `T(x₁, x_t, x₂, x_b) = 0` unless `R̃((l,x₁),(l,x_b)) =
  R̃((l,x₁),(l,x_t))`, and `T = C G` at `x_t = x_b = x₁` and at
  `x_t = x_b = x₁ + 1`, `C = a^{h+1} n^h`;
* `compT_par_zero`, `compT_par_pure`: parallel order (`λ_0 = r₁`,
  `λ_h = r₂`, `G` linked), with `x_t, x_b` against `x₁, x₂`.
* `weight_ne_iff`: with `w_t = -log ρ_t`, unequal weights of the bit
  differences are unequal values of `R̃`.
* `threadedSlices_cross`, `threadedSlices_par`: a tensor with these
  properties which is a product over the axes (by the matchgate product form) gives the
  `ThreadedSlices` data of `PumpExtremes`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} {h base : ℕ}

/-! ### The compressed tensors -/

variable {Ω : Type} [Fintype Ω]

/-- The threaded tensor after the outer sums. -/
def compT (H : History κ R h base) (W : Ω → ℂ) (Lo : Ω → ℕ → ι) (clo : Ω → κ → R.J)
    (xt xb : Lab k e) : ℂ :=
  ∑ ω, W ω * threadSum H (Lo ω) (clo ω) xt xb

/-- The tensor of `G` after the same outer sums. -/
def compG (H : History κ R h base) (W : Ω → ℂ) (Lo : Ω → ℕ → ι) (clo : Ω → κ → R.J) : ℂ :=
  ∑ ω, W ω * netK R (Lo ω) (clo ω) (H.N 0)

/-- The ends of the thread: the hub of `ρ_0` is `r₀`, that of `ρ_h` is
`r_h`, with the labels `x₀`, `x_h` at every outer term. -/
structure Ends (H : History κ R h base) (Lo : Ω → ℕ → ι) (x₀ xh : Lab k e) : Prop where
  threaded : Threaded H
  lbl0 : ∀ ω, lbl (lab := lab) (Lo ω) (H.hub' 0) = x₀
  lblh : ∀ ω, lbl (lab := lab) (Lo ω) (H.hub' h) = xh

/-- The compressed threaded tensor vanishes at end labels off the support of the weighted cube
    table. -/
theorem compT_zero {H : History κ R h base} {W : Ω → ℂ} {Lo : Ω → ℕ → ι} {clo : Ω → κ → R.J}
    {x₀ xh : Lab k e} (hE : Ends H Lo x₀ xh) {xt xb : Lab k e}
    (hne : cubeT ρ xh xb ≠ cubeT ρ x₀ xt) : compT H W Lo clo xt xb = 0 := by
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [threadSum_eq_zero hE.threaded (Lo ω) (clo ω) (by rw [hE.lbl0, hE.lblh]; exact hne), mul_zero]

/-- For a pure rigid twist and a history with the given ends, the compressed threaded tensor at the
    twisted ends is the thread constant times the compressed gadget. -/
theorem compT_pure {σ : Lab k e → Lab k e} (T : Twist R σ) (hσ : ∀ i, (σ i).1 = i.1)
    (rigid : Rigid ρ σ) {H : History κ R h base} {W : Ω → ℂ} {Lo : Ω → ℕ → ι}
    {clo : Ω → κ → R.J} {x₀ xh : Lab k e} (hE : Ends H Lo x₀ xh) :
    compT H W Lo clo (σ x₀) (σ xh) =
      (a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h * compG H W Lo clo := by
  unfold compT compG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hlast : ystar σ H (Lo ω) x₀ (Fin.last h) = σ xh := by
    have := ystar_spec σ hE.threaded (Lo ω) x₀ (u := fun _ => (lab (Lo ω 0)).2) (Fin.last h)
    rw [this, Fin.val_last, lbl_fullLab_old hE.threaded.hubh, hE.lblh]
  have := threadSum_twist T hσ rigid hE.threaded (Lo ω) (clo ω) x₀
  rw [hE.lbl0, hlast] at this
  rw [this]; ring

/-! ### Weights -/

/-- The bitwise sum of two bit vectors. -/
def bxor (x y : Fin e → Bool) : Fin e → Bool := fun i => xor (x i) (y i)

/-- The weights `w_t = -log ρ_t` of Section 28. -/
def logWeight (ρ : Fin e → ℝ) : Fin e → ℝ := fun t => -Real.log (ρ t)

/-- For parameters in `(0, 1)`, the frame table is the exponential of minus the weighted Hamming
    distance. -/
theorem frameTable_eq_exp (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (x y : Fin e → Bool) :
    frameTable ρ x y = Real.exp (-(weight (logWeight ρ) (bxor x y))) := by
  first | rw [weight, neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum, frameTable] | (rw [weight]; dsimp only; rw [neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum, frameTable])
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [bxor, logWeight]
  by_cases hxy : x t = y t
  · simp [hxy]
  · have : xor (x t) (y t) = true := by cases hx : x t <;> cases hy : y t <;> simp_all
    simp only [hxy, ↓reduceIte, this, neg_mul, one_mul, neg_neg]
    exact (Real.exp_log (hρ t).1).symm
/-- For parameters in `(0, 1)`, every logarithmic weight is nonzero. -/
theorem logWeight_ne_zero (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (t : Fin e) : logWeight ρ t ≠ 0 := by
  simp only [logWeight, neg_ne_zero]
  exact Real.log_ne_zero_of_pos_of_ne_one (hρ t).1 (hρ t).2.ne


/-- **Unequal weights are unequal values of `R̃`** within a block. -/
theorem cubeT_ne_of_weight_ne (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (g : Fin k) {x y x' y' : Fin e → Bool}
    (hw : weight (logWeight ρ) (bxor x y) ≠ weight (logWeight ρ) (bxor x' y')) :
    cubeT ρ (g, x) (g, y) ≠ cubeT ρ (g, x') (g, y') := by
  simp only [cubeT, ↓reduceIte, ne_eq, Complex.ofReal_inj]
  rw [frameTable_eq_exp hρ, frameTable_eq_exp hρ]
  intro h
  exact hw (by have := Real.exp_injective h; linarith)

/-! ### The identity in both cyclic orders -/

/-- **The threading identities, crossing order** `(x, t, y, b)`, `δ = t + x`, `ε = b + x`. -/
structure CrossIdentity (w : Fin e → ℝ) (T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → ℂ) (C : ℂ) (G : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop where
  zero : ∀ x t y b, weight w (bxor t x) ≠ weight w (bxor b x) → T x t y b = 0
  pure_zero : ∀ x y, T x x y x = C * G x y
  pure_one : ∀ x y, T x (fun i => !x i) y (fun i => !x i) = C * G x y

/-- **The threading identities, parallel order** `(x, t, t', y)`, `δ = t + x`, `ε = t' + y`. -/
structure ParIdentity (w : Fin e → ℝ) (T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → ℂ) (C : ℂ) (G : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop where
  zero : ∀ x t t' y, weight w (bxor t x) ≠ weight w (bxor t' y) → T x t t' y = 0
  pure_zero : ∀ x y, T x x y y = C * G x y
  pure_one : ∀ x y, T x (fun i => !x i) (fun i => !y i) y = C * G x y

/-- Bitwise xor is commutative. -/
theorem bxor_comm (x y : Fin e → Bool) : bxor x y = bxor y x := by
  funext i; simp [bxor, Bool.xor_comm]

/-- **The threaded gadget satisfies the identity of the pump, crossing order** (Theorem 29.2,
`G` separated: both thread ends are tied to `r₁`). The outer families are
indexed by the bit labels `x, y` of `r₁, r₂` in the block `l`. -/
theorem crossIdentity (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (T : Twist R anti) (H : History κ R h base)
    (l : Fin k) (W : (Fin e → Bool) → (Fin e → Bool) → Ω → ℂ)
    (Lo : (Fin e → Bool) → (Fin e → Bool) → Ω → ℕ → ι)
    (clo : (Fin e → Bool) → (Fin e → Bool) → Ω → κ → R.J)
    (hE : ∀ x y, Ends H (Lo x y) (l, x) (l, x)) :
    CrossIdentity (logWeight ρ)
      (fun x t y b => compT H (W x y) (Lo x y) (clo x y) (l, t) (l, b))
      ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h)
      (fun x y => compG H (W x y) (Lo x y) (clo x y)) := by
  refine ⟨fun x t y b hw => ?_, fun x y => ?_, fun x y => ?_⟩
  · refine compT_zero (hE x y) ?_
    refine cubeT_ne_of_weight_ne hρ l ?_
    rw [bxor_comm x b, bxor_comm x t]; exact hw.symm
  · exact compT_pure (σ := id) (Twist.copy R) (fun _ => rfl) (rigid_id hρ) (hE x y)
  · have hp := compT_pure (σ := anti) T (fun _ => rfl) (rigid_anti hρ) (hE x y) (W := W x y)
      (clo := clo x y)
    rw [show anti ((l, x) : Lab k e) = (l, fun i => !x i) from rfl] at hp
    exact hp

/-- **The threaded gadget satisfies the identity of the pump, parallel order** (Theorem 29.2,
`G` linked: the thread ends are tied to `r₁` and `r₂`). -/
theorem parIdentity (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (T : Twist R anti) (H : History κ R h base)
    (l : Fin k) (W : (Fin e → Bool) → (Fin e → Bool) → Ω → ℂ)
    (Lo : (Fin e → Bool) → (Fin e → Bool) → Ω → ℕ → ι)
    (clo : (Fin e → Bool) → (Fin e → Bool) → Ω → κ → R.J)
    (hE : ∀ x y, Ends H (Lo x y) (l, x) (l, y)) :
    ParIdentity (logWeight ρ)
      (fun x t t' y => compT H (W x y) (Lo x y) (clo x y) (l, t) (l, t'))
      ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h)
      (fun x y => compG H (W x y) (Lo x y) (clo x y)) := by
  refine ⟨fun x t t' y hw => ?_, fun x y => ?_, fun x y => ?_⟩
  · refine compT_zero (hE x y) ?_
    refine cubeT_ne_of_weight_ne hρ l ?_
    rw [bxor_comm y t', bxor_comm x t]; exact hw.symm
  · exact compT_pure (σ := id) (Twist.copy R) (fun _ => rfl) (rigid_id hρ) (hE x y)
  · have hp := compT_pure (σ := anti) T (fun _ => rfl) (rigid_anti hρ) (hE x y) (W := W x y)
      (clo := clo x y)
    rw [show anti ((l, x) : Lab k e) = (l, fun i => !x i) from rfl,
      show anti ((l, y) : Lab k e) = (l, fun i => !y i) from rfl] at hp
    exact hp

/-! ### The axis slices -/

/-- **From the threading identities and the product over the axes to `ThreadedSlices`,
crossing order**: if `T(x,t,y,b) = ∏_i t_i(x_i,t_i,y_i,b_i)`,
the slices `H_i(d,f)(a,b) = t_i(a, a+d, b, a+f)` satisfy the hypotheses of
`PumpExtremes`, and `crossLegs (H i) = t_i`. -/
theorem threadedSlices_cross {w : Fin e → ℝ} {T : (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ} {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (hI : CrossIdentity w T C G) (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t y b, T x t y b = ∏ i, tt i (x i) (t i) (y i) (b i)) (hC : C ≠ 0)
    (hG : ∃ x y, G x y ≠ 0) :
    ThreadedSlices w (fun i d f x y => tt i x (xor x d) y (xor x f)) C G ∧
      ∀ i, crossLegs (fun d f x y => tt i x (xor x d) y (xor x f)) = tt i := by
  refine ⟨⟨fun x y δ ε hw => ?_, fun x y => ?_, fun x y => ?_, hC, hG⟩, fun i => ?_⟩
  · have := hI.zero x (fun i => xor (x i) (δ i)) y (fun i => xor (x i) (ε i)) (by
      have e1 : bxor (fun i => xor (x i) (δ i)) x = δ := by
        funext i; simp only [bxor]; cases x i <;> cases δ i <;> rfl
      have e2 : bxor (fun i => xor (x i) (ε i)) x = ε := by
        funext i; simp only [bxor]; cases x i <;> cases ε i <;> rfl
      rw [e1, e2]; exact hw)
    rw [hprod] at this
    exact this
  · have := hI.pure_zero x y
    rw [hprod] at this
    simpa using this
  · have := hI.pure_one x y
    rw [hprod] at this
    simpa using this
  · funext x t y b
    simp [crossLegs]

/-- **From the threading identities and the product over the axes to `ThreadedSlices`,
parallel order**: the slices `H_i(d,f)(a,b) = t_i(a, a+d, b+f, b)`. -/
theorem threadedSlices_par {w : Fin e → ℝ} {T : (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ} {G : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (hI : ParIdentity w T C G) (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t t' y, T x t t' y = ∏ i, tt i (x i) (t i) (t' i) (y i)) (hC : C ≠ 0)
    (hG : ∃ x y, G x y ≠ 0) :
    ThreadedSlices w (fun i d f x y => tt i x (xor x d) (xor y f) y) C G ∧
      ∀ i, parallelLegs (fun d f x y => tt i x (xor x d) (xor y f) y) = tt i := by
  refine ⟨⟨fun x y δ ε hw => ?_, fun x y => ?_, fun x y => ?_, hC, hG⟩, fun i => ?_⟩
  · have := hI.zero x (fun i => xor (x i) (δ i)) (fun i => xor (y i) (ε i)) y (by
      have e1 : bxor (fun i => xor (x i) (δ i)) x = δ := by
        funext i; simp only [bxor]; cases x i <;> cases δ i <;> rfl
      have e2 : bxor (fun i => xor (y i) (ε i)) y = ε := by
        funext i; simp only [bxor]; cases y i <;> cases ε i <;> rfl
      rw [e1, e2]; exact hw)
    rw [hprod] at this
    exact this
  · have := hI.pure_zero x y
    rw [hprod] at this
    simpa using this
  · have := hI.pure_one x y
    rw [hprod] at this
    simpa using this
  · funext x t t' y
    simp [parallelLegs]

end SymPlGH.Hardness.Sorted.Thread
