module

public import SymPlGH.Paper.Section14StepsNumberedMultiplicities

/-!
# The closure of a map round the left (Lemma 14.49, (14.closure))

Let `N` be an algebra of numberings (`NumAlg`) with its simple summands given by matrix units (`Wedderburn`), and
let a string `S` be passed by the list wire, `P : N ⊗ S → S ⊗ N`, unitary onto `S ⊗ N`, respecting the product
(`MulP`), with its right action of `N` on `N ⊗ S` the passage followed by the right multiplication, and carrying the
cup of `S` across (`CupP`). For a map `Ψ` of `N ⊗ S` that commutes with both actions, its closure round the left,
by the cup and the pairing of `S`, is the partial trace over `S` of `P Ψ P^{-1}` (`clL`). Then (`closure_left`):

* `cl(Ψ)` is the multiplication by an element `z` of the centre of `N`;
* on the simple summand `ω`, of size `δ_ω`, `z` is the scalar `δ_ω^{-2} tr(Ψ on (N ⊗ S) · 1_ω)`, the trace of `Ψ`
  composed with the right action of `1_ω`, the projection onto `(N ⊗ S) · 1_ω` (14.closure).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsLoopsClosure

open Matrix SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsNumberedMultiplicities
  SymPlGH.Paper.StepsNumberedStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K) {S : Type} [Fintype S] [DecidableEq S]

/-- The passage of `w ⊗ e_b` through `S`, its component at `e_a`: `P(w ⊗ e_b) = ∑_a e_a ⊗ q_{ab}(w)`. -/
def passQv (P : Matrix (S × K) (K × S) ℂ) (a b : S) (w : K → ℂ) : K → ℂ := fun t => ∑ h, P (a, t) (h, b) * w h

/-- **The passage respects the product**: `P(x y ⊗ e_y) = ∑ (x passes) (y passes)`. -/
def MulP (P : Matrix (S × K) (K × S) ℂ) : Prop :=
  ∀ y' v x y'' y, ∑ t, P (y', v) (t, y) * A.m t (x, y'') =
    ∑ y₁, ∑ s', ∑ t, P (y₁, s') (y'', y) * P (y', t) (x, y₁) * A.m v (t, s')

/-- **The passage carries the cup of `S` across**, in both orders. -/
def CupP (P : Matrix (S × K) (K × S) ℂ) : Prop :=
  (∀ t b y₁ y₂, ∑ y, ∑ h, P (y₁, t) (h, y) * P (y₂, h) (b, y) = if y₁ = y₂ then A.O t b else 0) ∧
  (∀ t b y₁ y₂, ∑ y, ∑ h, P (y, t) (h, y₁) * P (y, h) (b, y₂) = if y₁ = y₂ then A.O t b else 0)

/-- **The closure of `Ψ` round the left**: the partial trace over `S` of `P Ψ P^{-1}`. -/
def clL (P : Matrix (S × K) (K × S) ℂ) (Ψ : Matrix (K × S) (K × S) ℂ) : Matrix K K ℂ :=
  ptrS (P * Ψ * Pᴴ)

/-- The left action of `N` carried to `S ⊗ N`: the blocks `lm(q_{ab}(w))`. -/
def Lq (P : Matrix (S × K) (K × S) ℂ) (w : K → ℂ) : Matrix (S × K) (S × K) ℂ :=
  Matrix.of fun p q => leftMulM A.m (passQv P p.1 q.1 w) p.2 q.2

/-- A block of a map of `S ⊗ N`. -/
def blkS (M : Matrix (S × K) (S × K) ℂ) (a b : S) : Matrix K K ℂ := Matrix.of fun p q => M (a, p) (b, q)

variable {A}

theorem lact_pass {P : Matrix (S × K) (K × S) ℂ} (mul : MulP A P) (w : K → ℂ) :
    P * A.lact w = Lq A P w * P := by
  ext ⟨y', v⟩ ⟨x', y⟩
  simp only [NumAlg.lact, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    leftMulM, Lq, passQv, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  calc _ = ∑ a, w a * ∑ t, P (y', v) (t, y) * A.m t (a, x') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, w a * ∑ y₁, ∑ s', ∑ t, P (y₁, s') (x', y) * P (y', t) (a, y₁) * A.m v (t, s') := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul y' v a x' y]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
        ring


variable {P : Matrix (S × K) (K × S) ℂ}

theorem qv_inNum (proj : ((1 : Matrix S S ℂ) ⊗ₖ A.O) * P = P) (a b : S) (w : K → ℂ) :
    A.InNum (passQv P a b w) := by
  funext t'
  have e : ∀ h, ∑ t, A.O t' t * P (a, t) (h, b) = P (a, t') (h, b) := fun h => by
    have := congrFun (congrFun proj (a, t')) (h, b)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a
      (fun s _ hs => Finset.sum_eq_zero fun j _ => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hs])
      (by simp)] at this
    simpa [kroneckerMap_apply, Matrix.one_apply] using this
  simp only [NumAlg.InNum, Matrix.mulVec, dotProduct, passQv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← e h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The cup relations on vectors of `N`. -/
theorem cup_qv (hcup : CupP A P) {w : K → ℂ} (hw : A.InNum w) (y₁ y₂ : S) :
    ∑ y, passQv P y₁ y (passQv P y₂ y w) = (if y₁ = y₂ then w else 0) ∧
      ∑ y, passQv P y y₁ (passQv P y y₂ w) = (if y₁ = y₂ then w else 0) := by
  have hw' := fun b => congrFun hw b
  simp only [NumAlg.InNum, Matrix.mulVec, dotProduct] at hw'
  constructor
  · funext t
    rw [Finset.sum_apply]
    simp only [passQv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, P (y₁, t) (h, y) * (P (y₂, h) (b, y) * w b) =
        ∑ b, (∑ h, P (y₁, t) (h, y) * P (y₂, h) (b, y)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.1]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]
  · funext t
    rw [Finset.sum_apply]
    simp only [passQv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, P (y, t) (h, y₁) * (P (y, h) (b, y₂) * w b) =
        ∑ b, (∑ h, P (y, t) (h, y₁) * P (y, h) (b, y₂)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.2]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]

theorem Lq_O (w : K → ℂ) : Lq A P w * ((1 : Matrix S S ℂ) ⊗ₖ A.O) = Lq A P w := by
  ext ⟨a, v⟩ ⟨b, s'⟩
  have e := congrFun (congrFun (A.leftMulM_O (passQv P a b w)) v) s'
  simp only [Matrix.mul_apply] at e
  simp only [Lq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simpa [Finset.sum_ite_eq] using e

theorem O_lact_left (w : K → ℂ) : (A.O ⊗ₖ (1 : Matrix S S ℂ)) * A.lact w = A.lact w := by
  rw [NumAlg.lact, ← Matrix.mul_kronecker_mul, A.O_leftMulM, Matrix.one_mul]

/-- **`P Ψ P^{-1}` commutes with the left action carried to `S ⊗ N`.** -/
theorem Lq_comm (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix S S ℂ)) (coiso : P * Pᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O)
    (mul : MulP A P) {Ψ : Matrix (K × S) (K × S) ℂ} (hΨ : A.Commutes P P Ψ) {w : K → ℂ} (hw : A.InNum w) :
    Lq A P w * (P * Ψ * Pᴴ) = P * Ψ * Pᴴ * Lq A P w := by
  have h1 := lact_pass mul w
  have h4 : A.lact (Y := S) w * Pᴴ = Pᴴ * Lq A P w := by
    calc A.lact (Y := S) w * Pᴴ = (A.O ⊗ₖ (1 : Matrix S S ℂ)) * A.lact (Y := S) w * Pᴴ := by rw [O_lact_left]
      _ = Pᴴ * (P * A.lact (Y := S) w) * Pᴴ := by rw [← iso]; simp only [Matrix.mul_assoc]
      _ = Pᴴ * Lq A P w * (P * Pᴴ) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = Pᴴ * Lq A P w := by rw [coiso, Matrix.mul_assoc, Lq_O]
  have hl : Ψ * A.lact (Y := S) w = A.lact (Y := S) w * Ψ := (hΨ.2 w hw).1
  calc Lq A P w * (P * Ψ * Pᴴ) = (Lq A P w * P) * Ψ * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = P * (A.lact (Y := S) w * Ψ) * Pᴴ := by rw [← h1]; simp only [Matrix.mul_assoc]
    _ = P * Ψ * (A.lact (Y := S) w * Pᴴ) := by rw [← hl]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]; simp only [Matrix.mul_assoc]

/-- **`P Ψ P^{-1}` commutes with the right multiplications on `S ⊗ N`.** -/
theorem rm_comm (coiso : P * Pᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O)
    (hρ : ∀ w, A.InNum w → A.ract P w = rhoPass A P w) {Ψ : Matrix (K × S) (K × S) ℂ}
    (hΨ : A.Commutes P P Ψ) {w : K → ℂ} (hw : A.InNum w) :
    ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * (P * Ψ * Pᴴ) = P * Ψ * Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) := by
  have r1 : ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * (P * Pᴴ) = (1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w := by
    rw [coiso, ← Matrix.mul_kronecker_mul, A.rightMulM_O, Matrix.one_mul]
  have r2 : P * Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) = (1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w := by
    rw [coiso, ← Matrix.mul_kronecker_mul, A.O_rightMulM, Matrix.one_mul]
  have hr := (hΨ.2 w hw).2
  rw [hρ w hw] at hr
  unfold rhoPass at hr
  calc ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * (P * Ψ * Pᴴ)
      = (P * Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w)) * (P * Ψ * Pᴴ) := by rw [r2]
    _ = P * ((Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * P) * Ψ) * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = P * (Ψ * (Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * P)) * Pᴴ := by rw [← hr]
    _ = P * Ψ * Pᴴ * (((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * (P * Pᴴ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [r1]

theorem blkS_mul (M N : Matrix (S × K) (S × K) ℂ) (a b : S) :
    blkS (M * N) a b = ∑ c, blkS M a c * blkS N c b := by
  ext k k'
  simp only [blkS, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem ptrS_eq_sum (M : Matrix (S × K) (S × K) ℂ) : ptrS M = ∑ a, blkS M a a := by
  ext k k'
  simp [ptrS, blkS, Matrix.sum_apply]

theorem lm_ite (p : Prop) [Decidable p] (w : K → ℂ) :
    leftMulM A.m (if p then w else 0) = if p then leftMulM A.m w else 0 := by
  split_ifs
  · rfl
  · ext k' k; simp [leftMulM]

theorem numAlgMul_assoc (a b c : K → ℂ) : A.mul (A.mul a b) c = A.mul a (A.mul b c) := by
  rw [← lmul_vec, ← lmul_mul, ← Matrix.mulVec_mulVec, lmul_vec, lmul_vec]

theorem eq_of_mulVec_inNum {V V' : Matrix K K ℂ} (hV : V * A.O = V) (hV' : V' * A.O = V')
    (h : ∀ x, A.InNum x → V *ᵥ x = V' *ᵥ x) : V = V' := by
  rw [← hV, ← hV']
  ext k b
  have e := congrFun (h _ (A.inN_col b)) k
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

/-! ### A central element on a simple summand is a scalar -/

section Summand

variable (W : Wedderburn A) (d : W.B)

theorem sandwich_e (F : Fin (W.size d) → Fin (W.size d) → ℂ) (p q : Fin (W.size d)) :
    A.mul (A.mul (W.e d (W.i0 d) p) (∑ i, ∑ j, F i j • W.e d i j)) (W.e d q (W.i0 d)) =
      F p q • W.e d (W.i0 d) (W.i0 d) := by
  have z0 : ∀ y : K → ℂ, A.mul 0 y = 0 := fun y => by funext k; simp [NumAlg.mul]
  simp only [wedMul_sum_right, wedMul_smul_right, e_mul, smul_ite, smul_zero, wedMul_sum_left]
  rw [Finset.sum_eq_single p (fun x _ hx => Finset.sum_eq_zero fun i _ => by rw [if_neg (Ne.symm hx), z0])
    (by simp)]
  simp only [if_true, wedMul_smul_left, e_mul, smul_ite, smul_zero]
  rw [Finset.sum_eq_single q (fun i _ hi => by rw [if_neg hi]) (by simp)]
  simp

theorem coef_eq_of_sum_eq {F G : Fin (W.size d) → Fin (W.size d) → ℂ}
    (h : ∑ i, ∑ j, F i j • W.e d i j = ∑ i, ∑ j, G i j • W.e d i j) (p q : Fin (W.size d)) : F p q = G p q := by
  have e := sandwich_e W d F p q
  rw [h, sandwich_e] at e
  by_contra hne
  have := sub_eq_zero.mpr e
  rw [← sub_smul] at this
  exact W.ne d _ _ ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

theorem z_idem : A.mul (W.z d) (W.z d) = W.z d := by
  rw [show A.mul (W.z d) (W.z d) = A.mul (W.z d) (∑ i, W.e d i i) from rfl, wedMul_sum_right]
  simp only [z_mul_e, if_true]
  rfl

/-- **A central element is a scalar on each simple summand**: `z 1_ω = c 1_ω`. -/
theorem central_summand {z : K → ℂ} (hz : A.IsCentralNum z) : ∃ c : ℂ, A.mul z (W.z d) = c • W.z d := by
  set x := A.mul z (W.z d) with hx
  have xN : A.InNum x := by
    rw [hx, ← lmul_vec]
    unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_leftMulM]
  have xz : A.mul x (W.z d) = x := by rw [hx, numAlgMul_assoc, z_idem]
  obtain ⟨cc, hcc⟩ := expand_right W d xN xz
  have xc : ∀ y, A.InNum y → A.mul x y = A.mul y x := fun y hy => by
    rw [hx, numAlgMul_assoc, zUnit_comm W d y, ← numAlgMul_assoc, hz.2 y hy, numAlgMul_assoc]
  have key : ∀ p k, cc p k = if p = k then cc (W.i0 d) (W.i0 d) else 0 := by
    intro p k
    have e := xc (W.e d k (W.i0 d)) (W.inN d k (W.i0 d))
    rw [hcc] at e
    have lhs : A.mul (∑ i, ∑ j, cc i j • W.e d i j) (W.e d k (W.i0 d)) =
        ∑ i, ∑ j, (if j = W.i0 d then cc i k else 0) • W.e d i j := by
      calc _ = ∑ i, cc i k • W.e d i (W.i0 d) := by
            simp only [wedMul_sum_left, wedMul_smul_left, e_mul, smul_ite, smul_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
            simp
        _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single (W.i0 d) (fun j _ hj => by simp [hj]) (by simp)]
            simp
    have rhs : A.mul (W.e d k (W.i0 d)) (∑ i, ∑ j, cc i j • W.e d i j) =
        ∑ i, ∑ j, (if i = k then cc (W.i0 d) j else 0) • W.e d i j := by
      calc _ = ∑ j, cc (W.i0 d) j • W.e d k j := by
            simp only [wedMul_sum_right, wedMul_smul_right, e_mul, smul_ite, smul_zero]
            rw [Finset.sum_eq_single (W.i0 d)
              (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]) (by simp)]
            simp
        _ = _ := by
            rw [Finset.sum_eq_single k (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
            simp
    rw [lhs, rhs] at e
    have c := coef_eq_of_sum_eq W d e p (W.i0 d)
    simp only [if_true] at c
    rw [c]
  refine ⟨cc (W.i0 d) (W.i0 d), ?_⟩
  rw [hcc, Wedderburn.z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [key, if_pos rfl]
  · intro j _ hj; rw [key, if_neg (Ne.symm hj), zero_smul]
  · simp

end Summand

/-- **The closure round the left (14.closure).** Let `S` be passed by the list wire, `P : N ⊗ S → S ⊗ N` unitary
onto `S ⊗ N` and supported on `N`, respecting the product, with the right action of `N` on `N ⊗ S` through `P`,
and carrying the cup of `S` across; and let `Ψ` be a map of `N ⊗ S` that commutes with both actions. Then the
closure `cl(Ψ)` of `Ψ` round its left by the cup and the pairing of `S` is the multiplication by the central
element `z = cl(Ψ) 1_N`, and on the simple summand `ω`, of size `δ_ω`, `z` is the scalar
`δ_ω^{-2} tr(Ψ on (N ⊗ S) · 1_ω)`: `z 1_ω = δ_ω^{-2} tr(Ψ ∘ ρ(1_ω)) 1_ω`, with `ρ(1_ω)` the right action of `1_ω`, the
projection onto `(N ⊗ S) · 1_ω` that commutes with `Ψ`. -/
theorem closure_left (W : Wedderburn A) (proj : ((1 : Matrix S S ℂ) ⊗ₖ A.O) * P = P)
    (iso : Pᴴ * P = A.O ⊗ₖ (1 : Matrix S S ℂ)) (coiso : P * Pᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O) (mul : MulP A P)
    (hρ : ∀ w, A.InNum w → A.ract P w = rhoPass A P w) (hcup : CupP A P)
    (Ψ : Matrix (K × S) (K × S) ℂ) (hΨ : A.Commutes P P Ψ) :
    A.IsCentralNum (clL P Ψ *ᵥ A.u) ∧ clL P Ψ = leftMulM A.m (clL P Ψ *ᵥ A.u) ∧
      ∀ b : W.B, A.mul (clL P Ψ *ᵥ A.u) (W.z b) =
        (((W.size b : ℂ) * W.size b)⁻¹ * (Ψ * A.ract P (W.z b)).trace) • W.z b := by
  set T := P * Ψ * Pᴴ with hT
  set V := clL P Ψ with hV
  have hVT : V = ptrS T := rfl
  have hOV : A.O * V = V := by
    rw [hVT, ← ptrS_one_kron_mul, hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj]
  have hPO : Pᴴ * ((1 : Matrix S S ℂ) ⊗ₖ A.O) = Pᴴ := by
    have e := congrArg Matrix.conjTranspose proj
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, A.O_adj] at e
  have hVO : V * A.O = V := by
    rw [hVT, ← ptrS_mul_one_kron, hT, Matrix.mul_assoc, hPO]
  have hVr : ∀ w, A.InNum w → V * rightMulM A.m w = rightMulM A.m w * V := fun w hw => by
    rw [hVT, ← ptrS_mul_one_kron, ← ptrS_one_kron_mul, hT, rm_comm coiso hρ hΨ hw]
  obtain ⟨zN, hVz⟩ := eq_lm_of_commute_rm A V hOV hVO hVr
  set z := V *ᵥ A.u with hz
  -- the closure commutes with the left multiplications
  have blk : ∀ w, A.InNum w → ∀ a b, ∑ c, leftMulM A.m (passQv P a c w) * blkS T c b =
      ∑ c, blkS T a c * leftMulM A.m (passQv P c b w) := by
    intro w hw a b
    have e := congrArg (fun M => blkS M a b) (Lq_comm iso coiso mul hΨ hw)
    simp only [blkS_mul] at e
    have r : ∀ a' b', blkS (Lq A P w) a' b' = leftMulM A.m (passQv P a' b' w) := fun a' b' => by
      ext k k'; rfl
    simp only [r] at e
    exact e
  have hVl : ∀ w, A.InNum w → leftMulM A.m w * V = V * leftMulM A.m w := by
    intro w hw
    rw [hVT, ptrS_eq_sum]
    calc leftMulM A.m w * ∑ b, blkS T b b
        = ∑ b, ∑ c, leftMulM A.m (∑ y, passQv P y c (passQv P y b w)) * blkS T c b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [(cup_qv hcup hw _ b).2, lm_ite, ite_mul, Matrix.zero_mul]
          simp
      _ = ∑ b, ∑ y, ∑ c, leftMulM A.m (passQv P y c (passQv P y b w)) * blkS T c b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [lmul_sum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ b, ∑ y, ∑ c, blkS T y c * leftMulM A.m (passQv P c b (passQv P y b w)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
          exact blk _ (qv_inNum proj y b w) y b
      _ = ∑ y, ∑ c, blkS T y c * leftMulM A.m (∑ b, passQv P c b (passQv P y b w)) := by
          simp only [lmul_sum, Matrix.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
      _ = (∑ b, blkS T b b) * leftMulM A.m w := by
          simp only [(cup_qv hcup hw _ _).1, lm_ite, mul_ite, Matrix.mul_zero]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp
  have hcent : A.IsCentralNum z := by
    refine ⟨zN, fun w hw => ?_⟩
    have e := congrArg (fun M => M *ᵥ A.u) (hVl w hw)
    simp only [← Matrix.mulVec_mulVec, A.leftMulM_unit_vec hw] at e
    rw [lmul_vec] at e
    rw [← lmul_vec, ← hVz]
    exact e.symm
  refine ⟨hcent, hVz, fun b => ?_⟩
  obtain ⟨c, hc⟩ := central_summand W b hcent
  have zbN := z_inN W b
  have htr : (Ψ * A.ract P (W.z b)).trace = (V * rightMulM A.m (W.z b)).trace := by
    rw [hVT, ← ptrS_mul_one_kron, trace_ptrS, hT, hρ _ zbN, rhoPass]
    set X := (1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m (W.z b)
    calc (Ψ * (Pᴴ * X * P)).trace = (Pᴴ * X * P * Ψ).trace := Matrix.trace_mul_comm _ _
      _ = (Pᴴ * (X * P * Ψ)).trace := by simp only [Matrix.mul_assoc]
      _ = (X * P * Ψ * Pᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (X * (P * Ψ * Pᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * Ψ * Pᴴ * X).trace := Matrix.trace_mul_comm _ _
  have hlr : V * rightMulM A.m (W.z b) = c • rightMulM A.m (W.z b) := by
    refine eq_of_mulVec_inNum (by rw [Matrix.mul_assoc, A.rightMulM_O]) (by rw [Matrix.smul_mul, A.rightMulM_O])
      fun v hv => ?_
    rw [← Matrix.mulVec_mulVec, rmul_vec, hVz, lmul_vec, Matrix.smul_mulVec, rmul_vec, ← numAlgMul_assoc,
      hcent.2 v hv, numAlgMul_assoc, hc, wedMul_smul_right]
  have hrt : (rightMulM A.m (W.z b)).trace = (W.size b : ℂ) * W.size b := by
    rw [Wedderburn.z, rmul_sum, Matrix.trace_sum]
    simp only [trace_rm_e, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : ((W.size b : ℂ) * W.size b) ≠ 0 := by
    have := W.size_pos b
    exact mul_ne_zero (by exact_mod_cast this.ne') (by exact_mod_cast this.ne')
  rw [hc, htr, hlr, Matrix.trace_smul, hrt, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
    inv_mul_cancel₀ hδ, mul_one]

end SymPlGH.Paper.StepsLoopsClosure
