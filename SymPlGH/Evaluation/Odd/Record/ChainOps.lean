module

public import SymPlGH.Evaluation.Odd.Record.Chain

/-!
# Slot actions and coupon outputs on chain maps

Lemma 13.27 (`α_g` is an algebra automorphism commuting with the passages),
Lemma 15.23.

* `alpha_passRightAct`, `alpha_catMat`: `α_h` passes the right action and `⋆`.
* `twistKer`, `alpha_chainUnit`: `α_h K_s(d)(1) = K_s(α_h d)(1)`, with `α_h` acting on the copy of `R`
  at every position.
* `plain`, `canon`: the slot word of a coupon output (a multiplier position, then the letters);
  `canonVec θ`, `sum_canonVec`: every `θ ∈ F(V)` is `K_{canon V}(canonVec θ)(1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- **`α_h` passes the right action**: `(α_h ⊗ I) r_Y(z) = r_Y(α_h z)(α_h ⊗ I)`. -/
theorem alpha_passRightAct (P : RefPassage R.Reg Y L.K) (h : R.Perms)
    (hP : R.SlotComm P (R.slotAction h)) (z : R.Reg → L.K) :
    (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * passRightAct (R.regAlgebra laws) P z =
      passRightAct (R.regAlgebra laws) P (R.slotAction h *ᵥ z) *
        (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) := by
  unfold passRightAct
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← R.slotComm_cinv P hP, Matrix.mul_assoc P.cinv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, R.slotAction_rightMul laws,
    show (1 : Matrix Y Y L.K) ⊗ₖ (rightMulR (R.regAlgebra laws) (R.slotAction h *ᵥ z) *
        R.slotAction h) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (R.slotAction h *ᵥ z)) *
        ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, Matrix.mul_assoc, ← hP]
  simp only [Matrix.mul_assoc]

/-- `α_h` passes `⋆`: `(α_h ⊗ I)(θ ⋆ ψ) = (α_h θ) ⋆ (α_h ⊗ I) ψ`. -/
theorem alpha_catMat (P : RefPassage R.Reg Y L.K) (h : R.Perms)
    (hP : R.SlotComm P (R.slotAction h)) (θ : R.Reg × Y → L.K) :
    (R.slotAction h ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) * R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) W *
        (R.slotAction h ⊗ₖ (1 : Matrix W W L.K)) := by
  ext ⟨r, y, w⟩ ⟨σ, w₂⟩
  rw [kron_one_mul_apply'', mul_kron_one_apply']
  simp only [catMat, Matrix.of_apply]
  -- `(α ⊗ I) r(e_σ) θ = r(α e_σ)(α θ)` and `α e_σ = Σ_σ' α(σ', σ) e_σ'`
  have h1 : (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ
      (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) =
      ∑ σ', R.slotAction h σ' σ • (passRightAct (R.regAlgebra laws) P (Pi.single σ' 1) *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ)) := by
    rw [Matrix.mulVec_mulVec, R.alpha_passRightAct laws P h hP, ← Matrix.mulVec_mulVec]
    have hs : R.slotAction h *ᵥ Pi.single σ 1 = fun σ' => R.slotAction h σ' σ := by
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hs, ← R.passRightAct_sum (R.regAlgebra laws) P (fun σ' => R.slotAction h σ' σ),
      Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  have h2 := congrFun h1 (r, y)
  rw [kron_one_mulVec_apply] at h2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  calc ∑ p', R.slotAction h r p' * ((passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) (p', y) *
          if w = w₂ then 1 else 0)
        = (∑ p', R.slotAction h r p' *
            (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) (p', y)) *
          if w = w₂ then 1 else 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
          rw [h2, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype W] in
/-- `⋆` is linear in its first factor. -/
theorem catMat_sum {ι : Type} [Fintype ι] (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K)
    (c : ι → L.K) (θ : ι → R.Reg × Y → L.K) :
    R.catMat A P (∑ i, c i • θ i) W = ∑ i, c i • R.catMat A P (θ i) W := by
  ext p q
  simp only [catMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Left multiplication is linear. -/
theorem leftMulR_sum {ι : Type} [Fintype ι] (A : RegAlgebra R.Reg L.K) (c : ι → L.K)
    (x : ι → R.Reg → L.K) : leftMulR A (∑ i, c i • x i) = ∑ i, c i • leftMulR A (x i) := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `α_h e_ρ = Σ_ρ' α_h(ρ', ρ) e_ρ'`. -/
theorem slotAction_mulVec_single (h : R.Perms) (ρ : R.Reg) :
    R.slotAction h *ᵥ Pi.single ρ 1 = ∑ ρ', R.slotAction h ρ' ρ • Pi.single ρ' 1 := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]

/-- **The twist kernel**: `α_h` on the copy of `R` at every position. -/
def twistKer (h : R.Perms) : ∀ {w : List (Fin R.letters)} (s : SlotWord w),
    R.SIdx s → R.SIdx s → L.K
  | _, .nil, _, _ => 1
  | _, .mult s, d', d => R.slotAction h d'.1 d.1 * twistKer h s d'.2 d.2
  | _, .letter _ s, d', d =>
      R.slotAction h d'.1.1 d.1.1 * (if d'.1.2 = d.1.2 then 1 else 0) * twistKer h s d'.2 d.2

/-- **`α_h` passes the chain**: `(α_h ⊗ I) K_s(e_d)(e_τ) = Σ twistKer(d', d) α_h(τ', τ) K_s(e_d')(e_τ')`. -/
theorem alpha_chainCol (h : R.Perms) : ∀ {w : List (Fin R.letters)} (s : SlotWord w)
    (d : R.SIdx s) (τ : R.Reg),
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *ᵥ
        R.chainCol laws s d τ =
      ∑ d', ∑ τ', (R.twistKer h s d' d * R.slotAction h τ' τ) • R.chainCol laws s d' τ'
  | _, .nil, d, τ => by
    funext ⟨r, u⟩
    rw [kron_one_mulVec_apply]
    simp only [chainCol, chain, Matrix.of_apply, twistKer, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_unique,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  | _, .mult (w := w) s, (ρ, d), τ => by
    rw [R.chainCol_mult laws, Matrix.mulVec_mulVec, R.slotAction_leftMul_kron laws,
      ← Matrix.mulVec_mulVec, alpha_chainCol h s d τ, R.slotAction_mulVec_single,
      R.leftMulR_sum, sum_kronecker']
    simp only [Matrix.smul_kronecker, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Fintype.sum_prod_type, twistKer, R.chainCol_mult laws, Finset.smul_sum,
      smul_smul]
    conv_lhs => enter [2, d']; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun d' _ =>
      Finset.sum_congr rfl fun τ' _ => ?_
    congr 1
    ring
  | _, .letter a (w := w) s, ((ρ, y), d), τ => by
    rw [R.chainCol_letter laws, Matrix.mulVec_mulVec,
      R.alpha_catMat laws _ h (R.slotComm_letter laws a h), ← Matrix.mulVec_mulVec,
      alpha_chainCol h s d τ]
    have hθ : (R.slotAction h ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *ᵥ
        (Pi.single (ρ, y) 1 : R.Reg × Fin (R.letterDim a) → L.K) =
        ∑ ρ', R.slotAction h ρ' ρ • Pi.single (ρ', y) 1 := by
      funext ⟨i, j⟩
      rw [kron_one_mulVec_apply]
      by_cases hj : j = y
      · subst hj; simp [Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, hj]
    rw [hθ, R.catMat_sum]
    simp only [Fintype.sum_prod_type, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sum, Matrix.mulVec_smul, twistKer, R.chainCol_letter laws, Finset.smul_sum,
      smul_smul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_smul, zero_smul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    conv_lhs => enter [2, d']; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun d' _ =>
      Finset.sum_congr rfl fun τ' _ => ?_
    congr 1
    ring

/-- **`α_h` passes the chain at the unit**: `(α_h ⊗ I) K_s(e_d)(1) = Σ twistKer(d', d) K_s(e_d')(1)`. -/
theorem alpha_chainUnit (h : R.Perms) {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) :
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *ᵥ
        R.chainUnit laws s d =
      ∑ d', R.twistKer h s d' d • R.chainUnit laws s d' := by
  simp only [chainUnit, Matrix.mulVec_sum, Matrix.mulVec_smul, R.alpha_chainCol laws h,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  have hu := congrFun (laws.slotAction_unit h) τ'
  simp only [Matrix.mulVec, dotProduct] at hu
  rw [← Finset.sum_smul]
  congr 1
  rw [← hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A sum over the indices of the empty slot word is the value at the unique index. -/
theorem sum_SIdx_nil {M : Type} [AddCommMonoid M] (f : R.SIdx (SlotWord.nil (n := R.letters)) → M) :
    ∑ d, f d = f () := Fintype.sum_unique f

/-- A sum over the indices of a slot word headed by a multiplication is a double sum over the
    regular index and the indices of the tail. -/
theorem sum_SIdx_mult {M : Type} [AddCommMonoid M] {w : List (Fin R.letters)} (s : SlotWord w)
    (f : R.SIdx (.mult s) → M) : ∑ d, f d = ∑ ρ, ∑ d, f (ρ, d) := Fintype.sum_prod_type f

/-- A sum over the indices of a slot word headed by a letter is a double sum over the letter index
    and the indices of the tail. -/
theorem sum_SIdx_letter {M : Type} [AddCommMonoid M] (a : Fin R.letters) {w : List (Fin R.letters)}
    (s : SlotWord w) (f : R.SIdx (.letter a s) → M) : ∑ d, f d = ∑ p, ∑ d, f (p, d) :=
  Fintype.sum_prod_type f

/-- The slot word of the letters of a word, each followed by a multiplier position. -/
def plain {n : ℕ} : ∀ V : List (Fin n), SlotWord V
  | [] => .nil
  | a :: V => .letter a (.mult (plain V))

/-- **The slot word of a coupon output**: a multiplier position, then each letter followed by a
multiplier position. -/
def canon {n : ℕ} (V : List (Fin n)) : SlotWord V := .mult (plain V)

/-- The letters of a distributed index of a plain slot word. -/
def plainLetters : ∀ (V : List (Fin R.letters)), R.SIdx (plain V) → WordIdx R.letterDim V
  | [], _ => ()
  | _ :: V, d => (d.1.2, plainLetters V d.2.2)

/-- The weight `Π 1(ρ)` over all copies of `R` of a distributed index of a plain slot word. -/
def plainWeight : ∀ (V : List (Fin R.letters)), R.SIdx (plain V) → L.K
  | [], _ => 1
  | _ :: V, d => R.unit d.1.1 * (R.unit d.2.1 * plainWeight V d.2.2)

/-- The distributed vector of `θ ∈ F(V)` on `canon V`: the first multiplier carries the copy of
`R`, every other position carries the unit. -/
def canonVec {V : List (Fin R.letters)} (θ : R.Reg × WordIdx R.letterDim V → L.K) :
    R.SIdx (canon V) → L.K :=
  fun d => θ (d.1, R.plainLetters V d.2) * R.plainWeight V d.2

/-- The unit at a multiplier position acts trivially: `Σ_ρ 1(ρ) (L_ρ ⊗ I) v = v`. -/
theorem sum_unit_leftMul {W : Type} [Fintype W] [DecidableEq W] (v : R.Reg × W → L.K) :
    ∑ ρ, R.unit ρ • ((leftMulR (R.regAlgebra laws) (Pi.single ρ 1) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ v) = v := by
  have h1 : ∑ ρ, R.unit ρ • leftMulR (R.regAlgebra laws) (Pi.single ρ 1) = 1 := by
    ext i b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, leftMulR_single, Matrix.one_apply]
    exact laws.unit_mul i b
  simp only [← Matrix.smul_mulVec, ← Matrix.sum_mulVec, ← Matrix.smul_kronecker, ← sum_kronecker', h1,
    Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- Positions carrying the unit: `K_{plain V}(1 ⊗ e_x)(1) = 1 ⊗ e_x`. -/
theorem sum_plain : ∀ (V : List (Fin R.letters)) (x : WordIdx R.letterDim V),
    ∑ d, (if R.plainLetters V d = x then R.plainWeight V d else 0) • R.chainUnit laws (plain V) d =
      fun q => R.unit q.1 * if q.2 = x then 1 else 0
  | [], x => by
    funext ⟨r, u⟩
    erw [R.sum_SIdx_nil]
    simp only [plainLetters, plainWeight, ite_true, one_smul, mul_one]
    exact congrFun (R.chainUnit_nil laws ()) (r, u)
  | a :: V, (y₀, x) => by
    have hθ : (fun p : R.Reg × Fin (R.letterDim a) => R.unit p.1 * if p.2 = y₀ then 1 else 0) =
        ∑ ρ, R.unit ρ • Pi.single (ρ, y₀) 1 := by
      funext ⟨ρ, y⟩
      by_cases hy : y = y₀
      · subst hy; simp [Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, hy]
    have key := R.catMat_mulVec_unit laws (R.refPassage laws a)
      (fun p : R.Reg × Fin (R.letterDim a) => R.unit p.1 * if p.2 = y₀ then 1 else 0) x
    rw [← sum_plain V x, hθ, R.catMat_sum, Matrix.sum_mulVec] at key
    have e : (fun p : R.Reg × WordIdx R.letterDim (a :: V) =>
        (R.unit p.1 * if p.2.1 = y₀ then 1 else 0) * if p.2.2 = x then 1 else 0) =
        fun q => R.unit q.1 * if q.2 = (y₀, x) then 1 else 0 := by
      funext ⟨r, y, x'⟩
      by_cases h1 : y = y₀ <;> by_cases h2 : x' = x <;> simp [h1, h2]
    rw [← e, ← key]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul]
    simp only [plain]
    erw [R.sum_SIdx_letter, Fintype.sum_prod_type]
    simp only [R.sum_SIdx_mult, plainLetters, plainWeight, R.chainUnit_letter laws,
      R.chainUnit_mult laws, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_eq_single y₀]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [true_and]
      have hc : ∀ ρ', (if R.plainLetters V d = x then
          R.unit ρ * (R.unit ρ' * R.plainWeight V d) else 0) =
          ((if R.plainLetters V d = x then R.plainWeight V d else 0) * R.unit ρ) * R.unit ρ' := by
        intro ρ'
        by_cases h : R.plainLetters V d = x
        · simp only [h, ite_true]; ring
        · simp [h]
      simp only [hc]
      simp only [mul_smul, ← Finset.smul_sum]
      congr 2
      simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
      congr 1
      simp only [Matrix.mulVec_smul]
      exact R.sum_unit_leftMul laws _
    · intro y _ hy
      refine Finset.sum_eq_zero fun ρ' _ => Finset.sum_eq_zero fun d _ => ?_
      simp [hy]
    · simp

/-- **Every `θ ∈ F(V)` is a chain of a distributed vector on `canon V`**:
`Σ_d canonVec θ (d) K_{canon V}(e_d)(1) = θ`. -/
theorem sum_canonVec {V : List (Fin R.letters)} (θ : R.Reg × WordIdx R.letterDim V → L.K) :
    ∑ d, R.canonVec θ d • R.chainUnit laws (canon V) d = θ := by
  have step : ∀ ρ, ∑ ds, R.canonVec θ (ρ, ds) • R.chainUnit laws (canon V) (ρ, ds) =
      ∑ x, θ (ρ, x) • ((leftMulR (R.regAlgebra laws) (Pi.single ρ 1) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim V) (WordIdx R.letterDim V) L.K)) *ᵥ
          fun q => R.unit q.1 * if q.2 = x then 1 else 0) := by
    intro ρ
    simp only [← R.sum_plain laws V, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ds _ => ?_
    rw [Finset.sum_eq_single (R.plainLetters V ds)]
    · simp only [ite_true, canonVec, canon, R.chainUnit_mult laws]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  erw [R.sum_SIdx_mult]
  simp only [step]
  funext ⟨r, x⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kron_one_mulVec_apply, leftMulR_single]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single x]
  · simp only [ite_true, mul_one]
    have hm : ∑ p', (R.regAlgebra laws).mul r (r, p') * R.unit p' = 1 := by
      have h := laws.mul_unit r r
      simp only [ite_true] at h
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hm, mul_one]
  · intro x' _ hx'
    simp [Ne.symm hx']
  · simp
  · intro ρ _ hρ
    have hz : ∑ p', (R.regAlgebra laws).mul r (ρ, p') * R.unit p' = 0 := by
      have h := laws.mul_unit r ρ
      simp only [Ne.symm hρ, ite_false] at h
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    refine Finset.sum_eq_zero fun x' _ => ?_
    by_cases hx : x = x'
    · simp only [hx, ite_true, mul_one]
      rw [hz, mul_zero]
    · simp [hx]
  · simp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
