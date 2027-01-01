module

public import SymPlGH.Evaluation.Odd.Record.LetterLinesCount
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Action readers with rank-one fibres on both sides are two-sided lines

See Section 13.

An opened action reader has the form `Θ_i = ∑_x R(h_(i,x)) ⊗ E_x` on `F(Y) = R ⊗ Y`, with `h_(i,x)`
idempotents of the reference summing to `1` over the colours `x` and `E_x` the fibres of the action
on `Y` (Lemma 13.23). In the right-free coordinates `Y ⊗ R` given by the passage it reads
`c Θ_i c^* = ∑_x E'_x ⊗ L(h'_(i,x))`, `E'_x` the fibres of the carried reader. When all fibres have
rank at most one (Lemma 13.23: `E_J W = ℂ v_J`, `W P_g`), the letter is two-sided of rank one
(`twoSidedLine_of_actionForms`):

* `tr(λ(e) Θ_i) = ∑_x tr(L_e R_(h_(i,x))) rank E_x ≤ ∑_x tr(L_e R_(h_(i,x))) = tr(L_e)`, each
  `L_e R_(h_(i,x))` being an idempotent, and `tr(L_(e_(b,0,0))) = n_b` (`trace_leftMul_unit`);
* `tr(ρ(e) Θ_i) = tr((I ⊗ R_e) c Θ_i c^*) ≤ tr(R_e)`, and `tr(R_(e_(c,0,0))) = n_c`
  (`trace_rightMul_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker Matrix

variable {C : ComplexRecordData}

/-- The trace against a weighted expansion: if `v = ∑ c_s ⟨w_s, v⟩ w_s` for all `v`, then
`tr A = ∑ c_s ⟨w_s, A w_s⟩`. -/
theorem trace_eq_of_expand {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]
    (A : Matrix X X ℂ) (w : ι → X → ℂ) (c : ι → ℂ) (h : ∀ v, v = ∑ s, (c s * cinner (w s) v) • w s) :
    A.trace = ∑ s, c s * cinner (w s) (A *ᵥ w s) := by
  have hA : ∀ p, A p p = ∑ s, c s * starRingEnd ℂ (w s p) * (A *ᵥ w s) p := by
    intro p
    have e : A p p = (A *ᵥ Pi.single p 1) p := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [e, h (Pi.single p 1)]
    simp [mulVec_sum, mulVec_smul, cinner, Pi.single_apply, mul_assoc]
  simp only [Matrix.trace, Matrix.diag, hA, cinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (U : C.ReferenceUnits)

/-- The expansion in the matrix units as one weighted family. -/
theorem ReferenceUnits.expand' (z : Fin C.rdim → ℂ) :
    z = ∑ s : Σ b : Fin U.blocks, Fin (U.size b) × Fin (U.size b),
      ((U.size s.1 : ℂ)⁻¹ * cinner (U.unit s.1 s.2.1 s.2.2) z) • U.unit s.1 s.2.1 s.2.2 := by
  conv_lhs => rw [U.expand z]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- **`tr(L_(e_(b,0,0))) = n_b`**. -/
theorem trace_leftMul_unit (b : Fin U.blocks) :
    (C.leftMul (U.unit b (U.first b) (U.first b))).trace = U.size b := by
  rw [trace_eq_of_expand _ _ _ U.expand']
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ← prod_eq_leftMul, U.unit_mul]
  rw [Finset.sum_eq_single b]
  · have pos : (U.size b : ℂ) ≠ 0 := by exact_mod_cast (U.size_pos b).ne'
    simp [apply_ite, cinner_zero_right, U.unit_inner, pos]
  · intro b' _ hb
    simp [Ne.symm hb, cinner_zero_right]
  · simp

/-- **`tr(R_(e_(c,0,0))) = n_c`**. -/
theorem trace_rightMul_unit (c : Fin U.blocks) :
    (C.rightMul (U.unit c (U.first c) (U.first c))).trace = U.size c := by
  rw [trace_eq_of_expand _ _ _ U.expand']
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ← prod_eq_rightMul, U.unit_mul]
  rw [Finset.sum_eq_single c]
  · have pos : (U.size c : ℂ) ≠ 0 := by exact_mod_cast (U.size_pos c).ne'
    simp [apply_ite, cinner_zero_right, U.unit_inner, pos]
  · intro c' _ hc
    simp [hc, cinner_zero_right]
  · simp

omit U

/-- Left and right multiplications of the coupon algebra commute. -/
theorem leftMul_rightMul_comm (laws : C.Laws) (z w : Fin C.rdim → ℂ) :
    C.leftMul z * C.rightMul w = C.rightMul w * C.leftMul z := by
  apply matrix_ext_mulVec
  intro v
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← prod_eq_leftMul, ← prod_eq_rightMul, ← prod_eq_rightMul,
    ← prod_eq_leftMul, prod_assoc laws.to_reference_laws]

/-- Right multiplication by an idempotent is an idempotent matrix. -/
theorem rightMul_idem (laws : C.Laws) {h : Fin C.rdim → ℂ} (hidem : C.prod h h = h) :
    C.rightMul h * C.rightMul h = C.rightMul h := by
  apply matrix_ext_mulVec
  intro v
  rw [← mulVec_mulVec, ← prod_eq_rightMul, ← prod_eq_rightMul,
    prod_assoc laws.to_reference_laws, hidem, prod_eq_rightMul]

/-- Left multiplication by an idempotent is an idempotent matrix. -/
theorem leftMul_idem (laws : C.Laws) {h : Fin C.rdim → ℂ} (hidem : C.prod h h = h) :
    C.leftMul h * C.leftMul h = C.leftMul h := by
  rw [← leftMul_prod laws.to_reference_laws, hidem]

/-- Right multiplications by a family of elements summing to the unit sum to the identity matrix. -/
theorem rightMul_sum_one (laws : C.Laws) {X : Type} [Fintype X] (h : X → Fin C.rdim → ℂ)
    (hsum : ∑ x, h x = C.unit) : ∑ x, C.rightMul (h x) = 1 := by
  change ∑ x, rightMulM C.mul (h x) = 1
  rw [← rightMulM_sum, hsum]
  exact rightMulM_unit _ _ (fun i a' => by
    rw [← laws.mul_unit i a']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Left multiplications by a family of elements summing to the unit sum to the identity matrix. -/
theorem leftMul_sum_one (laws : C.Laws) {X : Type} [Fintype X] (h : X → Fin C.rdim → ℂ)
    (hsum : ∑ x, h x = C.unit) : ∑ x, C.leftMul (h x) = 1 := by
  have e : ∑ x, C.leftMul (h x) = C.leftMul (∑ x, h x) := by
    ext i b
    simp only [ComplexRecordData.leftMul, Matrix.sum_apply, of_apply, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [e, hsum]
  ext i b
  simp only [ComplexRecordData.leftMul, of_apply, Matrix.one_apply]
  rw [← laws.unit_mul i b]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The counting step shared by both sides: if `∑_x P_x = Q` with `P_x` idempotents and `F_x`
idempotents of rank at most one, then `re tr(∑_x P_x ⊗ F_x) ≤ re tr Q`. -/
theorem trace_kron_sum_le {X K Y : Type} [Fintype X] [Fintype K] [DecidableEq K] [Fintype Y]
    [DecidableEq Y] (P : X → Matrix K K ℂ) (F : X → Matrix Y Y ℂ)
    (Pidem : ∀ x, P x * P x = P x) (Fidem : ∀ x, F x * F x = F x) (Frank : ∀ x, (F x).rank ≤ 1) :
    ((∑ x, P x ⊗ₖ F x).trace).re ≤ ((∑ x, P x).trace).re := by
  rw [Matrix.trace_sum, Matrix.trace_sum]
  simp only [Matrix.trace_kronecker, SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (Pidem _),
    SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (Fidem _)]
  simp only [Complex.re_sum, ← Nat.cast_mul, Complex.natCast_re]
  refine Finset.sum_le_sum fun x _ => ?_
  have := Frank x
  have : ((P x).rank : ℝ) * ((F x).rank : ℝ) ≤ ((P x).rank : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast this) (Nat.cast_nonneg _)
  push_cast
  linarith

variable (U : C.ReferenceUnits)

/-- **The left bound for an action reader with rank-one fibres** (Lemma 13.23, first count). -/
theorem trace_lam_actionReader_le (laws : C.Laws) (a : Fin C.letters) {X : Type} [Fintype X]
    (h : X → Fin C.rdim → ℂ) (E : X → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)
    (hidem : ∀ x, C.prod (h x) (h x) = h x) (hsum : ∑ x, h x = C.unit)
    (Eidem : ∀ x, E x * E x = E x) (Erank : ∀ x, (E x).rank ≤ 1) (b : Fin U.blocks) :
    ((C.lam a (U.unit b (U.first b) (U.first b)) * ∑ x, C.rightMul (h x) ⊗ₖ E x).trace).re ≤
      U.size b := by
  set e := U.unit b (U.first b) (U.first b)
  have eidem : C.prod e e = e := U.unit_mul_self b _ _ _
  have split : C.lam a e * ∑ x, C.rightMul (h x) ⊗ₖ E x =
      ∑ x, (C.leftMul e * C.rightMul (h x)) ⊗ₖ E x := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lam, ← mul_kronecker_mul, Matrix.one_mul]
  rw [split]
  refine le_trans (trace_kron_sum_le _ _ (fun x => ?_) Eidem Erank) (le_of_eq ?_)
  · calc C.leftMul e * C.rightMul (h x) * (C.leftMul e * C.rightMul (h x))
          = C.leftMul e * (C.rightMul (h x) * C.leftMul e) * C.rightMul (h x) := by
            simp only [Matrix.mul_assoc]
        _ = C.leftMul e * C.leftMul e * (C.rightMul (h x) * C.rightMul (h x)) := by
            rw [← leftMul_rightMul_comm laws]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [leftMul_idem laws eidem, rightMul_idem laws (hidem x)]
  · rw [← Matrix.mul_sum, rightMul_sum_one laws h hsum, Matrix.mul_one, trace_leftMul_unit U b]
    simp

/-- **The right bound for a reader whose carried form has rank-one fibres** (Lemma 13.23,
second count): in the right-free coordinates `c Θ c^* = ∑_x E'_x ⊗ L(h'_x)`. -/
theorem trace_rho_le_of_carried (laws : C.Laws) (a : Fin C.letters) {X : Type} [Fintype X]
    (Θ : Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ)
    (h : X → Fin C.rdim → ℂ) (E : X → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)
    (hidem : ∀ x, C.prod (h x) (h x) = h x) (hsum : ∑ x, h x = C.unit)
    (Eidem : ∀ x, E x * E x = E x) (Erank : ∀ x, (E x).rank ≤ 1)
    (carried : C.passage a * Θ * (C.passage a)ᴴ = ∑ x, E x ⊗ₖ C.leftMul (h x)) (c : Fin U.blocks) :
    ((C.rho a (U.unit c (U.first c) (U.first c)) * Θ).trace).re ≤ U.size c := by
  set e := U.unit c (U.first c) (U.first c)
  have eidem : C.prod e e = e := U.unit_mul_self c _ _ _
  have conj := rightActM_eq_conj C.mul (C.passage a) (C.passage a)ᴴ (laws.passage_unitary_left a)
    (laws.to_reference_laws.hcm a) e
  have tr : (C.rho a e * Θ).trace =
      (∑ x, (C.rightMul e * C.leftMul (h x)) ⊗ₖ E x).trace := by
    have cyc : ((C.passage a)ᴴ * ((1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ) ⊗ₖ
        rightMulM C.mul e) * C.passage a * Θ).trace = (((1 : Matrix (Fin (C.letterDim a))
        (Fin (C.letterDim a)) ℂ) ⊗ₖ rightMulM C.mul e) * (C.passage a * Θ * (C.passage a)ᴴ)).trace := by
      rw [show (C.passage a)ᴴ * ((1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ) ⊗ₖ
          rightMulM C.mul e) * C.passage a * Θ = (C.passage a)ᴴ * (((1 : Matrix (Fin (C.letterDim a))
          (Fin (C.letterDim a)) ℂ) ⊗ₖ rightMulM C.mul e) * C.passage a * Θ) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [rho, conj, cyc, carried, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_kronecker, mul_comm]
    rfl
  rw [tr]
  refine le_trans (trace_kron_sum_le _ _ (fun x => ?_) Eidem Erank) (le_of_eq ?_)
  · calc C.rightMul e * C.leftMul (h x) * (C.rightMul e * C.leftMul (h x))
          = C.rightMul e * (C.leftMul (h x) * C.rightMul e) * C.leftMul (h x) := by
            simp only [Matrix.mul_assoc]
        _ = C.rightMul e * C.rightMul e * (C.leftMul (h x) * C.leftMul (h x)) := by
            rw [leftMul_rightMul_comm laws]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [rightMul_idem laws eidem, leftMul_idem laws (hidem x)]
  · rw [← Matrix.mul_sum, leftMul_sum_one laws h hsum, Matrix.mul_one, trace_rightMul_unit U c]
    simp

/-- **A letter whose readers are action readers with rank-one fibres, and whose carried readers
have rank-one fibres, is two-sided of rank one** (Lemma 13.23). -/
theorem twoSidedLine_of_actionForms (laws : C.Laws) (a : Fin C.letters) {X X' : Type} [Fintype X]
    [Fintype X'] (h : Fin (C.slots (C.letterSort a)) → X → Fin C.rdim → ℂ)
    (E : X → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)
    (hidem : ∀ i x, C.prod (h i x) (h i x) = h i x) (hsum : ∀ i, ∑ x, h i x = C.unit)
    (Eidem : ∀ x, E x * E x = E x) (Erank : ∀ x, (E x).rank ≤ 1)
    (left : ∀ i, C.reader a i = ∑ x, C.rightMul (h i x) ⊗ₖ E x)
    (h' : Fin (C.slots (C.letterSort a)) → X' → Fin C.rdim → ℂ)
    (E' : X' → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)
    (hidem' : ∀ i x, C.prod (h' i x) (h' i x) = h' i x) (hsum' : ∀ i, ∑ x, h' i x = C.unit)
    (Eidem' : ∀ x, E' x * E' x = E' x) (Erank' : ∀ x, (E' x).rank ≤ 1)
    (carried : ∀ i, C.passage a * C.reader a i * (C.passage a)ᴴ = ∑ x, E' x ⊗ₖ C.leftMul (h' i x)) :
    TwoSidedLine U a := fun i =>
  ⟨fun b => by
    rw [left i]
    exact trace_lam_actionReader_le U laws a (h i) E (hidem i) (hsum i) Eidem Erank b,
   fun c => trace_rho_le_of_carried U laws a _ (h' i) E' (hidem' i) (hsum' i) Eidem' Erank' (carried i) c⟩

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
