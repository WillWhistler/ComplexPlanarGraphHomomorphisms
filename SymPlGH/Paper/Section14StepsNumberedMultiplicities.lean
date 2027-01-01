module

public import SymPlGH.Paper.Section14StepsStringsFamily

/-!
# The multiplicities of a string of numbered strings (Lemma 14.38(b))

For an algebra of numberings `N` with its simple summands given by matrix units, two wires `S`, `Y`
passed by the list wire, the passage through `S ⊗ Y` the passage through `Y` followed by that through
`S`, and projections `T` on `N ⊗ S` and `Θ` on `N ⊗ Y` commuting with both actions, the multiplicity
of `(γ, γ'')` in the string `T Θ` is `∑_{γ'} m_T(γ, γ') m_Θ(γ', γ'')` (`string_multiplicity`).

* `eq_rm_of_commute_lm`, `eq_lm_of_commute_rm`: a map of `N` commuting with the left (right)
  multiplications is a right (left) multiplication;
* `trace_lm_rm`: `tr(lm_γ rm_β) = tr(lm_γ) tr(rm_β) / δ²` for `γ`, `β` in one simple summand;
* `trace_term`: the trace of `(A ⊗ 1) P_S⁻¹ (1 ⊗ B) P_S` is `tr(Tr_S(P_S A P_S⁻¹) Tr_Y(B))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedMultiplicities

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsNumberedStrings
open SymPlGH.Paper.StepsStringsFamily
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

theorem mul_unit_of_inNum {x : K → ℂ} (hx : A.InNum x) : A.mul x A.u = x := by
  rw [← rmul_vec, A.rmul_unit]; exact hx

theorem unit_mul_of_inNum {x : K → ℂ} (hx : A.InNum x) : A.mul A.u x = x := by
  rw [← lmul_vec, lmul_unit_eq_O]; exact hx

/-- **A map of `N` commuting with the left multiplications is a right multiplication.** -/
theorem eq_rm_of_commute_lm (b : Matrix K K ℂ) (hl : A.O * b = b) (hr : b * A.O = b)
    (hc : ∀ w, A.InNum w → b * leftMulM A.m w = leftMulM A.m w * b) :
    A.InNum (b *ᵥ A.u) ∧ b = rightMulM A.m (b *ᵥ A.u) := by
  have hx : A.InNum (b *ᵥ A.u) := by
    unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, hl]
  refine ⟨hx, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  change b *ᵥ v = rightMulM A.m (b *ᵥ A.u) *ᵥ v
  have hv : A.InNum (A.O *ᵥ v) := by unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem]
  calc b *ᵥ v = b *ᵥ (A.O *ᵥ v) := by rw [Matrix.mulVec_mulVec, hr]
    _ = b *ᵥ (leftMulM A.m (A.O *ᵥ v) *ᵥ A.u) := by rw [lmul_vec, mul_unit_of_inNum A hv]
    _ = leftMulM A.m (A.O *ᵥ v) *ᵥ (b *ᵥ A.u) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc _ hv]
    _ = rightMulM A.m (b *ᵥ A.u) *ᵥ (A.O *ᵥ v) := by rw [lmul_vec, rmul_vec]
    _ = rightMulM A.m (b *ᵥ A.u) *ᵥ v := by rw [Matrix.mulVec_mulVec, A.rightMulM_O]

/-- **A map of `N` commuting with the right multiplications is a left multiplication.** -/
theorem eq_lm_of_commute_rm (g : Matrix K K ℂ) (hl : A.O * g = g) (hr : g * A.O = g)
    (hc : ∀ w, A.InNum w → g * rightMulM A.m w = rightMulM A.m w * g) :
    A.InNum (g *ᵥ A.u) ∧ g = leftMulM A.m (g *ᵥ A.u) := by
  have hx : A.InNum (g *ᵥ A.u) := by
    unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, hl]
  refine ⟨hx, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  change g *ᵥ v = leftMulM A.m (g *ᵥ A.u) *ᵥ v
  have hv : A.InNum (A.O *ᵥ v) := by unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem]
  calc g *ᵥ v = g *ᵥ (A.O *ᵥ v) := by rw [Matrix.mulVec_mulVec, hr]
    _ = g *ᵥ (rightMulM A.m (A.O *ᵥ v) *ᵥ A.u) := by rw [rmul_vec, unit_mul_of_inNum A hv]
    _ = rightMulM A.m (A.O *ᵥ v) *ᵥ (g *ᵥ A.u) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc _ hv]
    _ = leftMulM A.m (g *ᵥ A.u) *ᵥ (A.O *ᵥ v) := by rw [lmul_vec, rmul_vec]
    _ = leftMulM A.m (g *ᵥ A.u) *ᵥ v := by rw [Matrix.mulVec_mulVec, A.leftMulM_O]

/-! ### Traces of the multiplications by matrix units -/

section Units

variable {A} (W : Wedderburn A) (d : W.B)

theorem lm_e_mul (i j k l : Fin (W.size d)) :
    leftMulM A.m (W.e d i j) * leftMulM A.m (W.e d k l) = if j = k then leftMulM A.m (W.e d i l) else 0 := by
  rw [lmul_mul, e_mul]; split_ifs <;> simp [lmul_zero_eq]

theorem rm_e_mul (i j k l : Fin (W.size d)) :
    rightMulM A.m (W.e d i j) * rightMulM A.m (W.e d k l) = if l = i then rightMulM A.m (W.e d k j) else 0 := by
  rw [A.rightMulM_mul, e_mul]; split_ifs <;> simp [rmul_zero']

theorem trace_lm_e (i j : Fin (W.size d)) :
    (leftMulM A.m (W.e d i j)).trace = if i = j then (W.size d : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have h1 := lm_e_mul W d i (W.i0 d) (W.i0 d) i
    have h2 := lm_e_mul W d (W.i0 d) i i (W.i0 d)
    simp only [ite_true] at h1 h2
    rw [← h1, Matrix.trace_mul_comm, h2, trace_lmul_corner]
  · have h1 := lm_e_mul W d i i i j
    simp only [ite_true] at h1
    rw [← h1, Matrix.trace_mul_comm, lm_e_mul, if_neg (Ne.symm h), Matrix.trace_zero]

theorem trace_rm_e (k l : Fin (W.size d)) :
    (rightMulM A.m (W.e d k l)).trace = if k = l then (W.size d : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have h1 := rm_e_mul W d (W.i0 d) k k (W.i0 d)
    have h2 := rm_e_mul W d k (W.i0 d) (W.i0 d) k
    simp only [ite_true] at h1 h2
    rw [← h1, Matrix.trace_mul_comm, h2, trace_rmul_corner]
  · have h1 := rm_e_mul W d l l k l
    simp only [ite_true] at h1
    rw [← h1, Matrix.trace_mul_comm, rm_e_mul, if_neg (Ne.symm h), Matrix.trace_zero]

theorem trace_lm_rm_corner :
    (leftMulM A.m (W.e d (W.i0 d) (W.i0 d)) * rightMulM A.m (W.e d (W.i0 d) (W.i0 d))).trace = 1 := by
  set o := W.i0 d
  set M := leftMulM A.m (W.e d o o) * rightMulM A.m (W.e d o o) with hM
  have idem : M * M = M := by
    rw [hM, show leftMulM A.m (W.e d o o) * rightMulM A.m (W.e d o o) * (leftMulM A.m (W.e d o o) *
      rightMulM A.m (W.e d o o)) = (leftMulM A.m (W.e d o o) * leftMulM A.m (W.e d o o)) *
      (rightMulM A.m (W.e d o o) * rightMulM A.m (W.e d o o)) by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rightMulM A.m _), ← lmul_rmul_comm]
        simp only [Matrix.mul_assoc]]
    rw [lm_e_mul, rm_e_mul]; simp
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ idem]
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℂ {W.e d o o} := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply, hM]
      rw [← A.rightMulM_O, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      obtain ⟨cf, hcf⟩ := W.span (A.O *ᵥ w) (by
        unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem])
      rw [hcf]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, rmul_vec, lmul_vec]
      refine Submodule.sum_mem _ fun b' _ => Submodule.sum_mem _ fun i _ =>
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      by_cases hb : d = b'
      · subst hb
        rw [e_mul]
        split_ifs with h1
        · rw [e_mul]; split_ifs
          · exact Submodule.mem_span_singleton_self _
          · exact Submodule.zero_mem _
        · simp only [show A.mul (W.e d o o) 0 = 0 by
            rw [← lmul_vec, Matrix.mulVec_zero]]
          exact Submodule.zero_mem _
      · rw [W.mul_blk b' d _ _ _ _ (Ne.symm hb)]
        simp only [show A.mul (W.e d o o) 0 = 0 by rw [← lmul_vec, Matrix.mulVec_zero]]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨W.e d o o, ?_⟩
      simp only [Matrix.mulVecLin_apply, hM, ← Matrix.mulVec_mulVec, rmul_vec, lmul_vec, W.mul_same]
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_singleton (W.ne _ _ _)]
  simp

theorem trace_lm_rm_e (i j k l : Fin (W.size d)) :
    (leftMulM A.m (W.e d i j) * rightMulM A.m (W.e d k l)).trace = if i = j ∧ k = l then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      simp only [and_self, ite_true]
      set o := W.i0 d
      have L1 := lm_e_mul W d i o o i
      have L2 := lm_e_mul W d o i i o
      have R1 := rm_e_mul W d o k k o
      have R2 := rm_e_mul W d k o o k
      simp only [ite_true] at L1 L2 R1 R2
      rw [← L1, ← R1]
      calc (leftMulM A.m (W.e d i o) * leftMulM A.m (W.e d o i) *
            (rightMulM A.m (W.e d o k) * rightMulM A.m (W.e d k o))).trace
          = (leftMulM A.m (W.e d o i) * (rightMulM A.m (W.e d o k) * rightMulM A.m (W.e d k o)) *
              leftMulM A.m (W.e d i o)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (leftMulM A.m (W.e d o i) * leftMulM A.m (W.e d i o) *
              (rightMulM A.m (W.e d o k) * rightMulM A.m (W.e d k o))).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← lmul_rmul_comm, ← Matrix.mul_assoc (rightMulM A.m _),
              ← lmul_rmul_comm]
            simp only [Matrix.mul_assoc]
        _ = (leftMulM A.m (W.e d o o) * (rightMulM A.m (W.e d o k) * rightMulM A.m (W.e d k o))).trace := by
            rw [L2]
        _ = (rightMulM A.m (W.e d k o) * (leftMulM A.m (W.e d o o) * rightMulM A.m (W.e d o k))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (leftMulM A.m (W.e d o o) * (rightMulM A.m (W.e d k o) * rightMulM A.m (W.e d o k))).trace := by
            rw [← Matrix.mul_assoc, ← lmul_rmul_comm, Matrix.mul_assoc]
        _ = 1 := by rw [R2]; exact trace_lm_rm_corner W d
    · rw [if_neg (fun h => hkl h.2)]
      have R1 := rm_e_mul W d l l k l
      simp only [ite_true] at R1
      rw [← R1, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← lmul_rmul_comm,
        Matrix.mul_assoc, rm_e_mul, if_neg (Ne.symm hkl), Matrix.mul_zero, Matrix.trace_zero]
  · rw [if_neg (fun h => hij h.1)]
    have L1 := lm_e_mul W d i i i j
    simp only [ite_true] at L1
    rw [← L1, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← lmul_rmul_comm,
      ← Matrix.mul_assoc, lm_e_mul, if_neg (Ne.symm hij), Matrix.zero_mul, Matrix.trace_zero]

end Units

section Blocks

variable {A} (W : Wedderburn A) (d : W.B)

theorem wedMul_sum_right {ι : Type} [Fintype ι] (x : K → ℂ) (f : ι → K → ℂ) :
    A.mul x (∑ i, f i) = ∑ i, A.mul x (f i) := by
  simp only [← lmul_vec, Matrix.mulVec_sum]

theorem wedMul_sum_left {ι : Type} [Fintype ι] (f : ι → K → ℂ) (x : K → ℂ) :
    A.mul (∑ i, f i) x = ∑ i, A.mul (f i) x := by
  simp only [← rmul_vec, Matrix.mulVec_sum]

theorem wedMul_smul_right (x : K → ℂ) (c : ℂ) (y : K → ℂ) : A.mul x (c • y) = c • A.mul x y := by
  simp only [← lmul_vec, Matrix.mulVec_smul]

theorem wedMul_smul_left (c : ℂ) (x y : K → ℂ) : A.mul (c • x) y = c • A.mul x y := by
  simp only [← rmul_vec, Matrix.mulVec_smul]

theorem e_mul_z (b : W.B) (i j : Fin (W.size b)) :
    A.mul (W.e b i j) (W.z d) = if b = d then W.e b i j else 0 := by
  rw [Wedderburn.z, wedMul_sum_right]
  split_ifs with h
  · subst h
    simp only [e_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun k _ => W.mul_blk _ _ _ _ _ _ h

theorem z_mul_e (b : W.B) (i j : Fin (W.size b)) :
    A.mul (W.z d) (W.e b i j) = if b = d then W.e b i j else 0 := by
  rw [Wedderburn.z, wedMul_sum_left]
  split_ifs with h
  · subst h
    simp only [e_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun k _ => W.mul_blk _ _ _ _ _ _ (Ne.symm h)

/-- An element of `N` with `x z_d = x` lies in the simple summand `d`. -/
theorem expand_right {x : K → ℂ} (hx : A.InNum x) (h : A.mul x (W.z d) = x) :
    ∃ c : Fin (W.size d) → Fin (W.size d) → ℂ, x = ∑ i, ∑ j, c i j • W.e d i j := by
  obtain ⟨cf, hcf⟩ := W.span x hx
  refine ⟨cf d, ?_⟩
  rw [← h, hcf, wedMul_sum_left]
  simp only [wedMul_sum_left, wedMul_smul_left, e_mul_z, smul_ite, smul_zero]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- An element of `N` with `z_d x = x` lies in the simple summand `d`. -/
theorem expand_left {x : K → ℂ} (hx : A.InNum x) (h : A.mul (W.z d) x = x) :
    ∃ c : Fin (W.size d) → Fin (W.size d) → ℂ, x = ∑ i, ∑ j, c i j • W.e d i j := by
  obtain ⟨cf, hcf⟩ := W.span x hx
  refine ⟨cf d, ?_⟩
  rw [← h, hcf, wedMul_sum_right]
  simp only [wedMul_sum_right, wedMul_smul_right, z_mul_e, smul_ite, smul_zero]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem lm_smul (c : ℂ) (x : K → ℂ) : leftMulM A.m (c • x) = c • leftMulM A.m x := by
  ext k' k; simp [leftMulM, Finset.mul_sum, mul_left_comm]

theorem rm_smul (c : ℂ) (x : K → ℂ) : rightMulM A.m (c • x) = c • rightMulM A.m x := by
  ext k' k; simp [rightMulM, Finset.mul_sum, mul_left_comm, mul_assoc]

/-- **`tr(lm_γ rm_β) δ² = tr(lm_γ) tr(rm_β)`** for `γ`, `β` in the simple summand `d`. -/
theorem trace_lm_rm {γ β : K → ℂ} (hγ : A.InNum γ) (hβ : A.InNum β) (hγd : A.mul γ (W.z d) = γ)
    (hβd : A.mul (W.z d) β = β) :
    (leftMulM A.m γ * rightMulM A.m β).trace * ((W.size d : ℂ) * W.size d) =
      (leftMulM A.m γ).trace * (rightMulM A.m β).trace := by
  obtain ⟨c, hc⟩ := expand_right W d hγ hγd
  obtain ⟨c', hc'⟩ := expand_left W d hβ hβd
  have hA : (leftMulM A.m γ).trace = (W.size d : ℂ) * ∑ i, c i i := by
    rw [hc]
    simp only [lmul_sum, lm_smul, Matrix.trace_sum, Matrix.trace_smul, trace_lm_e, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hB : (rightMulM A.m β).trace = (W.size d : ℂ) * ∑ k, c' k k := by
    rw [hc']
    simp only [rmul_sum, rm_smul, Matrix.trace_sum, Matrix.trace_smul, trace_rm_e, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hL : (leftMulM A.m γ * rightMulM A.m β).trace = (∑ i, c i i) * ∑ k, c' k k := by
    rw [hc, hc', lmul_sum, rmul_sum, Finset.sum_mul, Finset.sum_mul_sum]
    simp only [lmul_sum, rmul_sum, Finset.sum_mul, Finset.mul_sum, lm_smul, rm_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, trace_lm_rm_e, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ite_true, mul_one]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro l _ hl
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hl]
    · simp
  rw [hL, hA, hB]; ring

end Blocks

/-! ### Partial traces -/

section Partial

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

theorem sum2_ite_left {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (y : A) (f : A → B → ℂ) :
    ∑ x, ∑ x1, (if x = y then f x x1 else 0) = ∑ x1, f y x1 := by
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum2_ite_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (y : A) (f : A → B → ℂ) :
    ∑ x, ∑ x1, (if y = x then f x x1 else 0) = ∑ x1, f y x1 := by
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sum2_ite_inner {A : Type} [Fintype A] [DecidableEq A] (f : A → A → ℂ) :
    ∑ x, ∑ x1, (if x = x1 then f x x1 else 0) = ∑ x, f x x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The partial trace over `S` of a map of `S ⊗ N`. -/
def ptrS (M : Matrix (S × K) (S × K) ℂ) : Matrix K K ℂ := Matrix.of fun k k' => ∑ s, M (s, k) (s, k')

/-- The partial trace over `Y` of a map of `N ⊗ Y`. -/
def ptrY (B : Matrix (K × Y) (K × Y) ℂ) : Matrix K K ℂ := Matrix.of fun k k' => ∑ y, B (k, y) (k', y)

theorem ptrS_one_kron_mul (R : Matrix K K ℂ) (M : Matrix (S × K) (S × K) ℂ) :
    ptrS (((1 : Matrix S S ℂ) ⊗ₖ R) * M) = R * ptrS M := by
  ext k k'
  simp only [ptrS, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [kroneckerMap_apply, Matrix.one_apply]
  · intro s1 _ hs; refine Finset.sum_eq_zero fun j _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hs]
  · simp

theorem ptrS_mul_one_kron (M : Matrix (S × K) (S × K) ℂ) (R : Matrix K K ℂ) :
    ptrS (M * ((1 : Matrix S S ℂ) ⊗ₖ R)) = ptrS M * R := by
  ext k k'
  simp only [ptrS, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [kroneckerMap_apply, Matrix.one_apply]
  · intro s1 _ hs; refine Finset.sum_eq_zero fun j _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply, hs]
  · simp

theorem ptrY_kron_one_mul (L : Matrix K K ℂ) (B : Matrix (K × Y) (K × Y) ℂ) :
    ptrY ((L ⊗ₖ (1 : Matrix Y Y ℂ)) * B) = L * ptrY B := by
  ext k k'
  simp only [ptrY, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [kroneckerMap_apply, Matrix.one_apply]
  · intro y1 _ hy; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hy]
  · simp

theorem ptrY_mul_kron_one (B : Matrix (K × Y) (K × Y) ℂ) (L : Matrix K K ℂ) :
    ptrY (B * (L ⊗ₖ (1 : Matrix Y Y ℂ))) = ptrY B * L := by
  ext k k'
  simp only [ptrY, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [kroneckerMap_apply, Matrix.one_apply]
  · intro y1 _ hy; simp [kroneckerMap_apply, Matrix.one_apply, hy]
  · simp

theorem trace_ptrS (M : Matrix (S × K) (S × K) ℂ) : (ptrS M).trace = M.trace := by
  simp only [ptrS, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_ptrY (B : Matrix (K × Y) (K × Y) ℂ) : (ptrY B).trace = B.trace := by
  simp only [ptrY, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]

theorem perm4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => StepsNumbers.sum3_reverse _

/-- **The trace of `(A ⊗ 1) P_S⁻¹ (1 ⊗ B) P_S`** is `tr(Tr_S(P_S A P_S⁻¹) Tr_Y(B))`. -/
theorem trace_term (PS : Matrix (S × K) (K × S) ℂ) (A0 : Matrix (K × S) (K × S) ℂ)
    (B : Matrix (K × Y) (K × Y) ℂ) :
    (reNg (A0 ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS B).trace = (ptrS (PS * A0 * PSᴴ) * ptrY B).trace := by
  unfold strTg
  rw [reNg_mul, trace_reNg]
  rw [show A0 ⊗ₖ (1 : Matrix Y Y ℂ) * ((PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc S K Y) (Equiv.prodAssoc S K Y) *
      (PS ⊗ₖ (1 : Matrix Y Y ℂ))) = (A0 ⊗ₖ (1 : Matrix Y Y ℂ) * (PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc S K Y) (Equiv.prodAssoc S K Y)) *
      (PS ⊗ₖ (1 : Matrix Y Y ℂ)) by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, ptrS, ptrY, Matrix.of_apply,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [perm4]

end Partial

/-! ### The multiplicities of a string -/

section String

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] {A}

theorem zUnit_comm (W : Wedderburn A) (d : W.B) (w : K → ℂ) : A.mul (W.z d) w = A.mul w (W.z d) := by
  rw [← lmul_vec, ← rmul_vec, z_central W d]

/-- A map of `N ⊗ Y` commuting with the left action has right multiplications as blocks. -/
theorem blocks_rm (B : Matrix (K × Y) (K × Y) ℂ) (hl : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * B = B)
    (hr : B * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = B) (hc : ∀ w, A.InNum w → B * A.lact w = A.lact w * B) :
    ∃ x : Y → Y → K → ℂ, (∀ y y', A.InNum (x y y')) ∧
      B = ∑ y, ∑ y', rightMulM A.m (x y y') ⊗ₖ Matrix.single y y' (1 : ℂ) := by
  have key : ∀ y y', A.InNum ((Matrix.of fun p q => B (p, y) (q, y')) *ᵥ A.u) ∧
      (Matrix.of fun p q => B (p, y) (q, y')) = rightMulM A.m ((Matrix.of fun p q => B (p, y) (q, y')) *ᵥ A.u) := by
    intro y y'
    refine eq_rm_of_commute_lm A _ ?_ ?_ ?_
    · ext p q
      have := congrFun (congrFun hl (p, y)) (q, y')
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
    · ext p q
      have := congrFun (congrFun hr (p, y)) (q, y')
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
    · intro w hw
      ext p q
      have := congrFun (congrFun (hc w hw) (p, y)) (q, y')
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, NumAlg.lact, Matrix.one_apply] using this
  refine ⟨fun y y' => (Matrix.of fun p q => B (p, y) (q, y')) *ᵥ A.u, fun y y' => (key y y').1, ?_⟩
  exact eq_sum_rm_kron_g A B _ fun y y' => (key y y').2

theorem trace_pairProj_cr {Z : Type} [Fintype Z] [DecidableEq Z] (W : Wedderburn A) {Pn : Matrix (Z × K) (K × Z) ℂ}
    (coiso : Pn * Pnᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ A.O) (hρ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w)
    {Θ : Matrix (K × Z) (K × Z) ℂ} (hcomm : A.Commutes Pn Pn Θ) (Θidem : Θ * Θ = Θ) (b c : W.B) :
    (pairProj W Pn Θ b c).trace = (W.size b : ℂ) * W.size c * cornerRank W Pn Θ b c := by
  rw [trace_pairProj W coiso hρ hcomm Θidem,
    SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (cornerProj_idem W coiso hρ hcomm Θidem b c)]
  rfl

/-- **Lemma 14.38(b): the multiplicities of a string.** Let `T` on `N ⊗ S` and `Θ` on `N ⊗ Y` be
projections commuting with both actions, the passage through `S ⊗ Y` being the passage through `Y`
followed by that through `S`. The multiplicity of `(b, c)` in the string `(T ⊗ 1) P_S⁻¹ (1 ⊗ Θ) P_S` is
`∑_d m_T(b, d) m_Θ(d, c)`. -/
theorem string_multiplicity (W : Wedderburn A) (PS : Matrix (S × K) (K × S) ℂ) (PY : Matrix (Y × K) (K × Y) ℂ)
    (isoS : PSᴴ * PS = A.O ⊗ₖ (1 : Matrix S S ℂ)) (coS : PS * PSᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O)
    (isoY : PYᴴ * PY = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coY : PY * PYᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
    (iso : (successiveCarrierPassage PS PY)ᴴ * successiveCarrierPassage PS PY =
      A.O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ))
    (co : successiveCarrierPassage PS PY * (successiveCarrierPassage PS PY)ᴴ =
      (1 : Matrix (S × Y) (S × Y) ℂ) ⊗ₖ A.O)
    (hρS : ∀ w, A.InNum w → A.ract PS w = rhoPass A PS w)
    (hρY : ∀ w, A.InNum w → A.ract PY w = rhoPass A PY w)
    (hρ : ∀ w, A.InNum w → A.ract (successiveCarrierPassage PS PY) w =
      rhoPass A (successiveCarrierPassage PS PY) w)
    (T : Matrix (K × S) (K × S) ℂ) (hT : A.Commutes PS PS T) (Tidem : T * T = T)
    (Θ : Matrix (K × Y) (K × Y) ℂ) (hΘ : A.Commutes PY PY Θ) (Θidem : Θ * Θ = Θ) :
    A.Commutes (successiveCarrierPassage PS PY) (successiveCarrierPassage PS PY)
        (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ) ∧
      reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ * (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ) =
        reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ ∧
      ∀ b c, pairMult A W (successiveCarrierPassage PS PY)
        (LinearMap.range (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ).mulVecLin) b c =
          ∑ d, pairMult A W PS (LinearMap.range T.mulVecLin) b d *
            pairMult A W PY (LinearMap.range Θ.mulVecLin) d c := by
  classical
  set Pn := successiveCarrierPassage PS PY with hPn
  have T_rho : ∀ w, A.InNum w → T * rhoPass A PS w = rhoPass A PS w * T := by
    intro w hw; rw [← hρS w hw]; exact (hT.2 w hw).2
  have TO : T * (A.O ⊗ₖ (1 : Matrix S S ℂ)) = T := hT.1.2
  have OT : (A.O ⊗ₖ (1 : Matrix S S ℂ)) * T = T := hT.1.1
  have OΘ : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = Θ := hΘ.1.1
  have ΘO : Θ * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Θ := hΘ.1.2
  obtain ⟨xΘ, xΘN, hxΘ⟩ := blocks_rm Θ OΘ ΘO fun w hw => (hΘ.2 w hw).1
  set X := reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) with hX
  set Z := strTg PS Θ with hZ
  have Zsum : Z = ∑ y, ∑ y', reNg (rhoPass A PS (xΘ y y') ⊗ₖ Matrix.single y y' (1 : ℂ)) := by
    rw [hZ, hxΘ, strTg_sum]
    simp only [strTg_sum, strTg_rm_kron]
  have XZ : X * Z = Z * X := by
    rw [Zsum]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      T_rho _ (xΘN y y'), Matrix.one_mul, Matrix.mul_one]
  have Xidem : X * X = X := by rw [hX, reNg_mul, ← Matrix.mul_kronecker_mul, Tidem, Matrix.one_mul]
  have Zidem : Z * Z = Z := by rw [hZ, strTg_mul A PS coS _ _ OΘ, Θidem]
  have ΘSidem : X * Z * (X * Z) = X * Z := by
    calc X * Z * (X * Z) = X * (Z * X) * Z := by simp only [Matrix.mul_assoc]
      _ = X * (X * Z) * Z := by rw [XZ]
      _ = (X * X) * (Z * Z) := by simp only [Matrix.mul_assoc]
      _ = X * Z := by rw [Xidem, Zidem]
  have hρt : ∀ w, rhoPass A Pn w = strTg PS (rhoPass A PY w) := fun w => rho_successive A PS PY w
  have X_rho : ∀ w, A.InNum w → X * rhoPass A Pn w = rhoPass A Pn w * X := by
    intro w hw
    obtain ⟨xρ, xρN, hxρ⟩ := blocks_rm (rhoPass A PY w) (proj_rho_g A PY isoY coY w)
      (rho_proj_g A PY isoY coY w) fun v _ => (lact_rho_comm (Y := Y) hρY hw).symm
    rw [hρt, hxρ, strTg_sum]
    simp only [strTg_sum, strTg_rm_kron, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      T_rho _ (xρN y y'), Matrix.one_mul, Matrix.mul_one]
  have hOS : (A.O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ)) = reNg ((A.O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← lact_unit A, ← lact_unit A, reNg_lact]
  have hcommS : A.Commutes Pn Pn (X * Z) := by
    refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
    · rw [← Matrix.mul_assoc, hOS, hX, reNg_mul, ← Matrix.mul_kronecker_mul, OT, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Zsum, Matrix.sum_mul, hOS]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [reNg_mul, ← Matrix.mul_kronecker_mul, rho_proj_g A PS isoS coS, Matrix.mul_one]
    · rw [← reNg_lact A w]
      have hZl : Z * reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) = reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) * Z := by
        rw [Zsum]
        simp only [Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, lact_rho_comm (Y := S) hρS (xΘN y y')]
      have hXl : X * reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) = reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) * X := by
        rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          (hT.2 w hw).1]
      rw [Matrix.mul_assoc, hZl, ← Matrix.mul_assoc, hXl, Matrix.mul_assoc]
    · rw [hρ w hw]
      have hZr : Z * rhoPass A Pn w = rhoPass A Pn w * Z := by
        rw [hρt, hZ, strTg_mul A PS coS _ _ (proj_rho_g A PY isoY coY w), strTg_mul A PS coS _ _ OΘ]
        congr 1
        rw [← hρY w hw]; exact (hΘ.2 w hw).2
      rw [Matrix.mul_assoc, hZr, ← Matrix.mul_assoc, X_rho w hw, Matrix.mul_assoc]
  refine ⟨hcommS, ΘSidem, ?_⟩
  have hcommT : A.Commutes PS PS T := hT
  have hsplit : ∀ b c, pairProj W Pn (X * Z) b c =
      ∑ d, reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS (pairProj W PY Θ d c) := by
    intro b c
    set L := A.lact (Y := S × Y) (W.z b)
    set R := rhoPass A Pn (W.z c) with hR
    set E : W.B → Matrix (K × (S × Y)) (K × (S × Y)) ℂ := fun d =>
      reNg (rhoPass A PS (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) with hE
    have hRs : R = strTg PS (rhoPass A PY (W.z c)) := hρt _
    have hEs : ∀ d, E d = strTg PS (A.lact (Y := Y) (W.z d)) := by
      intro d
      change _ = strTg PS (leftMulM A.m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ))
      rw [z_central W d]
      exact (strTg_rm_kron A PS (W.z d) 1).symm
    have Xsum : X = ∑ d, X * E d := by
      have h1 : ∑ d, E d = reNg ((A.O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [hE]
        rw [← reNg_sum, ← StepsNumbering.numSum_kron, ← rho_sum, sum_z W, rho_unit isoS coS]
      rw [← Matrix.mul_sum, h1, hX, reNg_mul, ← Matrix.mul_kronecker_mul, TO, Matrix.one_mul]
    have f1 : R * X = X * R := (X_rho _ (z_inN W c)).symm
    have lactO : ∀ d, (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * A.lact (Y := Y) (W.z d) = A.lact (W.z d) := by
      intro d
      change _ * (leftMulM A.m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_leftMulM]
      rfl
    have f2 : ∀ d, R * E d = E d * R := by
      intro d
      rw [hRs, hEs, strTg_mul A PS coS _ _ (lactO d), strTg_mul A PS coS _ _ (proj_rho_g A PY isoY coY _)]
      congr 1
      exact (lact_rho_comm (Y := Y) hρY (z_inN W c)).symm
    have f3 : ∀ d, X * E d = E d * X := by
      intro d
      rw [hX, hE, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        T_rho _ (z_inN W d)]
    have f4 : ∀ d, E d * E d = E d := by
      intro d
      rw [hE, reNg_mul, ← Matrix.mul_kronecker_mul, rho_z_idem W coS d, Matrix.one_mul]
    have term : ∀ d, L * R * (X * E d * Z) =
        reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS (pairProj W PY Θ d c) := by
      intro d
      have left : reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) = L * E d * X := by
        unfold pairProj
        rw [show L = reNg (A.lact (Y := S) (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) from (reNg_lact A _).symm]
        show _ = reNg (A.lact (Y := S) (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          reNg (rhoPass A PS (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) * reNg (T ⊗ₖ (1 : Matrix Y Y ℂ))
        rw [reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.one_mul]
      have right : strTg PS (pairProj W PY Θ d c) = E d * R * Z := by
        unfold pairProj
        have s1 : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * (rhoPass A PY (W.z c) * Θ) = rhoPass A PY (W.z c) * Θ := by
          rw [← Matrix.mul_assoc, proj_rho_g A PY isoY coY]
        rw [Matrix.mul_assoc, ← strTg_mul A PS coS _ _ s1, ← strTg_mul A PS coS _ _ OΘ, ← hEs, ← hRs,
          hZ, Matrix.mul_assoc]
      rw [left, right]
      calc L * R * (X * E d * Z) = L * (R * X) * E d * Z := by simp only [Matrix.mul_assoc]
        _ = L * X * (R * E d) * Z := by rw [f1]; simp only [Matrix.mul_assoc]
        _ = L * X * (E d * E d) * R * Z := by rw [f2, f4]; simp only [Matrix.mul_assoc]
        _ = L * (X * E d) * E d * R * Z := by simp only [Matrix.mul_assoc]
        _ = L * E d * X * (E d * R * Z) := by rw [f3]; simp only [Matrix.mul_assoc]
    change L * R * (X * Z) = _
    rw [Xsum, Finset.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun d _ => term d
  -- the trace of each term
  have rho_comm_S : ∀ d w, A.InNum w → rhoPass A PS (W.z d) * rhoPass A PS w =
      rhoPass A PS w * rhoPass A PS (W.z d) := by
    intro d w _
    rw [rho_mul coS, rho_mul coS, zUnit_comm W d]
  have PS_rho : ∀ w, ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) * PS = PS * rhoPass A PS w := by
    intro w
    unfold rhoPass
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, coS, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_rightMulM]
  have rho_PSH : ∀ w, PSᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM A.m w) = rhoPass A PS w * PSᴴ := by
    intro w
    unfold rhoPass
    rw [Matrix.mul_assoc, coS, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.rightMulM_O]
  have projPS : ((1 : Matrix S S ℂ) ⊗ₖ A.O) * PS = PS * (A.O ⊗ₖ (1 : Matrix S S ℂ)) := by
    rw [← coS, Matrix.mul_assoc, isoS]
  have PSHproj : PSᴴ * ((1 : Matrix S S ℂ) ⊗ₖ A.O) = (A.O ⊗ₖ (1 : Matrix S S ℂ)) * PSᴴ := by
    have h := congrArg Matrix.conjTranspose projPS
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj] using h
  have hterm : ∀ b c d, (reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) *
      strTg PS (pairProj W PY Θ d c)).trace =
        (W.size b : ℂ) * W.size c * (cornerRank W PS T b d * cornerRank W PY Θ d c) := by
    intro b c d
    rw [trace_term]
    set Ad := pairProj W PS T b d with hAd
    set Bd := pairProj W PY Θ d c with hBd
    have lactSO : (A.O ⊗ₖ (1 : Matrix S S ℂ)) * A.lact (Y := S) (W.z b) = A.lact (W.z b) := by
      change _ * (leftMulM A.m (W.z b) ⊗ₖ (1 : Matrix S S ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_leftMulM]; rfl
    have lactYO : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * A.lact (Y := Y) (W.z d) = A.lact (W.z d) := by
      change _ * (leftMulM A.m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_leftMulM]; rfl
    have Ad_rho : ∀ w, A.InNum w → Ad * rhoPass A PS w = rhoPass A PS w * Ad := by
      intro w hw
      rw [hAd]; unfold pairProj
      calc A.lact (W.z b) * rhoPass A PS (W.z d) * T * rhoPass A PS w
          = A.lact (W.z b) * (rhoPass A PS (W.z d) * rhoPass A PS w) * T := by
            rw [Matrix.mul_assoc _ T, T_rho w hw]; simp only [Matrix.mul_assoc]
        _ = (A.lact (W.z b) * rhoPass A PS w) * rhoPass A PS (W.z d) * T := by
            rw [rho_comm_S d w hw]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [lact_rho_comm (Y := S) hρS hw]; simp only [Matrix.mul_assoc]
    have AdO : Ad * (A.O ⊗ₖ (1 : Matrix S S ℂ)) = Ad := by
      rw [hAd]; unfold pairProj; rw [Matrix.mul_assoc, TO]
    have OAd : (A.O ⊗ₖ (1 : Matrix S S ℂ)) * Ad = Ad := by
      rw [hAd]; unfold pairProj; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lactSO]
    have Ad_rhod : Ad * rhoPass A PS (W.z d) = Ad := by
      rw [Ad_rho _ (z_inN W d), hAd]; unfold pairProj
      rw [show rhoPass A PS (W.z d) * (A.lact (W.z b) * rhoPass A PS (W.z d) * T) =
          A.lact (W.z b) * (rhoPass A PS (W.z d) * rhoPass A PS (W.z d)) * T by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← lact_rho_comm (Y := S) hρS (z_inN W d)]
        simp only [Matrix.mul_assoc], rho_z_idem W coS d]
    set g := ptrS (PS * Ad * PSᴴ) with hg
    set bb := ptrY Bd with hbb
    have g_comm : ∀ w, A.InNum w → g * rightMulM A.m w = rightMulM A.m w * g := by
      intro w hw
      rw [hg, ← ptrS_mul_one_kron, ← ptrS_one_kron_mul]
      congr 1
      rw [Matrix.mul_assoc, rho_PSH, ← Matrix.mul_assoc, Matrix.mul_assoc PS, Ad_rho w hw,
        ← Matrix.mul_assoc, ← PS_rho]
      simp only [Matrix.mul_assoc]
    have gL : A.O * g = g := by
      rw [hg, ← ptrS_one_kron_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projPS, Matrix.mul_assoc PS, OAd]
    have gR : g * A.O = g := by
      rw [hg, ← ptrS_mul_one_kron, Matrix.mul_assoc, PSHproj, ← Matrix.mul_assoc, Matrix.mul_assoc PS, AdO]
    obtain ⟨γN, hγ⟩ := eq_lm_of_commute_rm A g gL gR g_comm
    have g_d : g * rightMulM A.m (W.z d) = g := by
      rw [hg, ← ptrS_mul_one_kron, Matrix.mul_assoc, rho_PSH, ← Matrix.mul_assoc, Matrix.mul_assoc PS,
        Ad_rhod]
    have hγd : A.mul (g *ᵥ A.u) (W.z d) = g *ᵥ A.u := by
      have := congrArg (fun M => M *ᵥ A.u) g_d
      rw [← Matrix.mulVec_mulVec, rmul_vec, unit_mul_of_inNum A (z_inN W d)] at this
      rw [hγ] at this
      rw [lmul_vec] at this
      conv_rhs => rw [hγ, lmul_vec, mul_unit_of_inNum A γN]
      exact this.trans (by rw [lmul_vec, mul_unit_of_inNum A γN])
    -- the second factor
    have Bd_lact : ∀ w, A.InNum w → Bd * A.lact w = A.lact w * Bd := by
      intro w hw
      rw [hBd]; unfold pairProj
      have l1 : A.lact (Y := Y) w * A.lact (W.z d) = A.lact (W.z d) * A.lact w := by
        rw [lact_mul, lact_mul, zUnit_comm W d]
      calc A.lact (W.z d) * rhoPass A PY (W.z c) * Θ * A.lact w
          = A.lact (W.z d) * rhoPass A PY (W.z c) * (A.lact w * Θ) := by
            rw [Matrix.mul_assoc _ Θ, (hΘ.2 w hw).1]
        _ = A.lact (W.z d) * (rhoPass A PY (W.z c) * A.lact w) * Θ := by simp only [Matrix.mul_assoc]
        _ = (A.lact (W.z d) * A.lact w) * rhoPass A PY (W.z c) * Θ := by
            rw [← lact_rho_comm (Y := Y) hρY (z_inN W c)]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← l1]; simp only [Matrix.mul_assoc]
    have OBd : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Bd = Bd := by
      rw [hBd]; unfold pairProj; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lactYO]
    have BdO : Bd * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Bd := by
      rw [hBd]; unfold pairProj; rw [Matrix.mul_assoc, ΘO]
    have b_comm : ∀ w, A.InNum w → bb * leftMulM A.m w = leftMulM A.m w * bb := by
      intro w hw
      rw [hbb, ← ptrY_mul_kron_one, ← ptrY_kron_one_mul]
      exact congrArg ptrY (Bd_lact w hw)
    have bL : A.O * bb = bb := by rw [hbb, ← ptrY_kron_one_mul, OBd]
    have bR : bb * A.O = bb := by rw [hbb, ← ptrY_mul_kron_one, BdO]
    obtain ⟨βN, hβ⟩ := eq_rm_of_commute_lm A bb bL bR b_comm
    have b_d : leftMulM A.m (W.z d) * bb = bb := by
      rw [hbb, ← ptrY_kron_one_mul]
      congr 1
      rw [hBd]; unfold pairProj
      change A.lact (W.z d) * (A.lact (W.z d) * rhoPass A PY (W.z c) * Θ) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lact_z_idem W d]
    have hβd : A.mul (W.z d) (bb *ᵥ A.u) = bb *ᵥ A.u := by
      have := congrArg (fun M => M *ᵥ A.u) b_d
      rw [← Matrix.mulVec_mulVec, lmul_vec] at this
      exact this
    have key := trace_lm_rm W d γN βN hγd hβd
    rw [← hγ, ← hβ] at key
    have trg : g.trace = (W.size b : ℂ) * W.size d * cornerRank W PS T b d := by
      rw [hg, trace_ptrS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, isoS, Matrix.trace_mul_comm, AdO, hAd,
        trace_pairProj_cr W coS hρS hcommT Tidem]
    have trb : bb.trace = (W.size d : ℂ) * W.size c * cornerRank W PY Θ d c := by
      rw [hbb, trace_ptrY, hBd, trace_pairProj_cr W coY hρY hΘ Θidem]
    rw [trg, trb] at key
    have hs : (W.size d : ℂ) * W.size d ≠ 0 := by
      have := (W.size_pos d).ne'; exact mul_ne_zero (by exact_mod_cast this) (by exact_mod_cast this)
    apply mul_right_cancel₀ hs
    rw [key]; ring
  intro b c
  have e1 := trace_pairProj_cr W co hρ hcommS ΘSidem b c
  rw [hsplit, Matrix.trace_sum] at e1
  simp only [hterm] at e1
  have hs : (W.size b : ℂ) * W.size c ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (W.size_pos b).ne') (by exact_mod_cast (W.size_pos c).ne')
  rw [← Finset.mul_sum] at e1
  have e2 := mul_left_cancel₀ hs e1
  have e3 : (cornerRank W Pn (X * Z) b c : ℚ) = ∑ d, (cornerRank W PS T b d : ℚ) * cornerRank W PY Θ d c := by
    have : (cornerRank W Pn (X * Z) b c) = ∑ d, cornerRank W PS T b d * cornerRank W PY Θ d c := by
      exact_mod_cast e2.symm
    exact_mod_cast this
  rw [pairMult_eq W co hρ hcommS ΘSidem, e3]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pairMult_eq W coS hρS hcommT Tidem, pairMult_eq W coY hρY hΘ Θidem]

end String

/-! ### Bounds for the multiplicities (Lemma 14.38(c)) -/

section Bounds

variable {A} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The multiplicities of a wire with `dim Z` coordinates** are at most `dim Z · δ_b`: in particular a
colour wire with `n` colours has multiplicities at most `n δ` for `δ` the largest size of a summand. -/
theorem pairMult_le_card (W : Wedderburn A) {Pn : Matrix (Z × K) (K × Z) ℂ}
    (iso : Pnᴴ * Pn = A.O ⊗ₖ (1 : Matrix Z Z ℂ)) (coiso : Pn * Pnᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ A.O)
    (hρ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w)
    {Θ : Matrix (K × Z) (K × Z) ℂ} (hcomm : A.Commutes Pn Pn Θ) (Θidem : Θ * Θ = Θ) (b c : W.B) :
    pairMult A W Pn (LinearMap.range Θ.mulVecLin) b c ≤ (Fintype.card Z : ℚ) * W.size b := by
  set e := A.lact (Y := Z) (W.e b (W.i0 b) (W.i0 b))
  have eidem : e * e = e := by
    rw [lact_mul, W.mul_same]
  have eΘ : Θ * e = e * Θ := theta_lact hcomm (W.inN _ _ _)
  have idem : e * Θ * (e * Θ) = e * Θ := by
    rw [show e * Θ * (e * Θ) = e * (Θ * e) * Θ by simp only [Matrix.mul_assoc], eΘ,
      show e * (e * Θ) * Θ = (e * e) * (Θ * Θ) by simp only [Matrix.mul_assoc], eidem, Θidem]
  have count := trace_left_count W iso coiso hρ hcomm Θidem b
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ idem] at count
  have te : (e.rank : ℂ) = (W.size b : ℂ) * Fintype.card Z := by
    rw [← SymPlGH.Core.matrixIdempotent_trace_eq_rank _ eidem]
    change (leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) ⊗ₖ (1 : Matrix Z Z ℂ)).trace = _
    rw [Matrix.trace_kronecker, trace_lmul_corner, Matrix.trace_one]
  have hle : (e * Θ).rank ≤ e.rank := Matrix.rank_mul_le_left _ _
  have hcount : (e * Θ).rank = ∑ c', W.size c' * cornerRank W Pn Θ b c' := by
    exact_mod_cast count
  have hen : e.rank = W.size b * Fintype.card Z := by exact_mod_cast te
  have single : W.size c * cornerRank W Pn Θ b c ≤ W.size b * Fintype.card Z := by
    rw [← hen]
    refine le_trans ?_ (hcount ▸ hle)
    exact Finset.single_le_sum (f := fun c' => W.size c' * cornerRank W Pn Θ b c') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have hcr : cornerRank W Pn Θ b c ≤ W.size b * Fintype.card Z :=
    le_trans (Nat.le_mul_of_pos_left _ (W.size_pos c)) single
  rw [pairMult_eq W coiso hρ hcomm Θidem]
  have : (cornerRank W Pn Θ b c : ℚ) ≤ (W.size b * Fintype.card Z : ℕ) := by exact_mod_cast hcr
  push_cast at this
  linarith [mul_comm (W.size b : ℚ) (Fintype.card Z : ℚ)]

/-- **A string has multiplicities at most `#summands · M · M'`** when its two parts have multiplicities
at most `M` and `M'` (from Lemma 14.38(b)). -/
theorem string_mult_le {B : Type} [Fintype B] (mS : B → B → ℚ) (mT mΘ : B → B → ℚ)
    (formula : ∀ b c, mS b c = ∑ d, mT b d * mΘ d c) {M M' : ℚ} (hT0 : ∀ b d, 0 ≤ mT b d)
    (hΘ0 : ∀ d c, 0 ≤ mΘ d c) (hT : ∀ b d, mT b d ≤ M) (hΘ : ∀ d c, mΘ d c ≤ M') (b c : B) :
    mS b c ≤ Fintype.card B * (M * M') := by
  rw [formula]
  calc ∑ d, mT b d * mΘ d c ≤ ∑ _d : B, M * M' := Finset.sum_le_sum fun d _ =>
        mul_le_mul (hT b d) (hΘ d c) (hΘ0 d c) (le_trans (hT0 b d) (hT b d))
    _ = _ := by simp

/-- **A numbered letter does not raise the multiplicities**: if the second part has the multiplicities
of a bijection `λ`, the string has the multiplicities of the first part read through `λ`. -/
theorem string_mult_bij {B : Type} [Fintype B] [DecidableEq B] (mS : B → B → ℚ) (mT mΘ : B → B → ℚ)
    (formula : ∀ b c, mS b c = ∑ d, mT b d * mΘ d c) (lam : B ≃ B)
    (hΘ : ∀ d c, mΘ d c = if c = lam d then 1 else 0) (b c : B) : mS b c = mT b (lam.symm c) := by
  rw [formula]
  simp only [hΘ, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (lam.symm c)]
  · simp
  · intro d _ hd; rw [if_neg]; intro h; apply hd; rw [h]; simp
  · simp

end Bounds

section Family

open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsFamilySingle

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

include full in
/-- **Lemma 14.38(b) for carriers of a family of label wires**: for projections `T` on `N ⊗ S` and `Θ`
on `N ⊗ Y` commuting with both actions, `S`, `Y` carriers of the family and `N` its algebra of
numberings, the multiplicity of `(b, c)` in the string `(T ⊗ 1) P_S⁻¹ (1 ⊗ Θ) P_S`, a subspace of
`N ⊗ S ⊗ Y` for the carrier `S ⊗ Y`, is `∑_d m_T(b, d) m_Θ(d, c)`. -/
theorem fam_string_multiplicity (W : Wedderburn (famAlg R)) (PS : F.Carrier S) (P : F.Carrier Y)
    (T : Matrix (Fin k × S) (Fin k × S) ℂ)
    (hT : (famAlg R).Commutes (F.compPass PS sort R.ι) (F.compPass PS sort R.ι) T) (Tidem : T * T = T)
    (Θ : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hΘ : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) Θ) (Θidem : Θ * Θ = Θ) :
    (famAlg R).Commutes (F.compPass (PS.tensor P) sort R.ι) (F.compPass (PS.tensor P) sort R.ι)
        (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) Θ) ∧
      reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) Θ *
          (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) Θ) =
        reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) Θ ∧
      ∀ b c, pairMult (famAlg R) W (F.compPass (PS.tensor P) sort R.ι)
        (LinearMap.range (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) Θ).mulVecLin) b c =
          ∑ d, pairMult (famAlg R) W (F.compPass PS sort R.ι) (LinearMap.range T.mulVecLin) b d *
            pairMult (famAlg R) W (F.compPass P sort R.ι) (LinearMap.range Θ.mulVecLin) d c := by
  let LS := famPass R full PS
  let LY := famPass R full P
  let LT := famPass R full (PS.tensor P)
  have ct : F.compPass (PS.tensor P) sort R.ι =
      successiveCarrierPassage (F.compPass PS sort R.ι) (F.compPass P sort R.ι) := CodeFamily.compPass_tensor R PS P
  have iso := LT.iso
  have co := LT.coiso
  change (F.compPass (PS.tensor P) sort R.ι)ᴴ * F.compPass (PS.tensor P) sort R.ι = _ at iso
  change F.compPass (PS.tensor P) sort R.ι * (F.compPass (PS.tensor P) sort R.ι)ᴴ = _ at co
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract (F.compPass (PS.tensor P) sort R.ι) w =
      rhoPass (famAlg R) (F.compPass (PS.tensor P) sort R.ι) w := fun w _ => fam_ract_eq_rho R (PS.tensor P) w
  rw [ct] at iso co hρ ⊢
  exact string_multiplicity W (F.compPass PS sort R.ι) (F.compPass P sort R.ι)
    LS.iso LS.coiso LY.iso LY.coiso iso co (fun w _ => fam_ract_eq_rho R PS w)
    (fun w _ => fam_ract_eq_rho R P w) hρ T hT Tidem Θ hΘ Θidem

end Family

end SymPlGH.Paper.StepsNumberedMultiplicities
