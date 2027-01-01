module

public import SymPlGH.Hardness.Ordinary.DiamondPump
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

attribute [local simp] Function.swap

/-!
# Domination of a rank-one indicator by a positive semidefinite matrix

Tools for the ratio count of Lemma 36.3: a nonnegative positive semidefinite
binary `B` dominates `ε 1_T 1_Tᵀ` for a twin class `T`, which is what the
count of `exists_distinctRows` needs (a positive definite twin quotient).

* `psd_bilin_sq_le`: Cauchy–Schwarz for a positive semidefinite form.
* `dominate_of_classes`: a matrix constant on the products of the classes of
  a partial partition, with diagonal at least one and off-diagonal class
  entries at most `η`, `(number of classes) η ≤ 1/2`, dominates
  `1/2 · 1_t 1_tᵀ` for every class `t`.
* `dominate_of_posDef`: a positive definite matrix dominates a positive
  multiple of `e_x e_xᵀ`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix

variable {n : Type} [Fintype n]

/-- The rank-one indicator matrix `1_S 1_Sᵀ`. -/
def boxInd (S : n → Prop) [DecidablePred S] : Matrix n n ℝ :=
  Matrix.of fun c d => if S c ∧ S d then 1 else 0

/-- The real quadratic form. -/
def qform (M : Matrix n n ℝ) (w : n → ℝ) : ℝ := ∑ u, ∑ v, w u * M u v * w v

/-- The quadratic form is `wᵀ M w`. -/
theorem qform_eq_dot (M : Matrix n n ℝ) (w : n → ℝ) : qform M w = star w ⬝ᵥ (M *ᵥ w) := by
  simp only [qform, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- A symmetric real matrix with nonnegative quadratic form is positive semidefinite. -/
theorem psd_of_qform {M : Matrix n n ℝ} (symm : ∀ u v, M v u = M u v)
    (h : ∀ w, 0 ≤ qform M w) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext u v; simp [Matrix.conjTranspose_apply, symm]
  · rw [← qform_eq_dot]; exact h w

/-- A positive semidefinite matrix has nonnegative quadratic form. -/
theorem qform_nonneg {M : Matrix n n ℝ} (hM : M.PosSemidef) (w : n → ℝ) : 0 ≤ qform M w := by
  rw [qform_eq_dot]; exact hM.dotProduct_mulVec_nonneg w

/-- The quadratic form of the box indicator of `S` is the square of the sum over `S`. -/
theorem qform_boxInd (S : n → Prop) [DecidablePred S] (w : n → ℝ) :
    qform (boxInd S) w = (∑ u ∈ Finset.univ.filter S, w u) ^ 2 := by
  simp only [qform, boxInd, Matrix.of_apply, sq, Finset.sum_mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : S u <;> by_cases hv : S v <;> simp [hu, hv]

/-- The quadratic form is additive in the matrix. -/
theorem qform_sub (M M' : Matrix n n ℝ) (w : n → ℝ) :
    qform (M - M') w = qform M w - qform M' w := by
  simp only [qform, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The quadratic form is homogeneous in the matrix. -/
theorem qform_smul (c : ℝ) (M : Matrix n n ℝ) (w : n → ℝ) : qform (c • M) w = c * qform M w := by
  simp only [qform, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- A sum of `g (cls u) w u` regroups as a sum over classes of `g` times the fibre sums of `w`. -/
theorem sum_fiber_mul {β : Type} [Fintype β] [DecidableEq β] (cls : n → β) (g : β → ℝ)
    (w : n → ℝ) :
    ∑ u, g (cls u) * w u = ∑ o, g o * ∑ u ∈ Finset.univ.filter (fun u => cls u = o), w u := by
  rw [← Finset.sum_fiberwise Finset.univ cls]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.mp hu).2]

/-- **Domination by a matrix constant on classes.** -/
theorem dominate_of_classes {β : Type} [Fintype β] [DecidableEq β] (M : Matrix n n ℝ)
    (cls : n → Option β) (symm : ∀ u v, M v u = M u v)
    (zero : ∀ u v, cls u = none → M u v = 0)
    (const : ∀ u v u' v', cls u = cls u' → cls v = cls v' → M u v = M u' v')
    (diag : ∀ u, cls u ≠ none → 1 ≤ M u u) {η : ℝ} (hη0 : 0 ≤ η)
    (off : ∀ u v, cls u ≠ cls v → |M u v| ≤ η) (hη : (Fintype.card β : ℝ) * η ≤ 1 / 2)
    (t : β) : (M - (1 / 2 : ℝ) • boxInd (fun u => cls u = some t)).PosSemidef := by
  classical
  refine psd_of_qform (fun u v => ?_) fun w => ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, boxInd, Matrix.of_apply, symm, and_comm]
  rw [qform_sub, qform_smul, qform_boxInd]
  set ζ' : Option β → ℝ := fun o => ∑ u ∈ Finset.univ.filter (fun u => cls u = o), w u with hζ'
  -- the class matrix
  let k : Option β → Option β → ℝ := fun o o' =>
    if h : (∃ u, cls u = o) ∧ (∃ v, cls v = o') then M h.1.choose h.2.choose else 0
  have hk : ∀ u v, M u v = k (cls u) (cls v) := by
    intro u v
    have h : (∃ u', cls u' = cls u) ∧ (∃ v', cls v' = cls v) := ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    simp only [k, h]
    exact const u v _ _ h.1.choose_spec.symm h.2.choose_spec.symm
  have hknone : ∀ o', k none o' = 0 := fun o' => by
    simp only [k]
    split_ifs with h
    · exact zero _ _ h.1.choose_spec
    · rfl
  have hknone' : ∀ o, k o none = 0 := fun o => by
    simp only [k]
    split_ifs with h
    · rw [symm]; exact zero _ _ h.2.choose_spec
    · rfl
  have hkdiag : ∀ b, ζ' (some b) ≠ 0 → 1 ≤ k (some b) (some b) := by
    intro b hb
    obtain ⟨u, hu⟩ : ∃ u, cls u = some b := by
      by_contra h; push Not at h
      exact hb (Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2 (h u))
    rw [← hu, ← hk]
    exact diag u (by rw [hu]; simp)
  have hkoff : ∀ b b', b ≠ b' → |k (some b) (some b')| ≤ η := by
    intro b b' hbb
    simp only [k]
    split_ifs with h
    · exact off _ _ (by rw [h.1.choose_spec, h.2.choose_spec]; simpa using hbb)
    · simpa using hη0
  -- the form over classes
  have F2 : qform M w = ∑ b, ζ' (some b) * ∑ b', k (some b) (some b') * ζ' (some b') := by
    unfold qform
    have e1 : ∀ u, ∑ v, w u * M u v * w v = w u * ∑ o', k (cls u) o' * ζ' o' := by
      intro u
      simp_rw [hk u, mul_assoc, ← Finset.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      exact sum_fiber_mul cls (fun o' => k (cls u) o') w
    simp_rw [e1]
    have e2 := sum_fiber_mul cls (fun o => ∑ o', k o o' * ζ' o') w
    simp_rw [mul_comm (w _)] at e2 ⊢
    rw [e2, Fintype.sum_option]
    simp only [hknone, zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_option, hknone',
      zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  -- the estimate
  have row : ∀ b, ζ' (some b) ^ 2 - η * |ζ' (some b)| * ∑ b', |ζ' (some b')| ≤ ζ' (some b) * ∑ b', k (some b) (some b') * ζ' (some b') := by
    intro b
    have hsplit : ζ' (some b) * ∑ b', k (some b) (some b') * ζ' (some b') =
        ζ' (some b) * (k (some b) (some b) * ζ' (some b)) +
          ζ' (some b) * ∑ b' ∈ Finset.univ.erase b, k (some b) (some b') * ζ' (some b') := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), mul_add]
    rw [hsplit]
    have hd : ζ' (some b) ^ 2 ≤ ζ' (some b) * (k (some b) (some b) * ζ' (some b)) := by
      by_cases h0 : ζ' (some b) = 0
      · simp [h0]
      · have := hkdiag b h0
        nlinarith [sq_nonneg (ζ' (some b))]
    have hrest : |ζ' (some b) * ∑ b' ∈ Finset.univ.erase b, k (some b) (some b') * ζ' (some b')| ≤
        η * |ζ' (some b)| * ∑ b', |ζ' (some b')| := by
      rw [abs_mul, mul_assoc, mul_comm η, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ b' ∈ Finset.univ.erase b, k (some b) (some b') * ζ' (some b')|
          ≤ ∑ b' ∈ Finset.univ.erase b, |k (some b) (some b') * ζ' (some b')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b' ∈ Finset.univ.erase b, η * |ζ' (some b')| := Finset.sum_le_sum fun b' hb' => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hkoff b b' (Finset.ne_of_mem_erase hb').symm)
              (abs_nonneg _)
        _ ≤ ∑ b', η * |ζ' (some b')| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => mul_nonneg hη0 (abs_nonneg _))
        _ = (∑ b', |ζ' (some b')|) * η := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have := neg_abs_le (ζ' (some b) * ∑ b' ∈ Finset.univ.erase b, k (some b) (some b') * ζ' (some b'))
    linarith
  have total : ∑ b, ζ' (some b) ^ 2 - η * (∑ b, |ζ' (some b)|) ^ 2 ≤ qform M w := by
    rw [F2]
    have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => row b
    rw [Finset.sum_sub_distrib] at this
    have e : ∑ b, η * |ζ' (some b)| * ∑ b', |ζ' (some b')| = η * (∑ b, |ζ' (some b)|) ^ 2 := by
      rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [e] at this
    exact this
  have cs : (∑ b, |ζ' (some b)|) ^ 2 ≤ (Fintype.card β : ℝ) * ∑ b, ζ' (some b) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => |ζ' (some b)|)
    simpa [sq_abs] using this
  have ht : ζ' (some t) ^ 2 ≤ ∑ b, ζ' (some b) ^ 2 :=
    Finset.single_le_sum (f := fun b => ζ' (some b) ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ t)
  have hsum : 0 ≤ ∑ b, ζ' (some b) ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have : η * (∑ b, |ζ' (some b)|) ^ 2 ≤ 1 / 2 * ∑ b, ζ' (some b) ^ 2 := by
    calc η * (∑ b, |ζ' (some b)|) ^ 2 ≤ η * ((Fintype.card β : ℝ) * ∑ b, ζ' (some b) ^ 2) :=
          mul_le_mul_of_nonneg_left cs hη0
      _ = ((Fintype.card β : ℝ) * η) * ∑ b, ζ' (some b) ^ 2 := by ring
      _ ≤ 1 / 2 * ∑ b, ζ' (some b) ^ 2 := mul_le_mul_of_nonneg_right hη hsum
  have hζt : (∑ u ∈ Finset.univ.filter (fun u => cls u = some t), w u) = ζ' (some t) := rfl
  rw [hζt]
  linarith

/-- **Cauchy–Schwarz for a positive semidefinite form.** -/
theorem psd_bilin_sq_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (w z : n → ℝ) :
    (∑ u, ∑ v, w u * M u v * z v) ^ 2 ≤ qform M w * qform M z := by
  have symm : ∀ u v, M v u = M u v := fun u v => psd_symm hM u v
  set A := qform M w
  set B := ∑ u, ∑ v, w u * M u v * z v
  set D := qform M z
  have key : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * D := by
    intro t
    have := qform_nonneg hM (fun u => w u - t * z u)
    have e : qform M (fun u => w u - t * z u) = A - 2 * t * B + t ^ 2 * D := by
      simp only [qform, A, B, D]
      have hBs : ∑ u, ∑ v, z u * M u v * w v = ∑ u, ∑ v, w u * M u v * z v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [symm]; ring
      have expand : ∑ u, ∑ v, (w u - t * z u) * M u v * (w v - t * z v) =
          ∑ u, ∑ v, w u * M u v * w v - t * ∑ u, ∑ v, w u * M u v * z v -
            t * ∑ u, ∑ v, z u * M u v * w v + t ^ 2 * ∑ u, ∑ v, z u * M u v * z v := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        ring
      rw [expand, hBs]; ring
    linarith
  have hD : 0 ≤ D := qform_nonneg hM z
  by_cases hD0 : D = 0
  · have : B = 0 := by
      by_contra hB
      have h1 := key ((A + 1) / (2 * B))
      rw [hD0] at h1
      have e : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
    rw [this, hD0]; simp
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    have h := key (B / D)
    field_simp at h
    nlinarith [h]

variable [DecidableEq n] in
/-- **A positive definite matrix dominates `ε e_x e_xᵀ`** (with `z = M⁻¹ e_x`). -/
theorem dominate_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) (x : n) :
    ∃ ε : ℝ, 0 < ε ∧ (M - ε • boxInd (fun u => u = x)).PosSemidef := by
  have hdet : IsUnit M.det := (hM.det_pos).ne'.isUnit
  set z : n → ℝ := M⁻¹ *ᵥ Pi.single x 1
  have hz : M *ᵥ z = Pi.single x 1 := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hzx : ∀ w : n → ℝ, ∑ u, ∑ v, w u * M u v * z v = w x := by
    intro w
    have : ∀ u, ∑ v, w u * M u v * z v = w u * (M *ᵥ z) u := fun u => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp_rw [this, hz]
    simp [Pi.single_apply]
  set D := qform M z
  have hD : 0 < D := by
    have hz0 : z ≠ 0 := by
      intro h0; have := congrFun hz x; simp [h0] at this
    show 0 < qform M z
    rw [qform_eq_dot]
    have := hM.dotProduct_mulVec_pos hz0
    simpa using this
  refine ⟨1 / D, by positivity, ?_⟩
  refine psd_of_qform (fun u v => ?_) fun w => ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, boxInd, Matrix.of_apply, psd_symm hM.posSemidef,
      and_comm]
  rw [qform_sub, qform_smul, qform_boxInd]
  have hcs := psd_bilin_sq_le hM.posSemidef w z
  rw [hzx] at hcs
  have hs : (∑ u ∈ Finset.univ.filter (fun u => u = x), w u) = w x := by
    rw [Finset.sum_filter]; simp
  rw [hs]
  rw [div_mul_eq_mul_div, one_mul, sub_nonneg, div_le_iff₀ hD]
  linarith

end SymPlGH.Hardness.Ordinary
