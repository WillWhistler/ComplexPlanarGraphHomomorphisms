module

public import SymPlGH.Paper.Section14StepsOtherColour

/-!
# A displacement wire runs from `u` to `u'` (Section 14.6, Step 4)

Let `𝕄 = W 𝒜` be a displacement wire of the left side (`DisplacementWire`), with the passage `P_{zx}[𝕄]` of its
own colour (`StepsDisplacement.pass`). For odd `u, u'` let the array `κ_{ŷy}` of the right colour, formed with
the exponents `u, u'` (`kap`), carry `𝕄` into itself, with the compressions `R_{ŷy}`, so that
`κ_{ŷy}(X) = R_{ŷy} X` on `𝕄` (the passage of the right colour through `𝕄` formed with the exponents `u, u'`).

* `chart` (14.chart): `δ_x X = ∑_z (P_{zx}[𝕄] X) δ_z` for `X ∈ 𝕄`.
* `col_injective`: the map `F_r : X ⊗ e_z ↦ X δ_z` is injective on `𝕄 ⊗ ℂ^n`.
* `displacement_runsFrom`: **the wire runs from `u` to `u'`**, (14.yb) with `L_{zx} = P_{zx}[𝕄]` and
  `R_{ŷy} = P'_{ŷy}[𝕄]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacementRuns

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  (M : DisplacementWire A)

/-- `δ_x = e_x e_x^*`. -/
abbrev dlt (x : ι) : Matrix ι ι ℂ := Matrix.single x x 1

theorem elt_apply (c : Fin r → ℂ) (u v : ι) : elt M c u v = ∑ g, c g * basis M g u v := by
  simp [elt, Matrix.sum_apply]

/-- `elt` is linear. -/
theorem elt_sum_smul {κ : Type} [Fintype κ] (a : κ → ℂ) (v : κ → Fin r → ℂ) :
    elt M (∑ i, a i • v i) = ∑ i, a i • elt M (v i) := by
  simp only [elt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem mul_dlt_apply (Y : Matrix ι ι ℂ) (z a b : ι) : (Y * dlt z) a b = if b = z then Y a z else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · by_cases h : b = z
    · subst h; simp [Matrix.single_apply]
    · simp [Matrix.single_apply, Ne.symm h, h]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

theorem dlt_mul_apply (Y : Matrix ι ι ℂ) (x a b : ι) : (dlt x * Y) a b = if a = x then Y x b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases h : a = x
    · subst h; simp [Matrix.single_apply]
    · simp [Matrix.single_apply, Ne.symm h, h]
  · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
  · simp

/-- **(14.chart)** `δ_x X = ∑_z (P_{zx}[𝕄] X) δ_z`. -/
theorem chart (x : ι) (c : Fin r → ℂ) :
    dlt x * elt M c = ∑ z, elt M (pass M z x *ᵥ c) * dlt z := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single b (fun z _ hz => by rw [mul_dlt_apply, if_neg (Ne.symm hz)])
    (by simp), mul_dlt_apply, if_pos rfl, dlt_mul_apply, pass_apply_col]

/-- The diagonal entries of a minimal projection are `r⁻¹`. -/
theorem E_diag (g : Fin r) (z : ι) : A.E g z z = (r : ℂ)⁻¹ := by
  rw [A.E_eq, if_pos rfl, ← A.v_abs g z, mul_comm]

/-- `∑_a conj X_h(a, z) X_g(a, z) = [h = g] (r d)⁻¹`. -/
theorem basis_col_inner (h g : Fin r) (z : ι) :
    ∑ a, conj (basis M h a z) * basis M g a z = if h = g then ((r : ℂ) * d)⁻¹ else 0 := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  have herm : (A.E h)ᴴ = A.E h := by
    ext a b
    simp only [conjTranspose_apply]
    exact E_conj h b a
  have prod : ∑ a, conj ((M.W * A.E h) a z) * (M.W * A.E g) a z = (if h = g then A.E h else 0) z z := by
    have e : ((M.W * A.E h)ᴴ * (M.W * A.E g)) z z = ∑ a, conj ((M.W * A.E h) a z) * (M.W * A.E g) a z := by
      rw [Matrix.mul_apply]; rfl
    rw [← e, conjTranspose_mul, herm, Matrix.mul_assoc, ← Matrix.mul_assoc M.Wᴴ, WW, Matrix.one_mul, A.orth]
  simp only [basis, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, conj_sqd]
  have e : ∀ a, (sqd d)⁻¹ * conj ((M.W * A.E h) a z) * ((sqd d)⁻¹ * (M.W * A.E g) a z) =
      (d : ℂ)⁻¹ * (conj ((M.W * A.E h) a z) * (M.W * A.E g) a z) := fun a => by
    rw [← sqd_sq (d := d), mul_inv]; ring
  simp only [e, ← Finset.mul_sum]
  rw [prod]
  split_ifs with hg
  · rw [E_diag, mul_inv]; ring
  · simp

/-- **The map `F_r` is injective**: an element of `𝕄` whose column `z` vanishes is zero. -/
theorem col_zero (c : Fin r → ℂ) (z : ι) (h : ∀ a, elt M c a z = 0) : c = 0 := by
  funext g
  have hz : ∑ a, conj (basis M g a z) * elt M c a z = c g * ((r : ℂ) * d)⁻¹ := by
    simp only [elt_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ g', ∑ a, conj (basis M g a z) * (c g' * basis M g' a z) =
        c g' * (if g = g' then ((r : ℂ) * d)⁻¹ else 0) := fun g' => by
      rw [← basis_col_inner M g g' z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h, mul_zero, Finset.sum_const_zero] at hz
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hd : (d : ℂ) ≠ 0 := by
    have : 0 < d := Fin.pos (A.part z)
    exact_mod_cast this.ne'
  have := hz.symm
  simp only [mul_eq_zero, inv_eq_zero, hr, hd, or_false, false_or] at this
  exact this

/-- **`F_r` is injective on `𝕄 ⊗ ℂ^n`**. -/
theorem col_injective (c c' : ι → Fin r → ℂ)
    (h : ∑ z, elt M (c z) * dlt z = ∑ z, elt M (c' z) * dlt z) : c = c' := by
  have col : ∀ (e : ι → Fin r → ℂ) a z, (∑ w, elt M (e w) * dlt w) a z = elt M (e z) a z := by
    intro e a z
    rw [Matrix.sum_apply, Finset.sum_eq_single z (fun w _ hw => by rw [mul_dlt_apply, if_neg (Ne.symm hw)])
      (by simp), mul_dlt_apply, if_pos rfl]
  funext z
  have hz : c z - c' z = 0 := by
    apply col_zero M (c z - c' z) z
    intro a
    have e1 := col c a z
    have e2 := col c' a z
    rw [h] at e1
    have : elt M (c z - c' z) = elt M (c z) - elt M (c' z) := by
      simp only [elt, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [this, Matrix.sub_apply, ← e1, e2, sub_self]
  exact sub_eq_zero.mp hz

theorem elt_sum {κ : Type} (s : Finset κ) (v : κ → Fin r → ℂ) : elt M (∑ i ∈ s, v i) = ∑ i ∈ s, elt M (v i) := by
  simp only [elt, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem elt_smul (a : ℂ) (v : Fin r → ℂ) : elt M (a • v) = a • elt M v := by
  simp only [elt, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem kap_sum {C : Matrix ι ι ℂ} {u u' : ℤ} (yh y : ι) {κ : Type} (s : Finset κ) (Y : κ → Matrix ι ι ℂ) :
    kap C u u' yh y (∑ i ∈ s, Y i) = ∑ i ∈ s, kap C u u' yh y (Y i) := by
  simp only [kap, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem kap_smul {C : Matrix ι ι ℂ} {u u' : ℤ} (yh y : ι) (a : ℂ) (Y : Matrix ι ι ℂ) :
    kap C u u' yh y (a • Y) = a • kap C u u' yh y Y := by
  simp only [kap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Three sums, the last moved to the front. -/
theorem sum3_last {α β γ' N : Type} [Fintype α] [Fintype β] [Fintype γ'] [AddCommMonoid N]
    (f : α → β → γ' → N) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **A displacement wire runs from `u` to `u'`** (Step 4, `The wire runs from u to u'`): if the array `κ` of
the right colour formed with the exponents `u, u'` carries `𝕄` into itself with the compressions `R_{ŷy}`, then
(14.yb) holds with `L_{zx} = P_{zx}[𝕄]` and `R_{ŷy}`. -/
theorem displacement_runsFrom {C : Matrix ι ι ℂ} {u u' : ℤ} (hu : (pw C u).IsHadamard)
    (hu' : (pw C u').IsHadamard) (R : ι → ι → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ yh y c, kap C u u' yh y (elt M c) = elt M (R yh y *ᵥ c)) :
    RunsFrom C (pass M) R u u' := by
  intro z yh y x
  -- the two sides applied to a vector `c`, at every colour `z₀`
  let V₁ : (Fin r → ℂ) → ι → Fin r → ℂ := fun c z₀ =>
    ∑ x', ∑ y', coef C u x' y' y x • (pass M z₀ x' *ᵥ (R yh y' *ᵥ c))
  let V₂ : (Fin r → ℂ) → ι → Fin r → ℂ := fun c z₀ =>
    ∑ z', ∑ yh', coef C u' z₀ yh yh' z' • (R yh' y *ᵥ (pass M z' x *ᵥ c))
  have key : ∀ c, V₁ c = V₂ c := by
    intro c
    apply col_injective M
    have one : kap C u u' yh y (dlt x * elt M c) = ∑ z₀, elt M (V₁ c z₀) * dlt z₀ := by
      rw [kap_mul hu]
      simp only [kap_diag hu, hR, Finset.sum_mul, Matrix.smul_mul, chart, Finset.smul_sum]
      simp only [V₁, elt_sum, elt_smul, Finset.sum_mul, Matrix.smul_mul]
      rw [Finset.sum_comm, sum3_last]
    have two : kap C u u' yh y (dlt x * elt M c) = ∑ z₀, elt M (V₂ c z₀) * dlt z₀ := by
      rw [chart, kap_sum]
      simp only [kap_mul hu', hR, kap_diag hu', Finset.mul_sum, Matrix.mul_smul]
      simp only [V₂, elt_sum, elt_smul, Finset.sum_mul, Matrix.smul_mul]
      rw [sum3_last]
    rw [← one, ← two]
  ext g g'
  have h := congrFun (congrFun (key (Pi.single g' 1)) z) g
  simp only [V₁, V₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec_mulVec, mulVec_single_one] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [Matrix.col_apply] using h

end SymPlGH.Paper.StepsDisplacementRuns
