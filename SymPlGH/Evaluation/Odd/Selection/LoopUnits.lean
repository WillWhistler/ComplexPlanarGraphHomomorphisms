module

public import SymPlGH.Evaluation.Odd.Selection.Loops

/-!
# Unitary loops and their commutation scalar (Lemma 15.17)

Lemma 15.17 (the homogeneous products of the loops are unitary) and the
commutativity of the comparison code in Lemma 15.17.

* `stab_iff`: the stabiliser `H_a = {g : σ_g a = a}` does not depend on the block (the blocks
  form one orbit of the abelian group `G`);
* `loopUnit a g`: for `g ∈ H` a unitary of `p_a S` spanning `L_{ag}` (`loopUnit_gram`,
  `loop_eq_smul_loopUnit`);
* `loops_commutation`: for nonzero `x ∈ L_{ag}`, `y ∈ L_{ah}`, `x' ∈ L_{b,-g}`, `y' ∈ L_{b,-h}`,
  `x y = β y x` and `y' x' = β' x' y'` with `β β' = 1`. The scalar `β` is unimodular, does not
  depend on the choice of the loops, is carried from the block `a` to `σ_k a` by the moves `θ_k`,
  and so is the same on every block; the loops of `-g`, `-h` give its conjugate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

/-- The stabiliser of a block does not depend on the block. -/
theorem stab_iff (hfac : A.Factor) (g : A.G) (a b : Fin A.vacuumChart.r) :
    A.blockMove g a = a ↔ A.blockMove g b = b := by
  have key : ∀ a b : Fin A.vacuumChart.r, A.blockMove g a = a → A.blockMove g b = b := by
    intro a b ha
    obtain ⟨k, rfl⟩ := A.blockMove_surjective hfac a b
    rw [blockMove_add, add_comm, ← blockMove_add, ha]
  exact ⟨key a b, key b a⟩

/-- The trace of `xᴴ x` is the sum of squared moduli of the entries of `x`. -/
theorem trace_conjTranspose_mul_self_real (x : Matrix A.ι A.ι ℂ) :
    (xᴴ * x).trace = ((∑ i, ∑ j, ‖x i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (x i j)

/-- The Gram scalar of a nonzero loop is a positive real. -/
theorem loop_gram_pos {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ xᴴ * x = (t : ℂ) • A.blockUnit a ∧ x * xᴴ = (t : ℂ) • A.blockUnit a := by
  obtain ⟨t, h1, h2, h0⟩ := loop_gram hx
  set N : ℝ := ∑ i, ∑ j, ‖x i j‖ ^ 2
  have Npos : 0 < N := by
    rcases (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖x i j‖ :
      0 ≤ N).lt_or_eq with h | h
    · exact h
    · exfalso; apply hx0
      apply (trace_conjTranspose_mul_self_eq_zero_iff (A := x)).mp
      rw [trace_conjTranspose_mul_self_real, ← h, Complex.ofReal_zero]
  have mdpos : (0 : ℝ) < (A.vacuumChart.m a * A.vacuumChart.d a : ℕ) := by
    exact_mod_cast Nat.mul_pos (A.vacuumChart.m_pos a) (A.vacuumChart.d_pos a)
  have tr := congrArg trace h1
  rw [trace_conjTranspose_mul_self_real, trace_smul, trace_blockUnit, smul_eq_mul] at tr
  have trN : (N : ℂ) = t * ((A.vacuumChart.m a : ℂ) * (A.vacuumChart.d a : ℂ)) := by
    exact tr
  have tt : t = ((N / (A.vacuumChart.m a * A.vacuumChart.d a : ℕ) : ℝ) : ℂ) := by
    have hne : (A.vacuumChart.m a : ℂ) * (A.vacuumChart.d a : ℂ) ≠ 0 := by
      have := mdpos.ne'
      push_cast at this
      exact_mod_cast this
    push_cast
    rw [trN, mul_div_assoc, div_self hne, mul_one]
  refine ⟨N / (A.vacuumChart.m a * A.vacuumChart.d a : ℕ), div_pos Npos mdpos, ?_, ?_⟩
  · rw [h1, tt]
  · rw [h2, tt]

open Classical in
/-- A unitary of `p_a S` spanning `L_{ag}` for `g ∈ H`, zero otherwise. -/
def loopUnit (a : Fin A.vacuumChart.r) (g : A.G) : Matrix A.ι A.ι ℂ :=
  if h : A.blockMove g a = a then
    let x := Classical.choose (exists_loop_ne_zero h)
    let t := Classical.choose (loop_gram_pos (Classical.choose_spec (exists_loop_ne_zero h)).1
      (Classical.choose_spec (exists_loop_ne_zero h)).2)
    (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x
  else 0

/-- For a grade fixing the block, the loop unit is a loop and a partial isometry on the block unit. -/
theorem loopUnit_spec {a : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a = a) :
    A.loopUnit a g ∈ A.loop a g ∧ (A.loopUnit a g)ᴴ * A.loopUnit a g = A.blockUnit a ∧
      A.loopUnit a g * (A.loopUnit a g)ᴴ = A.blockUnit a := by
  have hx := Classical.choose_spec (exists_loop_ne_zero h)
  have ht := Classical.choose_spec (loop_gram_pos hx.1 hx.2)
  set x := Classical.choose (exists_loop_ne_zero h)
  set t := Classical.choose (loop_gram_pos hx.1 hx.2)
  have e : A.loopUnit a g = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x := by
    simp only [loopUnit, h, ↓reduceDIte]; rfl
  have st : (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    have : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt ht.1.le, inv_mul_cancel₀ ht.1.ne']
    exact_mod_cast this
  have star_c : star ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  refine ⟨e ▸ (A.loop a g).smul_mem _ hx.1, ?_, ?_⟩
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.1, smul_smul,
      st, one_smul]
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.2, smul_smul,
      st, one_smul]

/-- The loop units are loops. -/
theorem loopUnit_mem (a : Fin A.vacuumChart.r) (g : A.G) : A.loopUnit a g ∈ A.loop a g := by
  by_cases h : A.blockMove g a = a
  · exact (loopUnit_spec h).1
  · simp only [loopUnit, h, ↓reduceDIte]; exact (A.loop a g).zero_mem

/-- The loop unit of a grade fixing the block is nonzero. -/
theorem loopUnit_ne_zero {a : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a = a) :
    A.loopUnit a g ≠ 0 := by
  intro h0
  have := (loopUnit_spec h).2.1
  rw [h0, conjTranspose_zero, zero_mul] at this
  exact A.blockUnit_ne_zero a this.symm

/-- The loop unit of a grade moving the block is zero. -/
theorem loopUnit_eq_zero {a : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a ≠ a) :
    A.loopUnit a g = 0 := by
  simp only [loopUnit, h, ↓reduceDIte]

/-- Every loop is a scalar multiple of the loop unit. -/
theorem loop_eq_smul_loopUnit {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) : ∃ s : ℂ, x = s • A.loopUnit a g := by
  by_cases h : A.blockMove g a = a
  · exact loop_eq_smul (loopUnit_mem a g) (loopUnit_ne_zero h) hx
  · exact ⟨0, by rw [zero_smul, loop_eq_zero h hx]⟩

/-! ### The commutation scalar -/

/-- If `xᴴ x` and `yᴴ y` are multiples of a block unit, so is the Gram of `x y`, with the product
    scalar. -/
theorem loop_mul_gram {a : Fin A.vacuumChart.r} {h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hy : y ∈ A.loop a h) {t t' : ℂ} (hxt : xᴴ * x = t • A.blockUnit a)
    (hyt : yᴴ * y = t' • A.blockUnit a) : (x * y)ᴴ * (x * y) = (t * t') • A.blockUnit a := by
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc xᴴ, hxt, Matrix.smul_mul, Matrix.mul_smul, loop_left hy,
    hyt, smul_smul]

/-- The product of two nonzero loops at the same block is nonzero. -/
theorem loop_mul_ne_zero {a : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨t, h1, _, t0⟩ := loop_gram hx
  obtain ⟨t', h1', _, t0'⟩ := loop_gram hy
  intro h0
  have := loop_mul_gram hy h1 h1'
  rw [h0, conjTranspose_zero, zero_mul] at this
  rcases smul_eq_zero.mp this.symm with h | h
  · exact mul_ne_zero (t0 hx0) (t0' hy0) h
  · exact A.blockUnit_ne_zero a h

/-- `x y = β y x` for nonzero loops. -/
theorem exists_commScalar {a : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ β : ℂ, x * y = β • (y * x) := by
  have hyx := loop_mul_mem hy hx
  have hxy := loop_mul_mem hx hy
  rw [add_comm] at hyx
  exact loop_eq_smul hyx (loop_mul_ne_zero hy hx hy0 hx0) hxy

/-- The commutation scalar is unimodular. -/
theorem commScalar_unimodular {a : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {β : ℂ}
    (hβ : x * y = β • (y * x)) : star β * β = 1 := by
  obtain ⟨t, h1, _, t0⟩ := loop_gram hx
  obtain ⟨t', h1', _, t0'⟩ := loop_gram hy
  have e1 := loop_mul_gram hy h1 h1'
  have e2 := loop_mul_gram hx h1' h1
  rw [hβ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2, smul_smul] at e1
  have e3 : (star β * β * (t' * t) - t * t') • A.blockUnit a = 0 := by rw [sub_smul, e1, sub_self]
  rcases smul_eq_zero.mp e3 with e | e
  · have hp : t * t' ≠ 0 := mul_ne_zero (t0 hx0) (t0' hy0)
    have : (star β * β - 1) * (t * t') = 0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hp)
  · exact absurd e (A.blockUnit_ne_zero a)

/-- The commutation scalar does not depend on the loops chosen in a block. -/
theorem commScalar_unique {a : Fin A.vacuumChart.r} {g h : A.G} {x y x₁ y₁ : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx₁ : x₁ ∈ A.loop a g) (hy₁ : y₁ ∈ A.loop a h) {β β₁ : ℂ}
    (hβ : x * y = β • (y * x)) (hβ₁ : x₁ * y₁ = β₁ • (y₁ * x₁)) (hx₁0 : x₁ ≠ 0) (hy₁0 : y₁ ≠ 0) :
    β = β₁ := by
  obtain ⟨s, rfl⟩ := loop_eq_smul hx hx0 hx₁
  obtain ⟨s', rfl⟩ := loop_eq_smul hy hy0 hy₁
  have s0 : s ≠ 0 := by rintro rfl; exact hx₁0 (zero_smul _ _)
  have s0' : s' ≠ 0 := by rintro rfl; exact hy₁0 (zero_smul _ _)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hβ] at hβ₁
  have e : ((β - β₁) * (s * s')) • (y * x) = 0 := by
    rw [sub_mul, sub_smul, show β * (s * s') = s' * (s * β) by ring, hβ₁, sub_self]
  rcases smul_eq_zero.mp e with e | e
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero s0 s0'))
  · exact absurd e (loop_mul_ne_zero hy hx hy0 hx0)

/-- The moves carry the commutation relation from the block `a` to the block `σ_k a`. -/
theorem commScalar_theta (k : A.G) {a : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) {β : ℂ} (hβ : x * y = β • (y * x)) (hy : y ∈ A.loop a h) :
    (A.split k).theta x * (A.split k).theta y =
      β • ((A.split k).theta y * (A.split k).theta x) := by
  rw [← theta_mul_commutes _ hx.2.2, ← theta_mul_commutes _ hy.2.2, hβ]
  simp only [Grading.Split.theta, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

/-- **(Lemma 15.17), commutativity.** For nonzero `x ∈ L_{ag}`, `y ∈ L_{ah}`, `x' ∈ L_{b,-g}`,
`y' ∈ L_{b,-h}`: `x y = β y x`, `y' x' = β' x' y'` and `β β' = 1`. -/
theorem loops_commutation (hfac : A.Factor) {a b : Fin A.vacuumChart.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) (hx' : x' ∈ A.loop b (-g)) (hy' : y' ∈ A.loop b (-h))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx'0 : x' ≠ 0) (hy'0 : y' ≠ 0) :
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1 := by
  obtain ⟨β, hβ⟩ := exists_commScalar hx hy hx0 hy0
  obtain ⟨β', hβ'⟩ := exists_commScalar hy' hx' hy'0 hx'0
  refine ⟨β, β', hβ, hβ', ?_⟩
  -- the adjoints of `x'`, `y'` lie in `L_{bg}`, `L_{bh}` with scalar `conj β'`
  have hx'' : x'ᴴ ∈ A.loop b g := by have := loop_star_mem hx'; rwa [neg_neg] at this
  have hy'' : y'ᴴ ∈ A.loop b h := by have := loop_star_mem hy'; rwa [neg_neg] at this
  have hx''0 : x'ᴴ ≠ 0 := fun e => hx'0 (by rw [← conjTranspose_conjTranspose x', e, conjTranspose_zero])
  have hy''0 : y'ᴴ ≠ 0 := fun e => hy'0 (by rw [← conjTranspose_conjTranspose y', e, conjTranspose_zero])
  have hβ'' : x'ᴴ * y'ᴴ = star β' • (y'ᴴ * x'ᴴ) := by
    have := congrArg conjTranspose hβ'
    simpa only [conjTranspose_mul, conjTranspose_smul] using this
  -- transport `x`, `y` to the block `b`
  obtain ⟨k, hk⟩ := A.blockMove_surjective hfac a b
  have tx := theta_loop k hx
  have ty := theta_loop k hy
  rw [hk] at tx ty
  have tβ := commScalar_theta k hx hβ hy
  have eq := commScalar_unique tx ty (theta_loop_ne_zero k hx hx0) (theta_loop_ne_zero k hy hy0)
    hx'' hy'' tβ hβ'' hx''0 hy''0
  have unit := commScalar_unimodular hx hy hx0 hy0 hβ
  rw [eq] at unit
  rw [eq, star_star] at *
  rw [mul_comm]
  simpa [eq] using unit

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
