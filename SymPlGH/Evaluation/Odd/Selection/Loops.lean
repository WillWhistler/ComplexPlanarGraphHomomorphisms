module

public import SymPlGH.Evaluation.Odd.Selection.BlockDims

/-!
# The loops of a block (Lemma 15.17)

See Lemma 15.17.

At the matching cut the passage of `B_a` through `C_g` acts literally on the matrices, so the
crossed commutant of `X_{ag} = p_a C_g p_a` is the set of its elements commuting with the
vacuum: `loop a g`. Then:

* `loop_eq_bot`: `L_{ag} = 0` unless `σ_g a = a`;
* `loop_mul_mem`, `loop_star_mem`: `L_{ag} L_{ah} ⊆ L_{a,g+h}`, `L_{ag}ᴴ = L_{a,-g}`;
* `loop_zero_eq`: `L_{a0} = ℂ p_a`, the coefficient algebra at `p_a`;
* `exists_loop_ne_zero`: `L_{ag} ≠ 0` for `g ∈ H_a`, from the matrix units of the block;
* `loop_gram`: `xᴴ x = x xᴴ = t p_a` for `x ∈ L_{ag}`, with `t ≠ 0` if `x ≠ 0`;
* `loop_eq_smul`: `L_{ag}` is spanned by any of its nonzero elements: every `L_{ag}`, `g ∈ H_a`,
  is a line spanned by a multiple of a unitary of `p_a S`;
* `theta_loop`: the moves `θ_k` of Lemma 15.17 carry `L_{ag}` into `L_{σ_k a, g}`.

The moves `θ_k` are used here on the commutant of the vacuum, not only on its centre
(`Split.mul_eq_theta_mul_commutes` and the following lemmas, the arguments of `Grades.lean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- `x` commutes with the vacuum. -/
def Commutes (x : Matrix A.ι A.ι ℂ) : Prop := ∀ c ∈ A.part 0, x * c = c * x

variable {A}

/-- Elements commuting with the vacuum are closed under products. -/
theorem Commutes.mul {x y : Matrix A.ι A.ι ℂ} (hx : A.Commutes x) (hy : A.Commutes y) :
    A.Commutes (x * y) := fun c hc => by rw [mul_assoc, hy c hc, ← mul_assoc, hx c hc, mul_assoc]

/-- Elements commuting with the vacuum are closed under adjoints. -/
theorem Commutes.star {x : Matrix A.ι A.ι ℂ} (hx : A.Commutes x) : A.Commutes xᴴ := fun c hc => by
  have hc' : cᴴ ∈ A.part 0 := by have := A.star_mem hc; rwa [neg_zero] at this
  have := congrArg conjTranspose (hx _ hc')
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using this.symm

/-- Elements commuting with the vacuum are closed under scalars. -/
theorem Commutes.smul {x : Matrix A.ι A.ι ℂ} (hx : A.Commutes x) (t : ℂ) : A.Commutes (t • x) :=
  fun c hc => by rw [Matrix.smul_mul, Matrix.mul_smul, hx c hc]

/-- The block units commute with the vacuum. -/
theorem commutes_blockUnit (a : Fin A.vacuumChart.r) : A.Commutes (A.blockUnit a) :=
  (A.blockUnit_central a).2

/-! ### The moves on the commutant of the vacuum -/

/-- `c x = θ_k(x) c` for `c ∈ C_k` and `x` commuting with the vacuum. -/
theorem mul_eq_theta_mul_commutes {k : A.G} (s : A.grading.Split k) {x c : Matrix A.ι A.ι ℂ}
    (hx : A.Commutes x) (hc : c ∈ A.part k) : c * x = s.theta x * c := by
  calc c * x = (∑ j, s.x j * s.y j) * c * x := by rw [s.sum, one_mul]
    _ = ∑ j, s.x j * ((s.y j * c) * x) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    _ = ∑ j, s.x j * (x * (s.y j * c)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx _ (Grading.mem_zero_of (s.y_mem j) hc)]
    _ = s.theta x * c := by
        rw [Grading.Split.theta, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]

/-- On commuting elements, the conjugation `θ` does not depend on the choice of split. -/
theorem theta_indep_commutes {k : A.G} (s t : A.grading.Split k) {x : Matrix A.ι A.ι ℂ}
    (hx : A.Commutes x) : s.theta x = t.theta x := by
  calc s.theta x = s.theta x * ∑ l, t.x l * t.y l := by rw [t.sum, mul_one]
    _ = ∑ l, (s.theta x * t.x l) * t.y l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
    _ = ∑ l, (t.x l * x) * t.y l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_eq_theta_mul_commutes s hx (t.x_mem l)]
    _ = t.theta x := rfl

/-- The conjugation `θ` preserves commuting elements. -/
theorem theta_commutes {k : A.G} (s : A.grading.Split k) {x : Matrix A.ι A.ι ℂ}
    (hx : A.Commutes x) : A.Commutes (s.theta x) := by
  intro c hc
  have z (j l : s.ι) : s.y j * c * s.x l ∈ A.part 0 := by
    have h1 := A.mul_mem (s.y_mem j) hc
    rw [add_zero] at h1
    have h2 := A.mul_mem h1 (s.x_mem l)
    rwa [neg_add_cancel] at h2
  calc s.theta x * c = ∑ j, s.x j * x * s.y j * c * ∑ l, s.x l * s.y l := by
        rw [s.sum]; simp only [mul_one]; rw [Grading.Split.theta, Finset.sum_mul]
    _ = ∑ j, ∑ l, s.x j * (x * (s.y j * c * s.x l)) * s.y l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    _ = ∑ j, ∑ l, s.x j * ((s.y j * c * s.x l) * x) * s.y l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hx _ (z j l)]
    _ = ∑ l, (∑ j, s.x j * s.y j) * (c * (s.x l * x * s.y l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    _ = c * s.theta x := by
        rw [s.sum, Grading.Split.theta, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [one_mul, mul_assoc]

/-- The move of a split is multiplicative on products with a commuting left factor. -/
theorem theta_mul_commutes {k : A.G} (s : A.grading.Split k) {x : Matrix A.ι A.ι ℂ}
    (hx : A.Commutes x) (y : Matrix A.ι A.ι ℂ) : s.theta (x * y) = s.theta x * s.theta y := by
  have z (j l : s.ι) : s.y j * s.x l ∈ A.part 0 := Grading.mem_zero_of (s.y_mem j) (s.x_mem l)
  symm
  calc s.theta x * s.theta y = ∑ j, ∑ l, s.x j * (x * (s.y j * s.x l)) * y * s.y l := by
        rw [Grading.Split.theta, Grading.Split.theta, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    _ = ∑ j, ∑ l, s.x j * ((s.y j * s.x l) * x) * y * s.y l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hx _ (z j l)]
    _ = ∑ l, (∑ j, s.x j * s.y j) * (s.x l * (x * y) * s.y l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    _ = s.theta (x * y) := by
        rw [s.sum, Grading.Split.theta]
        exact Finset.sum_congr rfl fun l _ => by rw [one_mul]

/-- The conjugation `θ` preserves each graded part. -/
theorem theta_mem_part {k g : A.G} (s : A.grading.Split k) {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.part g) : s.theta x ∈ A.part g := by
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := A.mul_mem (A.mul_mem (s.x_mem j) hx) (s.y_mem j)
  rwa [add_comm k g, add_neg_cancel_right] at h

/-- A split of grade zero acts as the identity on commuting elements. -/
theorem theta_zero_commutes (s : A.grading.Split 0) {x : Matrix A.ι A.ι ℂ} (hx : A.Commutes x) :
    s.theta x = x := by
  rw [theta_indep_commutes s (Grading.unitSplit A.grading) hx]
  show (∑ _j : Unit, (1 : Matrix A.ι A.ι ℂ) * x * 1) = x
  simp

/-- On commuting elements the conjugations of grades `-k` and `k` are inverse. -/
theorem theta_neg_theta_commutes (k : A.G) {x : Matrix A.ι A.ι ℂ} (hx : A.Commutes x) :
    (A.split (-k)).theta ((A.split k).theta x) = x := by
  rw [Grading.Split.theta_comp]
  have e : -k + k = 0 := neg_add_cancel k
  have := theta_zero_commutes (e ▸ (A.split (-k)).comp (A.split k)) hx
  convert this using 2
  exact (eqRec_heq _ _).symm

/-! ### The loops -/

variable (A)

/-- The loops `L_{ag}`: the elements of `p_a C_g p_a` commuting with the vacuum. -/
def loop (a : Fin A.vacuumChart.r) (g : A.G) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part g ∧ A.blockUnit a * x * A.blockUnit a = x ∧ A.Commutes x}
  add_mem' {x y} hx hy := ⟨(A.part g).add_mem hx.1 hy.1, by rw [mul_add, add_mul, hx.2.1, hy.2.1],
    fun c hc => by rw [add_mul, mul_add, hx.2.2 c hc, hy.2.2 c hc]⟩
  zero_mem' := ⟨(A.part g).zero_mem, by simp, fun c _ => by simp⟩
  smul_mem' t x hx := ⟨(A.part g).smul_mem t hx.1, by
    rw [Matrix.mul_smul, Matrix.smul_mul, hx.2.1], hx.2.2.smul t⟩

variable {A}

/-- Loops of a block are fixed by its block unit on the left. -/
theorem loop_left {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.loop a g) :
    A.blockUnit a * x = x := by
  rw [← hx.2.1, ← mul_assoc, ← mul_assoc, A.blockUnit_idem]

/-- Loops of a block are fixed by its block unit on the right. -/
theorem loop_right {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.loop a g) :
    x * A.blockUnit a = x := by
  rw [← hx.2.1, mul_assoc, A.blockUnit_idem]

/-- **(Lemma 15.17).** `L_{ag} = 0` unless `σ_g a = a`. -/
theorem loop_eq_zero {a : Fin A.vacuumChart.r} {g : A.G} (hg : A.blockMove g a ≠ a)
    {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.loop a g) : x = 0 := by
  have h := (A.split g).mul_eq_theta_mul (A.blockUnit_central a) hx.1
  rw [theta_blockUnit_eq] at h
  rw [← hx.2.1, mul_assoc, h, ← mul_assoc, A.blockUnit_orth (Ne.symm hg), zero_mul]

/-- Loops multiply with grades adding. -/
theorem loop_mul_mem {a : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hy : y ∈ A.loop a h) : x * y ∈ A.loop a (g + h) :=
  ⟨A.mul_mem hx.1 hy.1, by rw [← mul_assoc, loop_left hx, mul_assoc, loop_right hy],
    hx.2.2.mul hy.2.2⟩

/-- Adjoints of loops are loops of the negative grade. -/
theorem loop_star_mem {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) : xᴴ ∈ A.loop a (-g) :=
  ⟨A.star_mem hx.1, by
    have := congrArg conjTranspose hx.2.1
    simpa only [conjTranspose_mul, A.blockUnit_herm, mul_assoc] using this, hx.2.2.star⟩

/-- **(Lemma 15.17).** `L_{a0} = ℂ p_a`. -/
theorem loop_zero_eq {a : Fin A.vacuumChart.r} {z : Matrix A.ι A.ι ℂ} (hz : z ∈ A.loop a 0) :
    ∃ t : ℂ, z = t • A.blockUnit a := by
  obtain ⟨t, ht⟩ := A.central_eq_sum ⟨hz.1, hz.2.2⟩
  refine ⟨t a, ?_⟩
  rw [← hz.2.1, ht, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, Matrix.smul_mul, A.blockUnit_idem, A.blockUnit_idem]
  · intro b _ hb
    rw [Matrix.mul_smul, A.blockUnit_orth (Ne.symm hb), smul_zero, zero_mul]
  · simp

/-- The matrix unit `E^a_{uv}` of the block `a`. -/
def blockE (a : Fin A.vacuumChart.r) (u v : Fin (A.vacuumChart.d a)) : Matrix A.ι A.ι ℂ :=
  A.blockMap a (single u v 1)

/-- The block matrix units multiply as matrix units. -/
theorem blockE_mul (a : Fin A.vacuumChart.r) (u v w z : Fin (A.vacuumChart.d a)) :
    A.blockE a u v * A.blockE a w z = if v = w then A.blockE a u z else 0 := by
  rw [blockE, blockE, ← blockMap_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]; rfl
  · rw [single_mul_single_of_ne (h := h), map_zero]

/-- The diagonal matrix units of a block sum to its block unit. -/
theorem sum_blockE_diag (a : Fin A.vacuumChart.r) : ∑ u, A.blockE a u u = A.blockUnit a := by
  simp only [blockE, ← map_sum, sum_single_one, blockUnit]

/-- The block map sends a matrix `Y` to the combination of matrix units with coefficients `Y u v`. -/
theorem blockMap_eq_sum (a : Fin A.vacuumChart.r) (Y : Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) :
    A.blockMap a Y = ∑ u, ∑ v, Y u v • A.blockE a u v := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [map_sum, blockE, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- The component `∑_w E_{wu} x E_{vw}`. -/
def blockComponent (a : Fin A.vacuumChart.r) (u v : Fin (A.vacuumChart.d a)) (x : Matrix A.ι A.ι ℂ) :
    Matrix A.ι A.ι ℂ :=
  ∑ w, A.blockE a w u * x * A.blockE a v w

/-- A matrix unit times a block component is the corresponding sandwich of `x` by matrix units. -/
theorem blockE_mul_component (a : Fin A.vacuumChart.r) (s t u v : Fin (A.vacuumChart.d a))
    (x : Matrix A.ι A.ι ℂ) :
    A.blockE a s t * A.blockComponent a u v x = A.blockE a s u * x * A.blockE a v t := by
  rw [blockComponent, Finset.mul_sum, Finset.sum_eq_single t]
  · rw [← mul_assoc, ← mul_assoc, blockE_mul, ite_eq_left rfl]
  · intro w _ hw
    rw [← mul_assoc, ← mul_assoc, blockE_mul, ite_eq_right (Ne.symm hw), zero_mul, zero_mul]
  · simp

/-- A block component times a matrix unit is the corresponding sandwich of `x` by matrix units. -/
theorem component_mul_blockE (a : Fin A.vacuumChart.r) (s t u v : Fin (A.vacuumChart.d a))
    (x : Matrix A.ι A.ι ℂ) :
    A.blockComponent a u v x * A.blockE a s t = A.blockE a s u * x * A.blockE a v t := by
  rw [blockComponent, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [mul_assoc, blockE_mul, ite_eq_left rfl]
  · intro w _ hw
    rw [mul_assoc, blockE_mul, ite_eq_right hw, mul_zero]
  · simp

/-- Each block component of an element commutes. -/
theorem component_commutes (a : Fin A.vacuumChart.r) (u v : Fin (A.vacuumChart.d a))
    (x : Matrix A.ι A.ι ℂ) : A.Commutes (A.blockComponent a u v x) := by
  intro c hc
  obtain ⟨X, rfl⟩ := A.vacuumChart.surj c hc
  rw [rho_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = a
  · subst hb
    rw [blockMap_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, blockE_mul_component, component_mul_blockE]
  · have l : A.blockComponent a u v x * A.blockMap b (X b) = 0 := by
      rw [blockComponent, Finset.sum_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [mul_assoc, show A.blockE a v w * A.blockMap b (X b) = 0 from
        A.blockMap_mul_ne (Ne.symm hb) _ _, mul_zero]
    have r : A.blockMap b (X b) * A.blockComponent a u v x = 0 := by
      rw [blockComponent, Finset.mul_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [← mul_assoc, ← mul_assoc, show A.blockMap b (X b) * A.blockE a w u = 0 from
        A.blockMap_mul_ne hb _ _, zero_mul, zero_mul]
    rw [l, r]

/-- `p_a x p_a = ∑_{uv} E_{uv} x_{uv}`. -/
theorem sum_blockE_component (a : Fin A.vacuumChart.r) (x : Matrix A.ι A.ι ℂ) :
    ∑ u, ∑ v, A.blockE a u v * A.blockComponent a u v x = A.blockUnit a * x * A.blockUnit a := by
  have term (u v : Fin (A.vacuumChart.d a)) :
      A.blockE a u v * A.blockComponent a u v x = A.blockE a u u * x * A.blockE a v v := by
    rw [blockE_mul_component]
  simp only [term, ← Finset.mul_sum, ← Finset.sum_mul, sum_blockE_diag]

/-- **(Lemma 15.17).** `L_{ag} ≠ 0` for `g ∈ H_a`. -/
theorem exists_loop_ne_zero {a : Fin A.vacuumChart.r} {g : A.G} (hg : A.blockMove g a = a) :
    ∃ x ∈ A.loop a g, x ≠ 0 := by
  -- `p_a` commutes with `C_g`
  have comm (c : Matrix A.ι A.ι ℂ) (hc : c ∈ A.part g) : c * A.blockUnit a = A.blockUnit a * c := by
    rw [(A.split g).mul_eq_theta_mul (A.blockUnit_central a) hc, theta_blockUnit_eq, hg]
  let s := A.split g
  -- some `p_a x_j` is nonzero
  have hsum : ∑ j, (A.blockUnit a * s.x j) * (s.y j * A.blockUnit a) = A.blockUnit a := by
    have e : A.blockUnit a * (∑ j, s.x j * s.y j) * A.blockUnit a =
        ∑ j, (A.blockUnit a * s.x j) * (s.y j * A.blockUnit a) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    rw [← e, s.sum, mul_one, A.blockUnit_idem]
  obtain ⟨j, hj⟩ : ∃ j, A.blockUnit a * s.x j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply A.blockUnit_ne_zero a
    rw [← hsum]
    exact Finset.sum_eq_zero fun j _ => by rw [hno j, zero_mul]
  set x := A.blockUnit a * s.x j with hxdef
  have xmem : x ∈ A.part g := by
    have := A.mul_mem (A.blockUnit_mem a) (s.x_mem j); rwa [zero_add] at this
  have xcorner : A.blockUnit a * x * A.blockUnit a = x := by
    rw [hxdef]
    simp only [mul_assoc]
    rw [comm _ (s.x_mem j), ← mul_assoc, ← mul_assoc, A.blockUnit_idem, A.blockUnit_idem]
  -- some component of `x` is nonzero
  obtain ⟨u, v, huv⟩ : ∃ u v, A.blockComponent a u v x ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hj
    rw [← xcorner, ← sum_blockE_component]
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by rw [hno u v, mul_zero]
  refine ⟨A.blockComponent a u v x, ⟨?_, ?_, component_commutes a u v x⟩, huv⟩
  · refine Submodule.sum_mem _ fun w _ => ?_
    have h1 := A.mul_mem (A.blockMap_mem a (single w u 1)) xmem
    rw [zero_add] at h1
    have h2 := A.mul_mem h1 (A.blockMap_mem a (single v w 1))
    rwa [add_zero] at h2
  · rw [blockComponent, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [blockE, blockE, ← mul_assoc, ← mul_assoc, blockUnit_mul_blockMap, ite_eq_left rfl, mul_assoc,
      blockMap_mul_blockUnit, ite_eq_left rfl]

/-- **(Lemma 15.17).** `xᴴ x = x xᴴ = t p_a` on a loop, with `t ≠ 0` for `x ≠ 0`. -/
theorem loop_gram {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.loop a g) :
    ∃ t : ℂ, xᴴ * x = t • A.blockUnit a ∧ x * xᴴ = t • A.blockUnit a ∧ (x ≠ 0 → t ≠ 0) := by
  have h1 : xᴴ * x ∈ A.loop a 0 := by
    have := loop_mul_mem (loop_star_mem hx) hx; rwa [neg_add_cancel] at this
  have h2 : x * xᴴ ∈ A.loop a 0 := by
    have := loop_mul_mem hx (loop_star_mem hx); rwa [add_neg_cancel] at this
  obtain ⟨t, ht⟩ := loop_zero_eq h1
  obtain ⟨t', ht'⟩ := loop_zero_eq h2
  have tr0 : (A.blockUnit a).trace ≠ 0 := by
    rw [trace_blockUnit]
    exact mul_ne_zero (by exact_mod_cast (A.vacuumChart.m_pos a).ne')
      (by exact_mod_cast (A.vacuumChart.d_pos a).ne')
  have tt : t = t' := by
    have e := congrArg trace ht
    rw [trace_mul_comm, ht', trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at e
    exact (mul_right_cancel₀ tr0 e).symm
  refine ⟨t, ht, tt ▸ ht', fun hne h0 => hne ?_⟩
  rw [h0, zero_smul] at ht
  exact (trace_conjTranspose_mul_self_eq_zero_iff (A := x)).mp (by rw [ht, trace_zero])

/-- **(Lemma 15.17).** A loop is spanned by any of its nonzero elements. -/
theorem loop_eq_smul {a : Fin A.vacuumChart.r} {g : A.G} {w x : Matrix A.ι A.ι ℂ}
    (hw : w ∈ A.loop a g) (hw0 : w ≠ 0) (hx : x ∈ A.loop a g) : ∃ s : ℂ, x = s • w := by
  obtain ⟨t, _, ht', t0⟩ := loop_gram hw
  have h : wᴴ * x ∈ A.loop a 0 := by
    have := loop_mul_mem (loop_star_mem hw) hx; rwa [neg_add_cancel] at this
  obtain ⟨s, hs⟩ := loop_zero_eq h
  refine ⟨t⁻¹ * s, ?_⟩
  calc x = A.blockUnit a * x := (loop_left hx).symm
    _ = t⁻¹ • (w * wᴴ) * x := by rw [ht', smul_smul, inv_mul_cancel₀ (t0 hw0), one_smul]
    _ = t⁻¹ • (w * (s • A.blockUnit a)) := by rw [Matrix.smul_mul, mul_assoc, hs]
    _ = (t⁻¹ * s) • w := by rw [Matrix.mul_smul, loop_right hw, smul_smul]

/-- **(Lemma 15.17).** `θ_k` carries `L_{ag}` into `L_{σ_k a, g}`, injectively. -/
theorem theta_loop (k : A.G) {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) : (A.split k).theta x ∈ A.loop (A.blockMove k a) g := by
  refine ⟨theta_mem_part _ hx.1, ?_, theta_commutes _ hx.2.2⟩
  rw [← theta_blockUnit_eq, ← theta_mul_commutes _ (commutes_blockUnit a),
    ← theta_mul_commutes _ ((commutes_blockUnit a).mul hx.2.2), hx.2.1]

/-- The moves of nonzero loops are nonzero. -/
theorem theta_loop_ne_zero (k : A.G) {a : Fin A.vacuumChart.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop a g) (hx0 : x ≠ 0) : (A.split k).theta x ≠ 0 := by
  intro h
  apply hx0
  rw [← theta_neg_theta_commutes k hx.2.2, h, theta_zero']

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
