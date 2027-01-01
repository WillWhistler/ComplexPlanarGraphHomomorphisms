module

public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates

/-!
# The selected pieces at one column are Morita equivalences (Lemma 15.17)

See Lemma 15.17.

At one column of the matching cut the reference is the scalars and `C = End(S)`; the vacuum `B` acts
on `S`, and the crossed commutant of a block is the commutant of `B` in its corner `p_a C p_a`.
This file proves the two commutant statements there:

* `vacuum_doubleCommutant`: an operator commuting with the commutant of `B` lies in `B`. In the
  unitary block coordinates of `B` (`exists_splitBlockUnitaryCoordinates`,
  `B = W (⊕_a M_(d_a) ⊗ 1_(m_a)) Wᴴ`) the commutant contains `W (⊕_a 1 ⊗ M_(m_a)) Wᴴ`, and an
  operator commuting with those is block diagonal with blocks `Y_a ⊗ 1`
  (`eq_blockDiagonal_of_commute`).
* `cornerCommutant_eq_sum_loops`: when the grades span all matrices (Lemma 15.17), an
  element of the corner `p_a C p_a` commuting with `B` is the sum of its grade components, each a
  loop of `L_(ag)`: the commutant of `B_a` in the corner is `L_a = ⊕_g L_(ag)`.
* `corner_doubleCommutant`: an element of the corner commuting with every loop of the block lies
  in `p_a B p_a`: the commutant of `L_a` in the corner is `B_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

section Blocks

variable {k : ℕ} (d m : Fin k → ℕ)

/-- The operator `1 ⊗ M` on the block `c` and zero elsewhere. -/
def multBlock (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) :
    Matrix (Σ a, Fin (d a) × Fin (m a)) (Σ a, Fin (d a) × Fin (m a)) ℂ :=
  blockDiagonal' fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ
    (Pi.single (M := fun a => Matrix (Fin (m a)) (Fin (m a)) ℂ) c M a)

variable {d m}

theorem multBlock_same (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) (p q : Fin (d c))
    (i j : Fin (m c)) :
    multBlock d m c M ⟨c, (p, i)⟩ ⟨c, (q, j)⟩ = if p = q then M i j else 0 := by
  rw [multBlock, blockDiagonal'_apply_eq, Matrix.kronecker_apply, Pi.single_eq_same, Matrix.one_apply]
  split_ifs <;> simp

theorem multBlock_left_ne (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) {a : Fin k}
    (h : a ≠ c) (x : Fin (d a) × Fin (m a)) (β : Σ a, Fin (d a) × Fin (m a)) :
    multBlock d m c M ⟨a, x⟩ β = 0 := by
  obtain ⟨b, y⟩ := β
  by_cases hab : a = b
  · subst hab
    rw [multBlock, blockDiagonal'_apply_eq, Pi.single_eq_of_ne h, kronecker_zero, Matrix.zero_apply]
  · rw [multBlock, blockDiagonal'_apply_ne _ _ _ hab]

theorem multBlock_right_ne (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) {b : Fin k}
    (h : b ≠ c) (α : Σ a, Fin (d a) × Fin (m a)) (y : Fin (d b) × Fin (m b)) :
    multBlock d m c M α ⟨b, y⟩ = 0 := by
  obtain ⟨a, x⟩ := α
  by_cases hab : a = b
  · subst hab
    rw [multBlock, blockDiagonal'_apply_eq, Pi.single_eq_of_ne h, kronecker_zero, Matrix.zero_apply]
  · rw [multBlock, blockDiagonal'_apply_ne _ _ _ hab]

theorem multBlock_same_eq (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) (p : Fin (d c))
    (i j : Fin (m c)) : multBlock d m c M ⟨c, (p, i)⟩ ⟨c, (p, j)⟩ = M i j := by
  rw [multBlock_same]; exact ite_eq_left rfl

theorem multBlock_same_ne (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) {p q : Fin (d c)}
    (h : p ≠ q) (i j : Fin (m c)) : multBlock d m c M ⟨c, (p, i)⟩ ⟨c, (q, j)⟩ = 0 := by
  rw [multBlock_same]; exact ite_eq_right h

theorem mul_multBlock_single (y : Matrix (Σ a, Fin (d a) × Fin (m a)) (Σ a, Fin (d a) × Fin (m a)) ℂ)
    (c : Fin k) (u v : Fin (m c)) (α : Σ a, Fin (d a) × Fin (m a)) (q : Fin (d c)) :
    (y * multBlock d m c (single u v 1)) α ⟨c, (q, v)⟩ = y α ⟨c, (q, u)⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single u]
      · rw [multBlock_same_eq]; simp
      · intro i _ hi
        rw [multBlock_same_eq]; simp [Ne.symm hi]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [multBlock_same_ne c _ hp, mul_zero]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [multBlock_left_ne c _ hb, mul_zero]
  · simp

theorem multBlock_single_mul (y : Matrix (Σ a, Fin (d a) × Fin (m a)) (Σ a, Fin (d a) × Fin (m a)) ℂ)
    (c : Fin k) (u v : Fin (m c)) (p : Fin (d c)) (i : Fin (m c)) (β : Σ a, Fin (d a) × Fin (m a)) :
    (multBlock d m c (single u v 1) * y) ⟨c, (p, i)⟩ β = if i = u then y ⟨c, (p, v)⟩ β else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single v]
      · rw [multBlock_same_eq]
        by_cases hi : i = u
        · subst hi; simp
        · have h0 : single u v (1 : ℂ) i v = 0 := by simp [Ne.symm hi]
          rw [h0, zero_mul]; exact (ite_eq_right hi).symm
      · intro j _ hj
        rw [multBlock_same_eq]; simp [Ne.symm hj]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [multBlock_same_ne c _ (Ne.symm hq), zero_mul]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [multBlock_right_ne c _ hb, zero_mul]
  · simp

theorem multBlock_mul_left_ne (y : Matrix (Σ a, Fin (d a) × Fin (m a)) (Σ a, Fin (d a) × Fin (m a)) ℂ)
    (c : Fin k) (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) {a : Fin k} (h : a ≠ c)
    (x : Fin (d a) × Fin (m a)) (β : Σ a, Fin (d a) × Fin (m a)) :
    (multBlock d m c M * y) ⟨a, x⟩ β = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun γ _ => by rw [multBlock_left_ne c M h, zero_mul]

/-- **An operator commuting with every `1 ⊗ M` on every block is `⊕_a Y_a ⊗ 1`.** -/
theorem eq_blockDiagonal_of_commute (hm : ∀ a, 0 < m a)
    (y : Matrix (Σ a, Fin (d a) × Fin (m a)) (Σ a, Fin (d a) × Fin (m a)) ℂ)
    (hy : ∀ c (M : Matrix (Fin (m c)) (Fin (m c)) ℂ), y * multBlock d m c M = multBlock d m c M * y) :
    ∃ Y : SplitMatrixProduct d,
      y = blockDiagonal' fun a => Y a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ) := by
  let v0 : ∀ a, Fin (m a) := fun a => ⟨0, hm a⟩
  refine ⟨fun a => Matrix.of fun p q => y ⟨a, (p, v0 a)⟩ ⟨a, (q, v0 a)⟩, ?_⟩
  ext ⟨a, p, i⟩ ⟨b, q, j⟩
  by_cases hab : a = b
  · subst hab
    have e := congrFun (congrFun (hy a (single j (v0 a) 1)) ⟨a, (p, i)⟩) ⟨a, (q, v0 a)⟩
    rw [mul_multBlock_single, multBlock_single_mul] at e
    rw [e, blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
  · have e := congrFun (congrFun (hy b (single j j 1)) ⟨a, (p, i)⟩) ⟨b, (q, j)⟩
    rw [mul_multBlock_single, multBlock_mul_left_ne y b _ hab] at e
    rw [e, blockDiagonal'_apply_ne _ _ _ hab]

end Blocks

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **The double commutant of the vacuum** (Lemma 15.17): an operator commuting with
every operator that commutes with `B` lies in `B`. -/
theorem vacuum_doubleCommutant (y : Matrix A.ι A.ι ℂ)
    (hy : ∀ x : Matrix A.ι A.ι ℂ, (∀ b ∈ A.part 0, x * b = b * x) → y * x = x * y) :
    y ∈ A.part 0 := by
  set V := A.vacuumChart
  obtain ⟨m, W, hm, iso, coiso, split⟩ :=
    exists_splitBlockUnitaryCoordinates V.d V.rho V.star V.d_pos V.injective
  -- the operators `W (1 ⊗ M) Wᴴ` on one block commute with `B`
  have inB' : ∀ c (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) (b : Matrix A.ι A.ι ℂ), b ∈ A.part 0 →
      (W * multBlock V.d m c M * Wᴴ) * b = b * (W * multBlock V.d m c M * Wᴴ) := by
    intro c M b hb
    obtain ⟨X, rfl⟩ := V.surj b hb
    rw [split X]
    have comm : multBlock V.d m c M *
        blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) =
        blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) *
          multBlock V.d m c M := by
      rw [multBlock, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      congr 1
      funext a
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    calc W * multBlock V.d m c M * Wᴴ *
          (W * blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * Wᴴ)
        = W * (multBlock V.d m c M * (Wᴴ * W) *
            blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ))) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * (Wᴴ * W) *
            multBlock V.d m c M) * Wᴴ := by rw [iso, Matrix.mul_one, Matrix.mul_one, comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- in coordinates `y` commutes with every `1 ⊗ M`
  have hy' : ∀ c (M : Matrix (Fin (m c)) (Fin (m c)) ℂ),
      (Wᴴ * y * W) * multBlock V.d m c M = multBlock V.d m c M * (Wᴴ * y * W) := by
    intro c M
    have e := hy _ (inB' c M)
    have e2 := congrArg (fun Z => Wᴴ * Z * W) e
    simp only [Matrix.mul_assoc] at e2
    simp only [← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul] at e2
    simp only [Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.mul_one] using e2
  obtain ⟨Y, hY⟩ := eq_blockDiagonal_of_commute hm _ hy'
  have hyY : y = V.rho Y := by
    rw [split Y, ← hY]
    simp only [← Matrix.mul_assoc, coiso, Matrix.one_mul]
    rw [Matrix.mul_assoc, coiso, Matrix.mul_one]
  rw [hyY]
  exact V.mem Y

variable {A}

/-- **The commutant of the vacuum in a corner is the sum of the loops** (Lemma 15.17):
when the grades span all matrices, an element of `p_a C p_a` commuting with `B` is the sum of its
grade components, each in `L_(ag)`. -/
theorem cornerCommutant_eq_sum_loops (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C)
    (a : Fin A.vacuumChart.r) {x : Matrix A.ι A.ι ℂ}
    (corner : A.blockUnit a * x * A.blockUnit a = x) (comm : A.Commutes x) :
    (∀ g, A.gradeProj g x ∈ A.loop a g) ∧ ∑ g, A.gradeProj g x = x := by
  refine ⟨fun g => ⟨A.gradeProj_mem g x, ?_, fun c hc => ?_⟩, A.sum_gradeProj (full x)⟩
  · rw [← A.gradeProj_bimodule g (A.blockUnit_mem a) (A.blockUnit_mem a) (full x), corner]
  · have r := A.gradeProj_bimodule g A.one_mem hc (full x)
    have l := A.gradeProj_bimodule g hc A.one_mem (full x)
    simp only [Matrix.one_mul] at r
    simp only [Matrix.mul_one] at l
    rw [← r, ← l, comm c hc]

/-- **The commutant of the loops in a corner is the vacuum block** (Lemma 15.17): an element of `p_a C p_a` commuting
with every loop of the block `a` lies in `B`. -/
theorem corner_doubleCommutant (full : ∀ x : Matrix A.ι A.ι ℂ, x ∈ A.C)
    (a : Fin A.vacuumChart.r) {y : Matrix A.ι A.ι ℂ}
    (corner : A.blockUnit a * y * A.blockUnit a = y)
    (comm : ∀ g (x : Matrix A.ι A.ι ℂ), x ∈ A.loop a g → y * x = x * y) : y ∈ A.part 0 := by
  set p := A.blockUnit a
  have pp : p * p = p := A.blockUnit_idem a
  have yl : p * y = y := by rw [← corner, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have yr : y * p = y := by rw [← corner, Matrix.mul_assoc, pp]
  refine A.vacuum_doubleCommutant y fun x hx => ?_
  have xp : p * x = x * p := (hx p (A.blockUnit_mem a)).symm
  have xa_corner : p * (x * p) * p = x * p := by
    rw [← Matrix.mul_assoc, xp, Matrix.mul_assoc x p p, pp, Matrix.mul_assoc, pp]
  have xa_comm : A.Commutes (x * p) := by
    intro c hc
    have pc : p * c = c * p := commutes_blockUnit a c hc
    rw [Matrix.mul_assoc, pc, ← Matrix.mul_assoc, hx c hc, Matrix.mul_assoc]
  obtain ⟨loops, sum⟩ := cornerCommutant_eq_sum_loops full a xa_corner xa_comm
  have yxa : y * (x * p) = (x * p) * y := by
    rw [← sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => comm g _ (loops g)
  calc y * x = y * p * x := by rw [yr]
    _ = y * (x * p) := by rw [Matrix.mul_assoc, xp]
    _ = (x * p) * y := yxa
    _ = x * y := by rw [Matrix.mul_assoc, yl]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
