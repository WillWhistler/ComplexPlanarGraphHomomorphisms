module

public import SymPlGH.Problem.WeightedHadamardKernel
public import SymPlGH.Literature.LamLeungPrimePower

/-!
# Column classes of a weighted Hadamard kernel

A column class projection commutes with the weighted kernel.
In the original row coordinates, commutation with its diagonal
weight gives orthogonality between distinct weight levels. The
same class projection commutes with every function of those levels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem commutes_diagonal_iff (E : Matrix I I ℂ) (v : I → ℂ) :
    E * Matrix.diagonal v = Matrix.diagonal v * E ↔
      ∀ x y, E x y ≠ 0 → v x = v y := by
  constructor
  · intro h x y live
    have entry := congrFun (congrFun h x) y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (E x y)] at entry
    exact (mul_right_cancel₀ live entry).symm
  · intro same
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases live : E x y = 0
    · rw [live, zero_mul, mul_zero]
    · rw [same x y live, mul_comm]

private theorem commutes_weightedHadamardKernel_iff
    [Nonempty I] (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ)
    (Q : Matrix I I ℂ) :
    Q * weightedHadamardKernel W v = weightedHadamardKernel W v * Q ↔
      ((Wᵀ)ᴴ * Q * Wᵀ) * Matrix.diagonal v =
        Matrix.diagonal v * ((Wᵀ)ᴴ * Q * Wᵀ) := by
  let U := Wᵀ
  let r : ℂ := Fintype.card I
  let T := weightedHadamardKernel W v
  let V := Matrix.diagonal v
  let push (P : Matrix I I ℂ) := Uᴴ * P * U
  have hU : U.IsHadamard := hadamard.transpose
  have rNe : r ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have cancel (P Q : Matrix I I ℂ) (same : r • P = r • Q) : P = Q :=
    smul_right_injective (M := Matrix I I ℂ) rNe same
  have pushInjective : Function.Injective push := by
    intro P R same
    have expansion (P : Matrix I I ℂ) : U * push P * Uᴴ = r • (r • P) := by
      unfold push
      calc
        _ = (U * Uᴴ) * P * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [show U * Uᴴ = r • (1 : Matrix I I ℂ) from hU.mul_conjTranspose]
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    have h := congrArg (fun E : Matrix I I ℂ => U * E * Uᴴ) same
    rw [expansion, expansion] at h
    exact cancel _ _ (cancel _ _ h)
  have left : push (Q * T) = r • (push Q * V) := by
    change Uᴴ * (Q * (U * V * Uᴴ)) * U = _
    calc
      _ = Uᴴ * Q * U * V * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show Uᴴ * U = r • (1 : Matrix I I ℂ) from hU.conjTranspose_mul,
          Matrix.mul_smul, Matrix.mul_one]
  have right : push (T * Q) = r • (V * push Q) := by
    change Uᴴ * ((U * V * Uᴴ) * Q) * U = _
    calc
      _ = (Uᴴ * U) * (V * (Uᴴ * Q * U)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show Uᴴ * U = r • (1 : Matrix I I ℂ) from hU.conjTranspose_mul,
          Matrix.smul_mul, Matrix.one_mul]
  change Q * T = T * Q ↔ push Q * V = V * push Q
  constructor
  · intro h
    exact cancel _ _ (left.symm.trans ((congrArg push h).trans right))
  · intro h
    apply pushInjective
    exact left.trans ((congrArg (r • ·) h).trans right.symm)

private def classIndicator (C : Finset I) (i : I) : ℂ :=
  if i ∈ C then 1 else 0

private theorem indicator_commutes_of_class
    (T : Matrix I I ℂ) (C : Finset I)
    (preserves : ∀ i j, T i j ≠ 0 → (i ∈ C ↔ j ∈ C)) :
    Matrix.diagonal (classIndicator C) * T = T * Matrix.diagonal (classIndicator C) := by
  apply (commutes_diagonal_iff T _).mpr ?_ |>.symm
  intro i j live
  exact ite_congr (propext (preserves i j live)) (fun _ => rfl) (fun _ => rfl)

/-- In the columns of a class, two rows with distinct weights are
orthogonal. The class needs only to be preserved by nonzero entries
of the weighted column kernel. -/
theorem weightedHadamardKernel_class_rows_orthogonal
    [Nonempty I] (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ)
    (C : Finset I)
    (preserves : ∀ i j, weightedHadamardKernel W v i j ≠ 0 → (i ∈ C ↔ j ∈ C))
    {x y : I} (different : v x ≠ v y) :
    ∑ j ∈ C, star (W x j) * W y j = 0 := by
  let Q := Matrix.diagonal (classIndicator C)
  let E := (Wᵀ)ᴴ * Q * Wᵀ
  have hcommute := indicator_commutes_of_class (weightedHadamardKernel W v) C preserves
  have hE := (commutes_weightedHadamardKernel_iff W hadamard v Q).mp hcommute
  have zero : E x y = 0 := by
    by_contra live
    exact different ((commutes_diagonal_iff E v).mp hE x y live)
  have read : E x y = ∑ j ∈ C, star (W x j) * W y j := by
    change (((Wᵀ)ᴴ * Q) * Wᵀ) x y = _
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have factor (j : I) : (star (W x j) * classIndicator C j) * W y j =
        if j ∈ C then star (W x j) * W y j else 0 := by
      by_cases mem : j ∈ C <;> simp [classIndicator, mem]
    simp only [factor, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact read ▸ zero

/-- A column class of a two-primary Hadamard kernel with a
nonconstant row field has even size. -/
theorem weightedHadamardKernel_even_class_of_twoPower
    [Nonempty I] (W : Matrix I I ℂ) (hadamard : W.IsHadamard)
    (a : ℕ) (roots : ∀ x y, W x y ^ (2 ^ a : ℕ) = 1)
    (v : I → ℂ) (nonconstant : ∃ x y, v x ≠ v y)
    (C : Finset I)
    (preserves : ∀ i j, weightedHadamardKernel W v i j ≠ 0 → (i ∈ C ↔ j ∈ C)) :
    Even C.card := by
  rcases Nat.even_or_odd C.card with even | odd
  · exact even
  · obtain ⟨x, y, different⟩ := nonconstant
    have orthogonal :=
      weightedHadamardKernel_class_rows_orthogonal W hadamard v C preserves different
    let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let term (j : C) := star (W x j.val) * W y j.val
    have termRoot (j : C) : term j ^ (2 ^ a : ℕ) = 1 := by
      dsimp only [term]
      rw [mul_pow, ← star_pow, roots, roots, star_one, one_mul]
    have nonzero := SymPlGH.LamLeung.twoPower_sum_ne_zero_of_odd a odd
      (fun j => term (e j)) (fun j => termRoot (e j))
    exfalso
    apply nonzero
    have read : (∑ j ∈ C, star (W x j) * W y j) = (∑ j : C, term j) :=
      Finset.sum_subtype C (fun _ => Iff.rfl) (fun j => star (W x j) * W y j)
    exact (e.sum_comp term).trans (read.symm.trans orthogonal)

end SymPlGH.TwoSorted
