module

public import SymPlGH.Core.SplitBlockKrausChannel

/-!
# Matrix-unit tests for the split block commutant

The block identities eliminate cross-block entries. Inside a
block, diagonal units remove off-diagonal defining coordinates
and mixed units identify their multiplicity matrices.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {I J N : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem definingUnit_mul_entry (X : Matrix (I×J) N ℂ)
    (i j : I) (p : I×J) (q : N) :
    ((Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix J J ℂ)) * X) p q =
      if p.1 = i then X (j,p.2) q else 0 := by
  rcases p with ⟨u,v⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,Matrix.single_apply]
  by_cases same : u = i
  · subst u
    simp only [true_and,ite_true,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ different
      simp [Ne.symm different]
    · simp
  · simp [same,Ne.symm same]

private theorem mul_definingUnit_entry (X : Matrix N (I×J) ℂ)
    (i j : I) (p : N) (q : I×J) :
    (X * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix J J ℂ))) p q =
      if q.1 = j then X p (i,q.2) else 0 := by
  have read := congrArg star (definingUnit_mul_entry Xᴴ j i q p)
  have h : (Matrix.single j i (1 : ℂ) ⊗ₖ (1 : Matrix J J ℂ))ᴴ =
      Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix J J ℂ) := by
    simp [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_single]
  by_cases same : q.1 = j
  · rw [ite_eq_left same]
    simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h,ite_eq_left same,star_star] using read
  · rw [ite_eq_right same]
    simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h,ite_eq_right same,star_zero] using read

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

/-- The commutant of the represented defining matrices consists
of arbitrary matrices on the multiplicity slots of the same
blocks. -/
theorem splitBlockMatrix_mem_commutant
    (d_pos : ∀ a, 0 < d a) (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ)
    (commutes : ∀ X : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ,
      Commute (Matrix.blockDiagonal' fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) Y) :
    ∃ B : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ, Y =
      Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ B a) := by
  let pivot (a : A) : Fin (d a) := ⟨0,d_pos a⟩
  let B (a : A) : Matrix (Fin (m a)) (Fin (m a)) ℂ :=
    Matrix.of fun u v => Y ⟨a,pivot a,u⟩ ⟨a,pivot a,v⟩
  refine ⟨B,?_⟩
  ext ⟨a,i,u⟩ ⟨b,j,v⟩
  by_cases same : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply]
    by_cases defEq : i = j
    · subst j
      rw [Matrix.one_apply_eq,one_mul]
      let X : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ :=
        Pi.single a (Matrix.single i (pivot a) 1)
      have h := congrArg (fun T : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
        T ⟨a,i,u⟩ ⟨a,pivot a,v⟩) (commutes X).eq
      rw [blockDiagonal_mul_entry,mul_blockDiagonal_entry] at h
      simp only [X,Pi.single_eq_same,definingUnit_mul_entry,mul_definingUnit_entry,ite_true,
        Matrix.submatrix_apply] at h
      exact h.symm
    · rw [Matrix.one_apply_ne defEq,zero_mul]
      let X : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ := Pi.single a (Matrix.single i i 1)
      have h := congrArg (fun T : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
        T ⟨a,i,u⟩ ⟨a,j,v⟩) (commutes X).eq
      rw [blockDiagonal_mul_entry,mul_blockDiagonal_entry] at h
      simpa only [X,Pi.single_eq_same,definingUnit_mul_entry,mul_definingUnit_entry,
        ite_true,ite_eq_right (Ne.symm defEq),Matrix.submatrix_apply] using h
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ same]
    let X : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ := Pi.single a 1
    have h := congrArg (fun T : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ =>
      T ⟨a,i,u⟩ ⟨b,j,v⟩) (commutes X).eq
    rw [blockDiagonal_mul_entry,mul_blockDiagonal_entry] at h
    simpa only [X,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm same),
      Matrix.one_kronecker_one,Matrix.zero_kronecker,Matrix.one_mul,Matrix.mul_zero,
      Matrix.submatrix_apply,Matrix.zero_apply] using h

end SymPlGH
