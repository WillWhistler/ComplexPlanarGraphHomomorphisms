module

public import SymPlGH.Core.SplitBlockKrausColumns
public import SymPlGH.Core.KrausBlockPartialTrace
public import SymPlGH.Core.KrausChannelIntertwining

/-!
# Exact action of the split-block expectation

Each Kraus label touches only its own diagonal block. The sum
over multiplicity matrix units in that block keeps the reduced
matrix and replaces the multiplicity coordinate by the identity.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

section BlockSlices

variable {A : Type*} [Fintype A] [DecidableEq A]
  {X : A → Type*} [∀ a, Fintype (X a)]

/-- The `(⟨a, i⟩, ⟨b, j⟩)` entry of a block diagonal matrix times `Y` is the `(i, j)` entry of `B
    a` times the `(a, b)` block of `Y`. -/
theorem blockDiagonal_mul_entry (B : ∀ a, Matrix (X a) (X a) ℂ)
    (Y : Matrix (Σ a, X a) (Σ a, X a) ℂ) (a b : A) (i : X a) (j : X b) :
    (Matrix.blockDiagonal' B * Y) ⟨a,i⟩ ⟨b,j⟩ =
      (B a * Y.submatrix (Sigma.mk a) (Sigma.mk b)) i j := by
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single a]
  · simp only [Matrix.blockDiagonal'_apply_eq,Matrix.mul_apply,Matrix.submatrix_apply]
  · intro c _ other
    apply Finset.sum_eq_zero
    intro x _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm other),zero_mul]
  · simp

/-- The `(⟨a, i⟩, ⟨b, j⟩)` entry of `Y` times a block diagonal matrix is the `(i, j)` entry of the
    `(a, b)` block of `Y` times `B b`. -/
theorem mul_blockDiagonal_entry (B : ∀ a, Matrix (X a) (X a) ℂ)
    (Y : Matrix (Σ a, X a) (Σ a, X a) ℂ) (a b : A) (i : X a) (j : X b) :
    (Y * Matrix.blockDiagonal' B) ⟨a,i⟩ ⟨b,j⟩ =
      (Y.submatrix (Sigma.mk a) (Sigma.mk b) * B b) i j := by
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single b]
  · simp only [Matrix.blockDiagonal'_apply_eq,Matrix.mul_apply,Matrix.submatrix_apply]
  · intro c _ other
    apply Finset.sum_eq_zero
    intro x _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ other,mul_zero]
  · simp

private theorem blockDiagonal_sandwich_entry (B C : ∀ a, Matrix (X a) (X a) ℂ)
    (Y : Matrix (Σ a, X a) (Σ a, X a) ℂ) (a b : A) (i : X a) (j : X b) :
    (Matrix.blockDiagonal' B * (Y * Matrix.blockDiagonal' C)) ⟨a,i⟩ ⟨b,j⟩ =
      (B a * (Y.submatrix (Sigma.mk a) (Sigma.mk b) * C b)) i j := by
  rw [blockDiagonal_mul_entry,Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.submatrix_apply,mul_blockDiagonal_entry]

end BlockSlices

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

/-- The normalized block trace, zero between distinct blocks. -/
noncomputable def splitBlockExpectation (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ :=
  Matrix.blockDiagonal' fun a => normalizedSecondPartialTrace (Y.blockDiag' a)

private theorem splitBlockKraus_sandwich_off
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ)
    (z : SplitBlockKrausLabels m) (a b : A) (i : Fin (d a) × Fin (m a)) (j : Fin (d b) × Fin (m b))
    (off : a ≠ z.1 ∨ b ≠ z.1) :
    (splitBlockKrausMatrix d m z * (Y * (splitBlockKrausMatrix d m z)ᴴ)) ⟨a,i⟩ ⟨b,j⟩ = 0 := by
  unfold splitBlockKrausMatrix splitBlockKrausUnit
  rw [Matrix.conjTranspose_smul,Matrix.blockDiagonal'_conjTranspose,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,smul_eq_mul,blockDiagonal_sandwich_entry]
  rcases off with h | h
  · rw [Pi.single_eq_of_ne h,Matrix.zero_mul,Matrix.zero_apply,mul_zero]
  · rw [Pi.single_eq_of_ne h,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.mul_zero,Matrix.zero_apply,mul_zero]

private theorem splitBlockKraus_sandwich_on
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ)
    (a : A) (u v : Fin (m a)) (i j : Fin (d a) × Fin (m a)) :
    (splitBlockKrausMatrix d m ⟨a,u,v⟩ * (Y * (splitBlockKrausMatrix d m ⟨a,u,v⟩)ᴴ)) ⟨a,i⟩ ⟨a,j⟩ =
      (m a : ℂ)⁻¹ * (multiplicityMatrixUnit (I := Fin (d a)) u v *
        ((Y.blockDiag' a) * (multiplicityMatrixUnit (I := Fin (d a)) u v)ᴴ)) i j := by
  unfold splitBlockKrausMatrix splitBlockKrausUnit
  rw [Matrix.conjTranspose_smul,Matrix.blockDiagonal'_conjTranspose,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,smul_eq_mul,blockDiagonal_sandwich_entry]
  simp only [Pi.single_eq_same]
  have real : star (Real.sqrt (m a : ℝ) : ℂ) = _ := Complex.conj_ofReal _
  rw [star_inv₀,real,← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]
  rfl

/-- The normalized Kraus matrices do exactly the blockwise
partial trace. The coefficient normalization is already in each
Kraus matrix, so the surrounding channel mass is one. -/
theorem apply_splitBlockKrausFactor
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    applyNormalizedGramChannel (splitBlockKrausFactor d m) 1 Y = splitBlockExpectation d m Y := by
  rw [applyNormalizedGramChannel_kraus]
  simp only [Nat.cast_one,inv_one,one_smul]
  ext ⟨a,i⟩ ⟨b,j⟩
  let K := splitBlockKrausMatrix d m
  change (∑ z, K z * (Y * (K z)ᴴ)) ⟨a,i⟩ ⟨b,j⟩ = _
  rw [Matrix.sum_apply,Fintype.sum_sigma]
  by_cases same : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type]
      simp only [K,splitBlockKraus_sandwich_on,splitBlockExpectation,Matrix.blockDiagonal'_apply_eq]
      have read := congrArg (fun M : Matrix (Fin (d a) × Fin (m a)) (Fin (d a) × Fin (m a)) ℂ => M i j)
        (sum_multiplicityKraus_eq_partialTrace (Y.blockDiag' a))
      simpa only [Fintype.card_fin,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum] using read
    · intro c _ different
      apply Finset.sum_eq_zero
      intro z _
      exact splitBlockKraus_sandwich_off d m Y ⟨c,z⟩ a a i j (Or.inl (Ne.symm different))
    · simp
  · rw [splitBlockExpectation,Matrix.blockDiagonal'_apply_ne _ _ _ same]
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro z _
    exact splitBlockKraus_sandwich_off d m Y ⟨c,z⟩ a b i j
      (not_and_or.mp (fun x => same (x.1.trans x.2.symm)))

end SymPlGH
