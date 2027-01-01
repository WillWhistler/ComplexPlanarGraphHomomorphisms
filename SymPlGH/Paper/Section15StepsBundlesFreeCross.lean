module

public import SymPlGH.Paper.Section15StepsBundlesFreeLists

/-!
# Section 15.11, group D10: a passage of two modules through each other, beside the free module `𝒩 ⊗ T`

Let `c : A ⊗ B → B ⊗ A` carry the right action of `𝒩` on `B` to that on `A`, and let `J`, `J'` identify `X̲ ⊗ Y̲` and
`Y̲ ⊗ X̲` with the ranges of `A ⊗_𝒩 B` and `B ⊗_𝒩 A`, the second containing the range of `c`. With the string `T`
balanced against the last factor (`freeRA`), `c ⊗ 1` read through these identifications is `R̲ ⊗ 1`,
`R̲ = J'^* c J` (proof of Lemma 15.57: the first factor of the Yang–Baxter relation).

* `freeRA_eq`: `freeRA = ∑_p m^*(1)_p r(e_{p₁}) ⊗ (e_{p₂} ⊗ ·)`;
* `cross_kron_free_left`, `free_kron_cross_right`: the index bookkeeping;
* `cross_freeRA`: **`(c ⊗ 1)(1 ⊗ freeRA_B)(J ⊗ 1) = (1 ⊗ freeRA_A)(J' ⊗ 1)(R̲ ⊗ 1)`**.
* `freeLA_eq`, `one_kron_cross_free`, `free_kron_one_cross`, `finset_sum_kron_one`, `cross_freeLA`:
  **`(1 ⊗ c)(freeLA_A ⊗ 1)(1 ⊗ J) = (freeLA_B ⊗ 1)(1 ⊗ J')(1 ⊗ J'^* c J)`**;
* `submatrix_sum_lists`, `one_kron_finset_sum`: sums through reindexing and through `1 ⊗ ·`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Index

variable {A B S T Lx Ly : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]

theorem cross_kron_free_left (c : Matrix (B × A) (A × B) ℂ) (Mb : Matrix B B ℂ) (N : Matrix S T ℂ)
    (J : Matrix (A × B) (Lx × Ly) ℂ) :
    (c ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm *
        (((1 : Matrix A A ℂ) ⊗ₖ (Mb ⊗ₖ N)) *
          (J ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc A B T).symm (Equiv.prodAssoc Lx Ly T).symm) =
      ((c * ((1 : Matrix A A ℂ) ⊗ₖ Mb) * J) ⊗ₖ N).submatrix id (Equiv.prodAssoc Lx Ly T).symm := by
  have e1 : (1 : Matrix A A ℂ) ⊗ₖ (Mb ⊗ₖ N) = (((1 : Matrix A A ℂ) ⊗ₖ Mb) ⊗ₖ N).submatrix
      (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B T).symm := by
    rw [← kronecker_assoc]; rfl
  rw [e1, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem free_kron_cross_right (Ma : Matrix A A ℂ) (N : Matrix S T ℂ) (J' : Matrix (B × A) (Ly × Lx) ℂ)
    (K : Matrix (Ly × Lx) (Lx × Ly) ℂ) :
    (((1 : Matrix B B ℂ) ⊗ₖ (Ma ⊗ₖ N)) *
        (J' ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc B A T).symm (Equiv.prodAssoc Ly Lx T).symm).submatrix
        (Equiv.prodAssoc B A S) id *
      (K ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc Ly Lx T).symm (Equiv.prodAssoc Lx Ly T).symm =
      ((((1 : Matrix B B ℂ) ⊗ₖ Ma) * J' * K) ⊗ₖ N).submatrix id (Equiv.prodAssoc Lx Ly T).symm := by
  have e1 : (1 : Matrix B B ℂ) ⊗ₖ (Ma ⊗ₖ N) = (((1 : Matrix B B ℂ) ⊗ₖ Ma) ⊗ₖ N).submatrix
      (Equiv.prodAssoc B A S).symm (Equiv.prodAssoc B A T).symm := by
    rw [← kronecker_assoc]; rfl
  rw [e1, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id,
    show ((((1 : Matrix B B ℂ) ⊗ₖ Ma) ⊗ₖ N) * (J' ⊗ₖ (1 : Matrix T T ℂ))).submatrix id
      (Equiv.prodAssoc Ly Lx T).symm = ((((1 : Matrix B B ℂ) ⊗ₖ Ma) ⊗ₖ N) * (J' ⊗ₖ (1 : Matrix T T ℂ))).submatrix id
      (Equiv.prodAssoc Ly Lx T).symm from rfl, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

end Index

theorem submatrix_sum_lists {ι m n m' n' : Type} [Fintype ι] (M : ι → Matrix m n ℂ) (e : m' → m) (f : n' → n) :
    (∑ i, M i).submatrix e f = ∑ i, (M i).submatrix e f := by
  ext a b; simp [Matrix.sum_apply]

theorem one_kron_finset_sum {ι A U V : Type} [Fintype ι] [DecidableEq A] (M : ι → Matrix U V ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ (∑ i, M i) = ∑ i, (1 : Matrix A A ℂ) ⊗ₖ M i := by
  ext a b; simp [Matrix.sum_apply, Finset.mul_sum]

section Cross

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {T A B Lx Ly : Type} [Fintype T] [DecidableEq T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]

theorem freeRA_eq (r : (F.Tup sort → ℂ) → Matrix A A ℂ) :
    freeRA sort T r = ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
      (r (Pi.single p.1 1) ⊗ₖ pointIns (F := F) sort T p.2) := by
  unfold freeRA balanceWith
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, ← mul_kronecker_mul, Matrix.mul_one, adjLeft_single_unitIns]

/-- **A passage of two modules through each other, beside the free module `𝒩 ⊗ T`**: if `c` carries the right action
on `B` to that on `A`, and the range of `J'` contains the range of `c`, then
`(c ⊗ 1)(1 ⊗ freeRA_B)(J ⊗ 1) = (1 ⊗ freeRA_A)(J' ⊗ 1)(J'^* c J ⊗ 1)`. -/
theorem cross_freeRA {rA : (F.Tup sort → ℂ) → Matrix A A ℂ} {rB : (F.Tup sort → ℂ) → Matrix B B ℂ}
    (c : Matrix (B × A) (A × B) ℂ)
    (hc : ∀ η, c * ((1 : Matrix A A ℂ) ⊗ₖ rB η) = ((1 : Matrix B B ℂ) ⊗ₖ rA η) * c)
    (J : Matrix (A × B) (Lx × Ly) ℂ) (J' : Matrix (B × A) (Ly × Lx) ℂ) (hJ' : J' * J'ᴴ * c = c) :
    (c ⊗ₖ (1 : Matrix (F.Tup sort × T) (F.Tup sort × T) ℂ)).submatrix id (Equiv.prodAssoc A B (F.Tup sort × T)).symm *
        (((1 : Matrix A A ℂ) ⊗ₖ freeRA sort T rB) *
          (J ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc A B T).symm (Equiv.prodAssoc Lx Ly T).symm) =
      (((1 : Matrix B B ℂ) ⊗ₖ freeRA sort T rA) *
          (J' ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc B A T).symm (Equiv.prodAssoc Ly Lx T).symm).submatrix
          (Equiv.prodAssoc B A (F.Tup sort × T)) id *
        ((J'ᴴ * c * J) ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc Ly Lx T).symm (Equiv.prodAssoc Lx Ly T).symm := by
  rw [freeRA_eq, freeRA_eq, one_kron_finset_sum, one_kron_finset_sum]
  simp only [Matrix.sum_mul, Matrix.mul_sum, submatrix_sum_lists, kronecker_smul, Matrix.smul_mul,
    Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : ∀ (a : ℂ) (X : Matrix (B × (A × (F.Tup sort × T))) (Ly × (Lx × T)) ℂ),
      (a • X).submatrix (Equiv.prodAssoc B A (F.Tup sort × T)) id =
        a • X.submatrix (Equiv.prodAssoc B A (F.Tup sort × T)) id := fun _ _ => rfl
  rw [hs, Matrix.smul_mul]
  congr 1
  rw [cross_kron_free_left, free_kron_cross_right, hc]
  congr 2
  rw [Matrix.mul_assoc _ J', ← Matrix.mul_assoc J', ← Matrix.mul_assoc J', hJ', Matrix.mul_assoc]

end Cross

section CrossLeft

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {T A B Lx Ly S0 T0 : Type} [Fintype T] [DecidableEq T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]
  [Fintype S0] [DecidableEq S0] [Fintype T0] [DecidableEq T0]

theorem one_kron_cross_free (c : Matrix (B × A) (A × B) ℂ) (Xm : Matrix S0 T0 ℂ) (Ma : Matrix A A ℂ)
    (J : Matrix (A × B) (Lx × Ly) ℂ) :
    ((1 : Matrix S0 S0 ℂ) ⊗ₖ c) * (((Xm ⊗ₖ Ma) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S0 A B).symm
        (Equiv.prodAssoc T0 A B).symm * ((1 : Matrix T0 T0 ℂ) ⊗ₖ J)) =
      Xm ⊗ₖ (c * (Ma ⊗ₖ (1 : Matrix B B ℂ)) * J) := by
  have e1 : ((Xm ⊗ₖ Ma) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S0 A B).symm
      (Equiv.prodAssoc T0 A B).symm = Xm ⊗ₖ (Ma ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [← kronecker_assoc]; rfl
  rw [e1, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem free_kron_one_cross (Xm : Matrix S0 T0 ℂ) (Mb : Matrix B B ℂ) (J' : Matrix (B × A) (Ly × Lx) ℂ)
    (K : Matrix (Ly × Lx) (Lx × Ly) ℂ) :
    ((Xm ⊗ₖ Mb) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S0 B A).symm (Equiv.prodAssoc T0 B A).symm *
        ((1 : Matrix T0 T0 ℂ) ⊗ₖ J') * ((1 : Matrix T0 T0 ℂ) ⊗ₖ K) =
      Xm ⊗ₖ ((Mb ⊗ₖ (1 : Matrix A A ℂ)) * J' * K) := by
  have e1 : ((Xm ⊗ₖ Mb) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S0 B A).symm
      (Equiv.prodAssoc T0 B A).symm = Xm ⊗ₖ (Mb ⊗ₖ (1 : Matrix A A ℂ)) := by
    rw [← kronecker_assoc]; rfl
  rw [e1, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

theorem freeLA_eq (P : F.Carrier T) (l : (F.Tup sort → ℂ) → Matrix A A ℂ) :
    freeLA sort T P l = ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
      (((F.framePassage P sort)ᴴ * pointInsR (F := F) sort T p.1) ⊗ₖ l (Pi.single p.2 1)) := by
  unfold freeLA balanceWith
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, ← mul_kronecker_mul, Matrix.mul_one, adjRight_single_unitIns]

theorem finset_sum_kron_one {ι U V W : Type} [Fintype ι] [DecidableEq W] (Mf : ι → Matrix U V ℂ) :
    (∑ i, Mf i) ⊗ₖ (1 : Matrix W W ℂ) = ∑ i, Mf i ⊗ₖ (1 : Matrix W W ℂ) := by
  ext a b; simp [Matrix.sum_apply, Finset.sum_mul]

/-- **A passage of two modules through each other, after the free module `𝒩 ⊗ T`**: if `c` carries the left action
on `A` to that on `B`, and the range of `J'` contains the range of `c`, then
`(1 ⊗ c)(freeLA_A ⊗ 1)(1 ⊗ J) = (freeLA_B ⊗ 1)(1 ⊗ J')(1 ⊗ J'^* c J)`. -/
theorem cross_freeLA (P : F.Carrier T) {lA : (F.Tup sort → ℂ) → Matrix A A ℂ} {lB : (F.Tup sort → ℂ) → Matrix B B ℂ}
    (c : Matrix (B × A) (A × B) ℂ)
    (hc : ∀ η, c * (lA η ⊗ₖ (1 : Matrix B B ℂ)) = (lB η ⊗ₖ (1 : Matrix A A ℂ)) * c)
    (J : Matrix (A × B) (Lx × Ly) ℂ) (J' : Matrix (B × A) (Ly × Lx) ℂ) (hJ' : J' * J'ᴴ * c = c) :
    ((1 : Matrix (F.Tup sort × T) (F.Tup sort × T) ℂ) ⊗ₖ c) *
        ((freeLA sort T P lA ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc (F.Tup sort × T) A B).symm
          (Equiv.prodAssoc T A B).symm * ((1 : Matrix T T ℂ) ⊗ₖ J)) =
      (freeLA sort T P lB ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc (F.Tup sort × T) B A).symm
          (Equiv.prodAssoc T B A).symm * ((1 : Matrix T T ℂ) ⊗ₖ J') * ((1 : Matrix T T ℂ) ⊗ₖ (J'ᴴ * c * J)) := by
  rw [freeLA_eq, freeLA_eq, finset_sum_kron_one, finset_sum_kron_one]
  simp only [submatrix_sum_lists, Matrix.sum_mul, Matrix.mul_sum, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : ∀ (a : ℂ) {U V U' V' : Type} (X : Matrix U V ℂ) (e : U' → U) (f : V' → V),
      (a • X).submatrix e f = a • X.submatrix e f := fun _ _ _ _ _ _ _ _ => rfl
  rw [hs, hs, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [one_kron_cross_free, free_kron_one_cross, hc]
  congr 1
  rw [Matrix.mul_assoc _ J', ← Matrix.mul_assoc J', ← Matrix.mul_assoc J', hJ', Matrix.mul_assoc]

end CrossLeft

end SymPlGH.Paper.Section15Steps
