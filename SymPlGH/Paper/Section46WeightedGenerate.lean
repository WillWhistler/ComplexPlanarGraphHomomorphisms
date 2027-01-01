module

public import SymPlGH.Paper.Section46WeightedSwapDefs

/-!
# Generation by the slices of a restricted Clifford tensor
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical
open scoped Kronecker

open Clifford
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

private def secondBlock (X : Matrix (I × I) (I × I) ℂ) (a b : I) : Matrix I I ℂ :=
  Matrix.of fun i j => X (i,a) (j,b)

omit [DecidableEq I] in
private theorem secondBlock_mul (X Y : Matrix (I × I) (I × I) ℂ) (a b : I) :
    secondBlock (X * Y) a b = ∑ r, secondBlock X a r * secondBlock Y r b := by
  ext i j
  simp only [secondBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Every matrix block of a polynomial in the tensor belongs to the algebra generated
by its slices. In particular the blocks of the exchange give all the matrix units. -/
theorem ptr_generate_of_flip {X : Matrix (I × I) (I × I) ℂ}
    (h : flipMatrix I ∈ Algebra.adjoin ℂ ({X} : Set _)) :
    Algebra.adjoin ℂ (Set.range (ptr X)) = ⊤ := by
  let S := Algebra.adjoin ℂ (Set.range (ptr X))
  have blocks : ∀ a b : I, secondBlock (flipMatrix I) a b ∈ S := by
    generalize flipMatrix I = Z at h ⊢
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = X := hx
      intro a b
      apply Algebra.subset_adjoin
      refine ⟨Matrix.single b a (1 : ℂ), ?_⟩
      ext i j
      simp [ptr, secondBlock, Matrix.single, ite_and]
    | algebraMap c =>
      intro a b
      have he : secondBlock (algebraMap ℂ (Matrix (I × I) (I × I) ℂ) c) a b =
          (if a = b then c else 0) • (1 : Matrix I I ℂ) := by
        ext i j
        by_cases hi : i = j <;> by_cases ha : a = b <;>
          simp [secondBlock, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hi, ha]
      rw [he]
      exact S.smul_mem S.one_mem _
    | add x y _ _ hx hy =>
      intro a b
      exact S.add_mem (hx a b) (hy a b)
    | mul x y _ _ hx hy =>
      intro a b
      rw [secondBlock_mul]
      exact S.sum_mem fun r _ => S.mul_mem (hx a r) (hy r b)
  apply top_unique
  intro Y _
  rw [Matrix.matrix_eq_sum_single Y]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  have he : Matrix.single i j (Y i j) = Y i j • secondBlock (flipMatrix I) j i := by
    ext r s
    simp [secondBlock, flipMatrix, Matrix.single, eq_comm]
  rw [he]
  exact S.smul_mem (blocks j i) _

private theorem flip_natural (J : Matrix I K ℂ) :
    flipMatrix I * (J ⊗ₖ J) = (J ⊗ₖ J) * flipMatrix K := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flipMatrix, Matrix.kroneckerMap_apply, ite_and,
    mul_comm]

/-- If the exchange is a polynomial on the ambient space, the exchange on a stable
tensor square is a polynomial in the restricted tensor. -/
theorem flip_descends {J : Matrix I K ℂ} {D : Matrix K I ℂ} (hDJ : D * J = 1)
    {X : Matrix (I × I) (I × I) ℂ} {Y : Matrix (K × K) (K × K) ℂ}
    (hY : (J ⊗ₖ J) * Y = X * (J ⊗ₖ J))
    (hX : flipMatrix I ∈ Algebra.adjoin ℂ ({X} : Set _)) :
    flipMatrix K ∈ Algebra.adjoin ℂ ({Y} : Set _) := by
  let S := Algebra.adjoin ℂ ({Y} : Set _)
  let F := J ⊗ₖ J
  have hd : (D ⊗ₖ D) * F = 1 := by
    unfold F
    rw [← Matrix.mul_kronecker_mul, hDJ, Matrix.one_kronecker_one]
  have hr : ∃ Z ∈ S, flipMatrix I * F = F * Z := by
    generalize flipMatrix I = Z at hX ⊢
    induction hX using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = X := hx
      exact ⟨Y, Algebra.subset_adjoin (Set.mem_singleton _), hY.symm⟩
    | algebraMap c =>
      refine ⟨c • 1, S.smul_mem S.one_mem _, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a+b, S.add_mem ha hb, by rw [Matrix.add_mul, ha', hb', Matrix.mul_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a*b, S.mul_mem ha hb, by rw [Matrix.mul_assoc, hb', ← Matrix.mul_assoc, ha', Matrix.mul_assoc]⟩
  obtain ⟨Z, hZ, he⟩ := hr
  have he' : F * flipMatrix K = F * Z := (flip_natural J).symm.trans he
  have h := congrArg (fun t => (D ⊗ₖ D) * t) he'
  simp only [← Matrix.mul_assoc, hd, Matrix.one_mul] at h
  exact h.symm ▸ hZ

end SymPlGH.Paper.MatchgateCycles.Weighted

