module

public import SymPlGH.Core.MixedProbeCableSpan

/-!
# Naturality of matrix multiplication for mixed probe cables

Two consecutive host factors use the same middle passage.
Its orthogonal resolution contracts the intermediate probe
label, giving the cable on the product host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [DecidableEq I]
  (A B C : Matrix (I×D) (D×I) ℂ)

/-- A unitary middle rail contracts with the rail whose blocks
are its exact adjoints. -/
theorem passageBlock_rowResolution_of_companion (unitary : B*Bᴴ = 1)
    (companion : ∀ k j, (passageBlock B k j)ᴴ = passageBlock C k j) (k m : D) :
    (∑ j, passageBlock B k j * passageBlock C m j) = if k = m then 1 else 0 := by
  ext p q
  have read := congrFun (congrFun unitary (p,k)) (q,m)
  have swap (a : I) (j : D) : star (B (q,m) (j,a)) = C (a,m) (j,q) :=
    congrFun (congrFun (companion m j) a) q
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,swap,Matrix.one_apply,Prod.mk.injEq] at read
  by_cases equal : k = m
  · subst m
    simpa only [Matrix.sum_apply,Matrix.mul_apply,passageBlock,and_true,ite_true,Matrix.one_apply] using read
  · have off : ¬ (p = q ∧ k = m) := fun h => equal h.2
    simpa only [Matrix.sum_apply,Matrix.mul_apply,passageBlock,equal,off,and_false,ite_false,Matrix.zero_apply] using read

/-- A unitary passage with Hermitian blocks gives the row
resolution for two copies of the same middle rail. -/
theorem passageBlock_rowResolution (unitary : B*Bᴴ = 1)
    (herm : ∀ k j, (passageBlock B k j).IsHermitian) (k m : D) :
    (∑ j, passageBlock B k j * passageBlock B m j) = if k = m then 1 else 0 :=
  passageBlock_rowResolution_of_companion B B unitary herm k m

/-- The matrix-host product contracts the middle pair of the
two mixed cables whenever its two rails resolve the identity. -/
theorem mixedProbeBlock_mul_of_companion (E : Matrix (I×D) (D×I) ℂ)
    (resolve : ∀ k m, (∑ j, passageBlock B k j * passageBlock C m j) = if k = m then 1 else 0)
    (i n : D) (X Y : Matrix I I ℂ) :
    ∑ j, mixedProbeBlock A B i j X * mixedProbeBlock C E j n Y =
      mixedProbeBlock A E i n (X*Y) := by
  simp only [mixedProbeBlock_apply]
  calc
    _ = ∑ j, ∑ k, ∑ m,
        (passageBlock A k i * X * passageBlock B k j) * (passageBlock C m j * Y * passageBlock E m n) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.sum_mul]
      simp only [Matrix.mul_sum]
    _ = ∑ k, ∑ j, ∑ m,
        (passageBlock A k i * X * passageBlock B k j) * (passageBlock C m j * Y * passageBlock E m n) :=
      Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ j,
        (passageBlock A k i * X * passageBlock B k j) * (passageBlock C m j * Y * passageBlock E m n) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ m, (passageBlock A k i * X) * (if k = m then 1 else 0) * (Y * passageBlock E m n) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      rw [← resolve k m,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · simp only [ite_true,Matrix.mul_one,Matrix.mul_assoc]
      · intro m _ off
        rw [ite_eq_right (Ne.symm off),Matrix.mul_zero,Matrix.zero_mul]
      · simp

end SymPlGH.CopyPartition
