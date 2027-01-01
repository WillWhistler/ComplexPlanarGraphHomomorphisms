module

public import SymPlGH.Core.GradedRightCarryClassRead

/-!
# COPY on the preserved neutral class range

The block of the compressed passage is a sum of blocks in a
single original row, over one class of input colours. The row
projections are orthogonal, so the compressed blocks are
projections on the original carry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Compressing the original base onto its invariant class range
uses both COPY laws on the original class coordinates. -/
theorem rightCarryClassPassage_blocks
    (A : Matrix (K × I) (I × K) ℂ) (laws : CheckerboardBlockProjections A)
    (label : I → J) (onto : Function.Surjective label)
    (width : ℕ) (positive : 0 < width)
    (count : ∀ j, (Finset.univ.filter fun x => label x = j).card = width)
    (invariant :
      let V := phasedClassChart label width (fun _ => 1)
      let Q := V * Vᴴ
      A * (Q ⊗ₖ (1 : Matrix K K ℂ)) = ((1 : Matrix K K ℂ) ⊗ₖ Q) * A) :
    CheckerboardBlockProjections (rightCarryClassPassage (phasedClassChart label width (fun _ => 1)) A) := by
  let V := phasedClassChart label width (fun _ => 1)
  let α := (balancedCopyScale width)⁻¹
  let X := V ⊗ₖ (1 : Matrix K K ℂ)
  let Y := (1 : Matrix K K ℂ) ⊗ₖ V
  let B := rightCarryClassPassage V A
  have αLive : α ≠ 0 := inv_ne_zero (balancedCopyScale_ne_zero _ positive)
  have vIso : Vᴴ * V = 1 := phasedClassChart_isometry label width positive count _ (by simp)
  have xIso : Xᴴ * X = 1 := by
    simp only [X,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      vIso,Matrix.mul_one,Matrix.one_kronecker_one]
  have yIso : Yᴴ * Y = 1 := by
    simp only [Y,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      vIso,Matrix.mul_one,Matrix.one_kronecker_one]
  have support : A * (X * Xᴴ) = (Y * Yᴴ) * A := by
    simpa only [X,Y,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one] using invariant
  have bRead : B = Yᴴ * A * X := by
    simp only [B,rightCarryClassPassage,Y,X,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  have slide : A * X = Y * B := by
    calc
      _ = A * (X * Xᴴ) * X := by
        rw [Matrix.mul_assoc A,Matrix.mul_assoc X,xIso,Matrix.mul_one]
      _ = _ := by rw [support,bRead]; simp only [Matrix.mul_assoc]
  have bIso : Bᴴ * B = 1 := by
    calc
      _ = (Y * B)ᴴ * (Y * B) := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Bᴴ,
        ← Matrix.mul_assoc Yᴴ,yIso,Matrix.one_mul]
      _ = (A * X)ᴴ * (A * X) := by rw [slide]
      _ = _ := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Xᴴ,← Matrix.mul_assoc Aᴴ,
        laws.unitary.1,Matrix.one_mul,xIso]
  have bCoiso : B * Bᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm J K)).mp bIso
  have rowRead (z : I) (b : J) :
      passageBlock B (label z) b =
        ∑ y ∈ Finset.univ.filter (fun y => label y = b), passageBlock A z y := by
    ext u v
    have h := congrArg (fun M : Matrix (K × I) (J × K) ℂ => M (u,z) (b,v)) slide
    have left : (A * X) (u,z) (b,v) =
        α * ∑ y ∈ Finset.univ.filter (fun y => label y = b), A (u,z) (y,v) := by
      simp only [X,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,V,phasedClassChart,
        Matrix.of_apply,α]
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases same : label y = b <;> simp [same,mul_comm]
    have right : (Y * B) (u,z) (b,v) = α * B (u,label z) (b,v) := by
      simp [Y,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
        V,phasedClassChart,Matrix.of_apply,α,ite_mul,Finset.sum_ite_eq]
    rw [left,right] at h
    simpa only [Matrix.sum_apply,passageBlock] using (mul_left_cancel₀ αLive h).symm
  refine checkerboardBlockProjections_of_unitary_blocks B bIso bCoiso ?_ ?_
  · intro a b
    obtain ⟨z,rfl⟩ := onto a
    rw [rowRead]
    simp only [Matrix.IsHermitian,Matrix.conjTranspose_sum,(laws.hermitian _ _).eq]
  · intro a b
    obtain ⟨z,rfl⟩ := onto a
    show passageBlock B (label z) b * passageBlock B (label z) b = _
    simp only [rowRead,Matrix.sum_mul,Matrix.mul_sum,laws.rowProduct]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left rfl]
    · intro y _ off
      exact ite_eq_right off
    · exact fun h => (h hx).elim

end SymPlGH.CopyPartition
