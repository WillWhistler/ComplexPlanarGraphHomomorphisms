module

public import SymPlGH.Core.GroupedReferenceAdjacentCopies

/-!
# The two orders of the same three mixed crossings

The middle crossing is common to both calculations. The remaining
two crossings use disjoint words, so changing their order leaves
the same finite coefficient contraction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "I[" T "]" => (1 : Matrix T T ℂ)

private theorem groupedReferenceThreeLeft_apply (e : Matrix (B × A) (A × B) ℂ)
    (a₀ a₁ a₂ : A) (b₀ b₁ b₂ : B) (x₀ x₁ x₂ : A) (y₀ y₁ y₂ : B) :
    groupedReferenceThreeLeft e ((a₀,b₀),((a₁,b₁),(a₂,b₂))) ((x₀,(x₁,x₂)),(y₀,(y₁,y₂))) =
      I[A] a₀ x₀ * (∑ h : B, e (b₀,a₁) (x₁,h) *
        referenceCarrierWordPass e e ((h,b₁),a₂) (x₂,(y₀,y₁))) * I[B] b₂ y₂ := by
  unfold groupedReferenceThreeLeft
  rw [Matrix.mul_apply]
  let C := referenceCarrierWordPass e e
  change (∑ t : ((A × A) × (B × B)) × (A × B), (
    ((I[A] a₀ t.1.1.1 * e (b₀,a₁) (t.1.1.2,t.1.2.1)) * I[B] b₁ t.1.2.2) *
      I[A × B] (a₂,b₂) t.2) *
    ((I[A × A] t.1.1 (x₀,x₁) * C (t.1.2,t.2.1) (x₂,(y₀,y₁))) * I[B] t.2.2 y₂)) = _
  simp only [Fintype.sum_prod_type,Matrix.one_apply,Prod.mk.injEq,ite_and,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : a₀ = x₀ <;> by_cases k : b₂ = y₂ <;> simp [C,h,k]

private theorem groupedReferenceThreeRight_apply (e : Matrix (B × A) (A × B) ℂ)
    (a₀ a₁ a₂ : A) (b₀ b₁ b₂ : B) (x₀ x₁ x₂ : A) (y₀ y₁ y₂ : B) :
    groupedReferenceThreeRight e ((a₀,b₀),((a₁,b₁),(a₂,b₂))) ((x₀,(x₁,x₂)),(y₀,(y₁,y₂))) =
      I[A] a₀ x₀ * (∑ h : A, e (b₁,a₂) (h,y₁) *
        successiveCablePassage e e (b₀,(a₁,h)) ((x₁,x₂),y₀)) * I[B] b₂ y₂ := by
  unfold groupedReferenceThreeRight
  rw [Matrix.mul_apply]
  let C := successiveCablePassage e e
  change (∑ t : (A × B) × ((A × A) × (B × B)), (
    I[A × B] (a₀,b₀) t.1 *
      ((I[A] a₁ t.2.1.1 * e (b₁,a₂) (t.2.1.2,t.2.2.1)) * I[B] b₂ t.2.2.2)) *
    ((I[A] t.1.1 x₀ * C (t.1.2,t.2.1) ((x₁,x₂),y₀)) * I[B × B] t.2.2 (y₁,y₂))) = _
  simp only [Fintype.sum_prod_type,Matrix.one_apply,Prod.mk.injEq,ite_and,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : a₀ = x₀ <;> by_cases k : b₂ = y₂ <;> simp [C,h,k]

/-- The two orderings of three grouped pairs are the same
original crossing, with both outside coordinates unchanged. -/
theorem groupedReferenceThreeLeft_eq_right (e : Matrix (B × A) (A × B) ℂ) :
    groupedReferenceThreeLeft e = groupedReferenceThreeRight e := by
  ext ⟨⟨a,b⟩,⟨c,d⟩,u,v⟩ ⟨⟨x,y,z⟩,i,j,k⟩
  rw [groupedReferenceThreeLeft_apply,groupedReferenceThreeRight_apply]
  congr 2
  simp only [referenceCarrierWordPass_eq,successiveCarrierPassage_apply,
    successiveCablePassage,passageBlock,Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ac_rfl

end SymPlGH.CopyPartition
