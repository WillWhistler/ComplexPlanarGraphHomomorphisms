module

public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# Unitarity on the common probe chart

The isometric inclusion of host coordinates can be placed on
either side of the passage. The exact intertwining equation
supplies the restriction's adjoint products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P X Y : Type*} [Fintype P] [Fintype X] [Fintype Y]
  [DecidableEq P] [DecidableEq Y]

omit [DecidableEq Y] in
/-- A blockwise slide is exactly the slide on the ordered
probe-host product. -/
theorem restrictProbePassage_slide (J : Matrix X Y ℂ) (R : Matrix (X×P) (P×X) ℂ)
    (keeps : ∀ a b, passageBlock R a b * J = J * passageBlock (restrictProbePassage J R) a b) :
    R * ((1 : Matrix P P ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix P P ℂ)) * restrictProbePassage J R := by
  ext ⟨x,a⟩ ⟨b,y⟩
  have h := congrFun (congrFun (keeps a b) x) y
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_one]
  rw [Finset.sum_eq_single b]
  · simpa only [ite_true,passageBlock,Matrix.mul_apply] using h
  · intro c _ off
    simp [off]
  · simp

/-- The invariant finite host shrinks a unitary passage to
a unitary passage, including on mixed probe and host types. -/
theorem restrictProbePassage_unitary [DecidableEq X]
    (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (R : Matrix (X×P) (P×X) ℂ) (rIso : Rᴴ*R=1)
    (keeps : ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w) :
    (restrictProbePassage J R)ᴴ * restrictProbePassage J R = 1 ∧
      restrictProbePassage J R * (restrictProbePassage J R)ᴴ = 1 := by
  let L := (1 : Matrix P P ℂ) ⊗ₖ J
  let K := J ⊗ₖ (1 : Matrix P P ℂ)
  let S := restrictProbePassage J R
  have lIso : Lᴴ*L=1 := by
    simp only [L,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,iso,Matrix.one_kronecker_one]
  have kIso : Kᴴ*K=1 := by
    simp only [K,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,iso,Matrix.one_kronecker_one]
  have slide : R*L=K*S := restrictProbePassage_slide J R (restrictProbePassage_block_slide J iso R keeps)
  have h : Sᴴ*S=1 := by
    calc
      _ = (K*S)ᴴ*(K*S) := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Sᴴ,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul]
      _ = (R*L)ᴴ*(R*L) := by rw [slide]
      _ = _ := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Lᴴ,← Matrix.mul_assoc Rᴴ,rIso,Matrix.one_mul,lIso]
  exact ⟨h,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm P Y)).mp h⟩

end SymPlGH.CopyPartition
