module

public import SymPlGH.Core.ProbeHalfBraidRestriction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix coordinates of the probe half-braid

Both paths use the same three ordered tensor factors. The
coefficient form sums over the two probe labels, leaving an
ordinary product of the two host blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X : Type*} [Fintype P] [Fintype Q] [Fintype X]
  [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- Apply a two-strand map to the first two entries of a
right-associated triple, preserving its final ordinary strand. -/
def firstTwoProbeMatrix {A B C D : Type*} (U : Type*) [DecidableEq U]
    (M : Matrix (C×D) (A×B) ℂ) : Matrix (C×(D×U)) (A×(B×U)) ℂ :=
  (M ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Equiv.prodAssoc C D U).symm (Equiv.prodAssoc A B U).symm

private theorem firstTwoProbeMatrix_apply {A B C D U : Type*} [DecidableEq U]
    (M : Matrix (C×D) (A×B) ℂ) (p : C×(D×U)) (q : A×(B×U)) :
    firstTwoProbeMatrix U M p q = M (p.1,p.2.1) (q.1,q.2.1) * (if p.2.2 = q.2.2 then 1 else 0) := by
  rfl

omit [DecidableEq X] in
private theorem firstTwo_secondTwo_probeBlock
    (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (x y : X) (a p : P) (b q : Q) :
    (firstTwoProbeMatrix Q R * ((1 : Matrix P P ℂ) ⊗ₖ S)) (x,(a,b)) (p,(q,y)) =
      (passageBlock R a p * passageBlock S b q) x y := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [firstTwoProbeMatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · simp only [ite_true,one_mul,Matrix.mul_apply,passageBlock]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single b]
    · simp
    · intro d _ off
      simp [Ne.symm off]
    · simp
  · intro d _ off
    simp [off]
  · simp

/-- The block identity is exactly the equality of the two
ordered three-strand half-braid compositions. -/
theorem probeHalfBraid_iff_matrices
    (C : Matrix (Q×P) (P×Q) ℂ) (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ) :
    ProbeHalfBraid C R S ↔
      ((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix Q R * ((1 : Matrix P P ℂ) ⊗ₖ S) =
        firstTwoProbeMatrix P S * ((1 : Matrix Q Q ℂ) ⊗ₖ R) * firstTwoProbeMatrix X C := by
  have left (x y : X) (p u : P) (q v : Q) :
      (((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix Q R * ((1 : Matrix P P ℂ) ⊗ₖ S)) (x,(v,u)) (p,(q,y)) =
        (∑ i : P×Q, C (v,u) i • (passageBlock R i.1 p * passageBlock S i.2 q)) x y := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true]
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ _
      rw [firstTwo_secondTwo_probeBlock]
    · intro j _ off
      simp [Ne.symm off]
    · simp
  have right (x y : X) (p u : P) (q v : Q) :
      (firstTwoProbeMatrix P S * ((1 : Matrix Q Q ℂ) ⊗ₖ R) * firstTwoProbeMatrix X C) (x,(v,u)) (p,(q,y)) =
        (∑ j : Q×P, C j (p,q) • (passageBlock S v j.1 * passageBlock R u j.2)) x y := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [firstTwoProbeMatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single y]
    · simp only [ite_true]
      rw [firstTwo_secondTwo_probeBlock,mul_comm]
    · intro z _ off
      simp [off]
    · simp
  constructor
  · intro h
    ext ⟨x,v,u⟩ ⟨p,q,y⟩
    rw [left,right,h p u q v]
  · intro h p u q v
    ext x y
    rw [← left,← right,h]

end SymPlGH.CopyPartition
