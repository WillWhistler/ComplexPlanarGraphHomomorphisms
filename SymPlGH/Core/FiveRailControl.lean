module

public import SymPlGH.Core.ProbeCopyBlocks

/-!
# A crossing controlled by its two exterior probe labels

The five-strand boundary is ordered as the first two probe
strands, the host, and the reversed probe strands. Copying
the input and output probe labels gives an orthogonal block
projection on this boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

/-- The five ordered rail labels of the nested cup. -/
abbrev FiveRail (P Q X : Type*) := (P×Q) × (X × (Q×P))

variable {P Q X : Type*} [DecidableEq P] [DecidableEq Q]

/-- The COPY-controlled crossing keeps both exterior labels and
applies the indicated host block between them. -/
def fiveRailControl (R : Matrix (X×Q) (Q×X) ℂ) :
    Matrix (FiveRail P Q X) (FiveRail P Q X) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ a.2.2 = b.2.2 then
    passageBlock R a.2.2.1 a.1.2 a.2.1 b.2.1 else 0

variable [Fintype P] [Fintype Q] [Fintype X]

/-- Reading a controlled crossing on the left retains one host
sum and the original two pairs of rail labels. -/
theorem fiveRailControl_mul_apply {Y : Type*}
    (R : Matrix (X×Q) (Q×X) ℂ) (T : Matrix (FiveRail P Q X) Y ℂ)
    (a : FiveRail P Q X) (b : Y) :
    (fiveRailControl (P := P) R * T) a b =
      ∑ x, passageBlock R a.2.2.1 a.1.2 a.2.1 x * T (a.1,(x,a.2.2)) b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [fiveRailControl,Matrix.of_apply,ite_mul,zero_mul]
  rw [Finset.sum_eq_single (a.1)]
  · rw [Fintype.sum_prod_type]
    simp only [true_and]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (a.2.2)]
    · simp
    · intro q _ off
      simp [Ne.symm off]
    · simp
  · intro p _ off
    simp [Ne.symm off]
  · simp

/-- A controlled crossing on the right uses the same block at
the input rail labels. -/
theorem mul_fiveRailControl_apply {Y : Type*}
    (R : Matrix (X×Q) (Q×X) ℂ) (T : Matrix Y (FiveRail P Q X) ℂ)
    (a : Y) (b : FiveRail P Q X) :
    (T * fiveRailControl (P := P) R) a b =
      ∑ x, T a (b.1,(x,b.2.2)) * passageBlock R b.2.2.1 b.1.2 x b.2.1 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [fiveRailControl,Matrix.of_apply,mul_ite,mul_zero]
  rw [Finset.sum_eq_single (b.1)]
  · rw [Fintype.sum_prod_type]
    simp only [true_and]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (b.2.2)]
    · simp
    · intro q _ off
      simp [off]
    · simp
  · intro p _ off
    simp [off]
  · simp

omit [Fintype X] [Fintype P] [Fintype Q] in
/-- Hermiticity is checked on the selected block. -/
theorem fiveRailControl_hermitian
    (R : Matrix (X×Q) (Q×X) ℂ) (blocks : ∀ u v, (passageBlock R u v).IsHermitian) :
    (fiveRailControl (P := P) R).IsHermitian := by
  ext ⟨p,x,q⟩ ⟨p',x',q'⟩
  by_cases same : p = p' ∧ q = q'
  · obtain ⟨rfl,rfl⟩ := same
    simpa only [Matrix.conjTranspose_apply,fiveRailControl,Matrix.of_apply,and_self,ite_true]
      using congrFun (congrFun (blocks q.1 p.2) x) x'
  · have reverse : ¬ (p' = p ∧ q' = q) := fun h => same ⟨h.1.symm,h.2.symm⟩
    simp only [Matrix.conjTranspose_apply,fiveRailControl,Matrix.of_apply,same,reverse,ite_false,star_zero]

/-- The controlled projector retains the same native boundary
when it is squared. -/
theorem fiveRailControl_idempotent
    (R : Matrix (X×Q) (Q×X) ℂ) (blocks : ∀ u v, IsIdempotentElem (passageBlock R u v)) :
    IsIdempotentElem (fiveRailControl (P := P) R) := by
  change fiveRailControl R * fiveRailControl R = fiveRailControl (P := P) R
  ext ⟨p,x,q⟩ ⟨p',x',q'⟩
  rw [fiveRailControl_mul_apply]
  by_cases same : p = p' ∧ q = q'
  · obtain ⟨rfl,rfl⟩ := same
    simpa only [fiveRailControl,Matrix.of_apply,and_self,ite_true,Matrix.mul_apply]
      using congrFun (congrFun (blocks q.1 p.2).eq x) x'
  · simp only [fiveRailControl,Matrix.of_apply,same,ite_false,mul_zero,Finset.sum_const_zero]

end SymPlGH.CopyPartition
