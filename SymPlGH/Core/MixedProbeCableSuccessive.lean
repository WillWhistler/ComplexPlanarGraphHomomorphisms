module

public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# Successive placement of the two mixed probe legs

The first leg acts on the probe and the first matrix site.
The turned second leg acts on the probe and the other site.
Their product has exactly the mixed cable's coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
  (A B : Matrix (I×D) (D×I) ℂ)

omit [Fintype I] [Fintype D] in
/-- The first passage adjoins a straight second host site. -/
def mixedProbeFirstPlacement : Matrix (I×(D×I)) (D×(I×I)) ℂ :=
  (A ⊗ₖ (1 : Matrix I I ℂ)).submatrix
    (Equiv.prodAssoc I D I).symm (Equiv.prodAssoc D I I).symm

omit [Fintype I] [Fintype D] in
/-- The second passage adjoins a straight first host site. -/
def mixedProbeSecondPlacement : Matrix ((I×I)×D) (I×(D×I)) ℂ :=
  ((1 : Matrix I I ℂ) ⊗ₖ oppositeProbePassage B).submatrix (Equiv.prodAssoc I I D) id

/-- Compose the two parallel placements in the physical order of
both matrix sites. -/
theorem mixedProbePassage_eq_successive :
    mixedProbePassage A B = mixedProbeSecondPlacement B * mixedProbeFirstPlacement A := by
  ext ⟨⟨u,v⟩,j⟩ ⟨i,a,b⟩
  rw [mixedProbePassage_apply]
  have entry (p : I) (k : D) (q : I) :
      mixedProbeSecondPlacement B ((u,v),j) (p,(k,q)) * mixedProbeFirstPlacement A (p,(k,q)) (i,(a,b)) =
        if u = p ∧ q = b then passageBlock A k i u a * passageBlock B k j b v else 0 := by
    by_cases same : u = p
    · subst p
      by_cases second : q = b
      · subst q
        simp [mixedProbeSecondPlacement,mixedProbeFirstPlacement,oppositeProbePassage,
          passageBlock,mul_comm]
      · simp [mixedProbeSecondPlacement,mixedProbeFirstPlacement,second]
    · simp [mixedProbeSecondPlacement,mixedProbeFirstPlacement,Matrix.one_apply,same]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,entry]
  rw [Finset.sum_eq_single u]
  · simp only [true_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · intro p _ off
    simp [Ne.symm off]
  · simp

end SymPlGH.CopyPartition
