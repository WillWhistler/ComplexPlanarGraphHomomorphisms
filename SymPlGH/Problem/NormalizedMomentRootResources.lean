module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# Finite root orders of normalized moment tables

Choosing a nonzero reference in a moment row makes every other
nonzero normalized entry a torsion ratio. A common positive
order exists because the field palette and its domains are fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

/-- If every value of a finite family in a field is zero or of finite order, there is one positive
    order such that every value is zero or a root of unity of that order. -/
theorem exists_rootOrder_of_zero_or_torsion {A K : Type} [Fintype A] [Field K]
    (f : A → K) (torsion : ∀ a, f a = 0 ∨ IsOfFinOrder (f a)) :
    ∃ order : ℕ, 0 < order ∧ ∀ a, f a = 0 ∨ f a ^ order = 1 := by
  have powers (a : A) : ∃ order : ℕ, 0 < order ∧ (f a = 0 ∨ f a ^ order = 1) := by
    rcases torsion a with zero | h
    · exact ⟨1,Nat.one_pos,Or.inl zero⟩
    · obtain ⟨order,pos,one⟩ := isOfFinOrder_iff_pow_eq_one.mp h
      exact ⟨order,pos,Or.inr one⟩
  choose order pos one using powers
  refine ⟨∏ a, order a,Finset.prod_pos (fun a _ => pos a),?_⟩
  intro a
  rcases one a with zero | eq
  · exact Or.inl zero
  · obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem order (Finset.mem_univ a)
    exact Or.inr (by rw [hn,pow_mul,eq,one_pow])

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- Each normalized left moment is zero or a root of unity. -/
theorem leftNormalizedMoment_zero_or_torsion
    (finite : ∀ s : Fin D.period, HasTorsionRatios (fun i => classMoment D.leftClass D.leftPhase i s.val))
    (s : Fin D.period) (i : Fin c) :
    D.normalizedLeftMoment s i = 0 ∨ IsOfFinOrder (D.normalizedLeftMoment s i) := by
  by_cases live : classMoment D.leftClass D.leftPhase i s.val ≠ 0
  · obtain ⟨j,hj,reference⟩ := D.leftResidueDivisor_eq_reference_of_active s ⟨i,live⟩
    exact Or.inr (by rw [normalizedLeftMoment,reference]; exact finite s i j live hj)
  · exact Or.inl (by rw [normalizedLeftMoment,not_not.mp live,zero_div])

/-- Each normalized right moment is zero or a root of unity. -/
theorem rightNormalizedMoment_zero_or_torsion
    (finite : ∀ s : Fin D.period, HasTorsionRatios (fun j => classMoment D.rightClass D.rightPhase j s.val))
    (s : Fin D.period) (j : Fin d) :
    D.normalizedRightMoment s j = 0 ∨ IsOfFinOrder (D.normalizedRightMoment s j) := by
  by_cases live : classMoment D.rightClass D.rightPhase j s.val ≠ 0
  · obtain ⟨i,hi,reference⟩ := D.rightResidueDivisor_eq_reference_of_active s ⟨j,live⟩
    exact Or.inr (by rw [normalizedRightMoment,reference]; exact finite s j i live hi)
  · exact Or.inl (by rw [normalizedRightMoment,not_not.mp live,zero_div])

set_option backward.isDefEq.respectTransparency false in
/-- The normalized moment presentation has the root resources
needed for the finite product and effective-shift palettes. -/
theorem normalizedMomentResources_of_ratios
    (left : ∀ s : Fin D.period, HasTorsionRatios (fun i => classMoment D.leftClass D.leftPhase i s.val))
    (right : ∀ s : Fin D.period, HasTorsionRatios (fun j => classMoment D.rightClass D.rightPhase j s.val)) :
    Nonempty (ProductRootResources D.normalizedCompletedPresentation) := by
  obtain ⟨u,uPos,uRoot⟩ := exists_rootOrder_of_zero_or_torsion
    (fun x : Fin D.period × Fin c => D.normalizedLeftMoment x.1 x.2)
    (fun x => D.leftNormalizedMoment_zero_or_torsion left x.1 x.2)
  obtain ⟨v,vPos,vRoot⟩ := exists_rootOrder_of_zero_or_torsion
    (fun x : Fin D.period × Fin d => D.normalizedRightMoment x.1 x.2)
    (fun x => D.rightNormalizedMoment_zero_or_torsion right x.1 x.2)
  refine ⟨⟨u,uPos,?_,v,vPos,?_⟩⟩
  · intro s i
    simpa only [normalizedCompletedPresentation,List.get_ofFn] using
      uRoot (Fin.cast D.normalizedCompleted_leftFields_length s,i)
  · intro s j
    simpa only [normalizedCompletedPresentation,List.get_ofFn] using
      vRoot (Fin.cast D.normalizedCompleted_rightFields_length s,j)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
