module

public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryEdgeScale
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientBoundary

/-!
# Raw type after unitary normalization

The exact coefficient extension and the uniform nonzero edge scale
preserve the open rays. Full-period tags on the normalized graphs
then give the same finite-type condition as the local degree residues.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {L : ExactFieldPresentation} (embed : P.field.K →ₐ[ℚ] L.K) (root : L.K)
  {word : Fin n → Bool}

/-- Unitary normalization does not change finiteness of the unmarked rays. -/
theorem ResiduePalette.finite_unmarkedRays_unitaryNormalized_iff (live : root ≠ 0) :
    (unmarkedRays (R.unitaryNormalized embed root) word).Finite ↔
      (unmarkedRays R word).Finite :=
  (finite_unmarkedRays_edgeScaled_iff root⁻¹ (inv_ne_zero live)).trans
    (finite_unmarkedRays_coefficientExtend_iff embed.toRingHom)

set_option backward.isDefEq.respectTransparency false in
/-- Grade-zero units are actual labels after lowering the local
grades and extending and scaling the interaction. -/
theorem FramedProductData.exists_unitaryNormalized_units
    (D : FramedProductData P R) (entryPeriod : ℕ)
    (embed : D.presentation.field.K →ₐ[ℚ] L.K) (root : L.K) :
    let Q := (D.presentation.coefficientExtend embed.toRingHom).edgeScaled root⁻¹
    let normalized := (D.residuePalette.phaseLoosened entryPeriod).unitaryNormalized embed root
    ∃ a : Fin Q.leftFields.length, ∃ b : Fin Q.rightFields.length,
      normalized.left_grade a = 0 ∧ normalized.right_grade b = 0 ∧
      Q.leftFields.get a = 1 ∧ Q.rightFields.get b = 1 := by
  let normalized := (D.residuePalette.phaseLoosened entryPeriod).unitaryNormalized embed root
  obtain ⟨leftUnit,left_grade,leftValue⟩ := D.exists_leftFramedUnit
  obtain ⟨rightUnit,right_grade,rightValue⟩ := D.exists_rightFramedUnit
  let leftLabel := coefficientLeftLabel (P := D.presentation) embed.toRingHom
  let rightLabel := coefficientRightLabel (P := D.presentation) embed.toRingHom
  have leftGrade' : normalized.left_grade (leftLabel leftUnit) = 0 := by
    change D.residuePalette.left_grade (leftLabel.symm (leftLabel leftUnit)) % _ = 0
    rw [Equiv.symm_apply_apply,left_grade,Nat.zero_mod]
  have rightGrade' : normalized.right_grade (rightLabel rightUnit) = 0 := by
    change D.residuePalette.right_grade (rightLabel.symm (rightLabel rightUnit)) % _ = 0
    rw [Equiv.symm_apply_apply,right_grade,Nat.zero_mod]
  have leftValue' : (D.presentation.coefficientExtend embed.toRingHom).leftFields.get (leftLabel leftUnit) = 1 := by
    funext x
    rw [coefficientLeftLabel_get,congrFun leftValue x]
    exact map_one embed
  have rightValue' : (D.presentation.coefficientExtend embed.toRingHom).rightFields.get (rightLabel rightUnit) = 1 := by
    funext y
    rw [coefficientRightLabel_get,congrFun rightValue y]
    exact map_one embed
  exact ⟨leftLabel leftUnit,rightLabel rightUnit,leftGrade',rightGrade',leftValue',rightValue'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Cyclic marked graphs over the unitary block have finite raw type
at each tag precisely when the original framed local palette has
finite raw type at each degree residue. -/
theorem FramedProductData.finite_unitaryCyclicRays_iff
    (D : FramedProductData P R) (entryPeriod : ℕ) {tagPeriod : ℕ}
    (positive : 0 < tagPeriod) (leftDivides : D.leftFramedOrder ∣ tagPeriod)
    (rightDivides : D.rightFramedOrder ∣ tagPeriod)
    (embed : D.presentation.field.K →ₐ[ℚ] L.K) (root : L.K) (live : root ≠ 0) :
    let localPalette := D.residuePalette.phaseLoosened entryPeriod
    let normalized := localPalette.unitaryNormalized embed root
    let left := (Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans leftDivides
    let right := (Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans rightDivides
    (∀ tags, (CyclicBoundaryGadget.raysAt (R := normalized) (word := word) positive left right tags).Finite) ↔
      ∀ charge : ChargeWord localPalette word, (unmarkedRaysAt localPalette word charge).Finite := by
  let localPalette := D.residuePalette.phaseLoosened entryPeriod
  let normalized := localPalette.unitaryNormalized embed root
  change (∀ tags, (CyclicBoundaryGadget.raysAt (R := normalized) (word := word) positive _ _ tags).Finite) ↔
    ∀ charge : ChargeWord localPalette word, (unmarkedRaysAt localPalette word charge).Finite
  obtain ⟨a,b,left_grade,right_grade,leftValue,rightValue⟩ :=
    D.exists_unitaryNormalized_units entryPeriod embed root
  let leftLabel := coefficientLeftLabel (P := D.presentation) embed.toRingHom
  let rightLabel := coefficientRightLabel (P := D.presentation) embed.toRingHom
  let Q := D.presentation.coefficientExtend embed.toRingHom
  have leftFold (row : List (Fin Q.leftFields.length)) :
      ∃ label, Q.leftFields.get label = gradedProductTable Q.leftFields row := by
    let old := row.map leftLabel.symm
    have rows : old.map leftLabel = row := by
      dsimp only [old]
      rw [List.map_map,show (⇑leftLabel ∘ ⇑leftLabel.symm) = id from
        funext leftLabel.apply_symm_apply,List.map_id]
    obtain ⟨mark,_,value⟩ := D.exists_leftLabel_of_framedWord old
    refine ⟨leftLabel mark,?_⟩
    funext x
    rw [← rows,coefficientLeftWord_get,coefficientLeftLabel_get,congrFun value x]
  have rightFold (row : List (Fin Q.rightFields.length)) :
      ∃ label, Q.rightFields.get label = gradedProductTable Q.rightFields row := by
    let old := row.map rightLabel.symm
    have rows : old.map rightLabel = row := by
      dsimp only [old]
      rw [List.map_map,show (⇑rightLabel ∘ ⇑rightLabel.symm) = id from
        funext rightLabel.apply_symm_apply,List.map_id]
    obtain ⟨mark,_,value⟩ := D.exists_rightLabel_of_framedWord old
    refine ⟨rightLabel mark,?_⟩
    funext y
    rw [← rows,coefficientRightWord_get,coefficientRightLabel_get,congrFun value y]
  exact (CyclicBoundaryGadget.finite_raysAt_iff_local_unmarked (R := normalized) (word := word)
    positive _ _ a b left_grade right_grade
    leftValue rightValue leftFold rightFold).trans
      (((unmarkedRays_finite_iff_all_charges normalized word).symm.trans
        (ResiduePalette.finite_unmarkedRays_unitaryNormalized_iff embed root live)).trans
          (unmarkedRays_finite_iff_all_charges localPalette word))

end SymPlGH.TwoSorted
