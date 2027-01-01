module

public import SymPlGH.Problem.Placed.PlacedUnaryPalette

/-!
# The finite product closure of a paid unary alphabet

Each label comes with one finite word of original generators. Its
whole placement stays in the old palette, and the word's grade
and product table are retained by the finite roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

section LabelWords

variable {X K : Type*} [Field K] [Finite X]
  (fields : List (X → K)) (order : ℕ) (positive : 0 < order)
  (grade : Fin fields.length → Fin order)
  (period : ℕ) (periodPositive : 0 < period)
  (roots : ∀ i x, fields.get i x = 0 ∨ fields.get i x ^ period = 1)

local notation "family" => gradedProductTableFinset fields order positive grade period periodPositive roots
local notation "tables" => framedTableFieldList family
local notation "resultGrade" => framedTableFieldGrade family
local notation "degree" => gradedProductResidue fields order positive grade

/-- An enumerated product table has an original-grade word
witness, including its actual zeros. -/
theorem productLabel_hasWord (i : Fin (tables).length) :
    ∃ word : List (Fin fields.length),
      degree word = resultGrade i ∧ gradedProductTable fields word = (tables).get i := by
  have member := framedTableField_grade_mem family i
  exact (mem_gradedProductTableFinset_iff fields order positive grade period periodPositive roots _ _).mp member

end LabelWords

namespace PlacedUnaryPalette

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (A : PlacedUnaryPalette R) (H : ProductRootResources A.presentation)

local notation "S" => A.residuePalette
local notation "Q" => A.presentation
local notation "lfamily" => productLeftFamilies Q S H
local notation "rfamily" => productRightFamilies Q S H

/-- Product closure retains the original paying placement for
every complete field word. -/
def product : PlacedUnaryPalette R where
  leftFields := framedTableFieldList lfamily
  rightFields := framedTableFieldList rfamily
  left_grade := framedTableFieldGrade lfamily
  right_grade := framedTableFieldGrade rfamily
  leftPlacement i := by
    let realized := productLabel_hasWord A.leftFields R.leftOrder R.leftPositive A.left_grade
      H.leftOrder H.leftPositive H.leftRootOrZero i
    let word := Classical.choose realized
    have grade := (Classical.choose_spec realized).1
    have read := (Classical.choose_spec realized).2
    have sameGrade : ((word.map (fun j => (A.left_grade j).val)).sum : ZMod R.leftOrder) =
        ((framedTableFieldGrade lfamily i).val : ZMod R.leftOrder) := by
      have h : (word.map (fun j => (A.left_grade j).val)).sum % R.leftOrder =
          (framedTableFieldGrade lfamily i).val := congrArg Fin.val grade
      exact (ZMod.natCast_mod _ _).symm.trans (congrArg (fun t : ℕ => (t : ZMod R.leftOrder)) h)
    exact sameGrade ▸ (congrArg (· ∘ leftUnaryIndex) read) ▸ A.leftWordPlacement word
  rightPlacement i := by
    let realized := productLabel_hasWord A.rightFields R.rightOrder R.rightPositive A.right_grade
      H.rightOrder H.rightPositive H.rightRootOrZero i
    let word := Classical.choose realized
    have grade := (Classical.choose_spec realized).1
    have read := (Classical.choose_spec realized).2
    have sameGrade : ((word.map (fun j => (A.right_grade j).val)).sum : ZMod R.rightOrder) =
        ((framedTableFieldGrade rfamily i).val : ZMod R.rightOrder) := by
      have h : (word.map (fun j => (A.right_grade j).val)).sum % R.rightOrder =
          (framedTableFieldGrade rfamily i).val := congrArg Fin.val grade
      exact (ZMod.natCast_mod _ _).symm.trans (congrArg (fun t : ℕ => (t : ZMod R.rightOrder)) h)
    exact sameGrade ▸ (congrArg (· ∘ rightUnaryIndex) read) ▸ A.rightWordPlacement word

end PlacedUnaryPalette
end SymPlGH.TwoSorted
