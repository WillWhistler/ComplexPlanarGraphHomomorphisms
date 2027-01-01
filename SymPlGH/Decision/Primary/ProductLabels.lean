module

public import SymPlGH.Problem.ProductOneTableOpen

/-!
# One product label per word

Lemma 11.2 (the decision direction, step from the product palette to the induced
palette). Every legal word at a private vertex is replaced by its single label of the one-table
product palette on the same graph; the ports stay unmarked and the tensor is unchanged.

* `ResidueBoundaryGadget.toProductOneTable`, `toProductOneTable_tensor`: the replacement.
* `finite_unmarkedRays_of_productOneTable`: finite unmarked rays of the one-table product
  palette give finite unmarked rays of the palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

section Product

variable {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P) (H : ProductRootResources P)

/-- The left field of the product label of a word is the graded product table of the word. -/
theorem productLeftLabel_table (w : List (Fin P.leftFields.length)) :
    (productOneTablePresentation P R H).leftFields.get (productLeftLabel P R H w) =
      gradedProductTable P.leftFields w :=
  (gradedProductWordFieldLabelProgram_spec P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
    H.leftOrder H.leftPositive H.leftRootOrZero w).2

/-- The right field of the product label of a word is the graded product table of the word. -/
theorem productRightLabel_table (w : List (Fin P.rightFields.length)) :
    (productOneTablePresentation P R H).rightFields.get (productRightLabel P R H w) =
      gradedProductTable P.rightFields w :=
  (gradedProductWordFieldLabelProgram_spec P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
    H.rightOrder H.rightPositive H.rightRootOrZero w).2

/-- The left grade of the product label of a word is the sum of the grades modulo the order. -/
theorem productLeftLabel_grade (w : List (Fin P.leftFields.length)) :
    (productOneTableResiduePalette P R H).left_grade (productLeftLabel P R H w) =
      (w.map R.left_grade).sum % R.leftOrder := by
  have h := (gradedProductWordFieldLabelProgram_spec P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
    H.leftOrder H.leftPositive H.leftRootOrZero w).1
  simpa [productOneTableResiduePalette, productLeftLabel, productLeftFamilies,
    gradedProductResidue] using congrArg Fin.val h

/-- The right grade of the product label of a word is the sum of the grades modulo the order. -/
theorem productRightLabel_grade (w : List (Fin P.rightFields.length)) :
    (productOneTableResiduePalette P R H).right_grade (productRightLabel P R H w) =
      (w.map R.right_grade).sum % R.rightOrder := by
  have h := (gradedProductWordFieldLabelProgram_spec P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
    H.rightOrder H.rightPositive H.rightRootOrZero w).1
  simpa [productOneTableResiduePalette, productRightLabel, productRightFamilies,
    gradedProductResidue] using congrArg Fin.val h

variable {P R} {n : ℕ} {word : Fin n → Bool}

/-- Replace the word at every private vertex by its single product label; the ports stay
unmarked. -/
def ResidueBoundaryGadget.toProductOneTable (G : ResidueBoundaryGadget R word) :
    ResidueBoundaryGadget (productOneTableResiduePalette P R H) word :=
  G.retableOnGraph
    (fun v => if Sum.inl v ∈ Set.range G.ports then [] else [productLeftLabel P R H (G.input.leftMarks v)])
    (fun v => if Sum.inr v ∈ Set.range G.ports then [] else [productRightLabel P R H (G.input.rightMarks v)])
    (by
      constructor
      · intro v away
        change (((if Sum.inl v ∈ Set.range G.ports then [] else
          [productLeftLabel P R H (G.input.leftMarks v)]).map
            (productOneTableResiduePalette P R H).left_grade).sum %
              (productOneTableResiduePalette P R H).leftOrder =
          G.input.graph.val.leftDegree v % (productOneTableResiduePalette P R H).leftOrder)
        rw [ite_eq_right away, List.map_singleton, List.sum_singleton, productLeftLabel_grade]
        change (_ % R.leftOrder) % R.leftOrder = _ % R.leftOrder
        rw [Nat.mod_mod]
        exact G.legal.1 v away
      · intro v away
        change (((if Sum.inr v ∈ Set.range G.ports then [] else
          [productRightLabel P R H (G.input.rightMarks v)]).map
            (productOneTableResiduePalette P R H).right_grade).sum %
              (productOneTableResiduePalette P R H).rightOrder =
          G.input.graph.val.rightDegree v % (productOneTableResiduePalette P R H).rightOrder)
        rw [ite_eq_right away, List.map_singleton, List.sum_singleton, productRightLabel_grade]
        change (_ % R.rightOrder) % R.rightOrder = _ % R.rightOrder
        rw [Nat.mod_mod]
        exact G.legal.2 v away)

/-- The product-one table of a residue boundary gadget has unmarked terminals. -/
theorem ResidueBoundaryGadget.toProductOneTable_unmarked (G : ResidueBoundaryGadget R word) :
    (G.toProductOneTable H).UnmarkedTerminals := by
  constructor
  · intro v on
    simp only [toProductOneTable, retableOnGraph]
    split
    · rfl
    · exact absurd on ‹_›
  · intro v on
    simp only [toProductOneTable, retableOnGraph]
    split
    · rfl
    · exact absurd on ‹_›

set_option backward.isDefEq.respectTransparency false in
/-- The single product labels have the same tensor as the words they replace. -/
theorem ResidueBoundaryGadget.toProductOneTable_tensor (G : ResidueBoundaryGadget R word)
    (bare : G.UnmarkedTerminals) : (G.toProductOneTable H).tensor = G.tensor := by
  funext colour
  rw [tensor_eq_weightedRead, tensor_eq_weightedRead]
  have left : (fun v => gradedProductTable (productOneTablePresentation P R H).leftFields
      ((G.toProductOneTable H).input.leftMarks v)) =
      fun v => gradedProductTable P.leftFields (G.input.leftMarks v) := by
    funext v
    change gradedProductTable (productOneTablePresentation P R H).leftFields
      (if Sum.inl v ∈ Set.range G.ports then [] else _) = _
    by_cases on : Sum.inl v ∈ Set.range G.ports
    · rw [ite_eq_left on, bare.1 v on]
      rfl
    · rw [ite_eq_right on]
      funext x
      rw [gradedProductTable_apply, List.map_singleton, List.prod_singleton,
        productLeftLabel_table]
  have right : (fun v => gradedProductTable (productOneTablePresentation P R H).rightFields
      ((G.toProductOneTable H).input.rightMarks v)) =
      fun v => gradedProductTable P.rightFields (G.input.rightMarks v) := by
    funext v
    change gradedProductTable (productOneTablePresentation P R H).rightFields
      (if Sum.inr v ∈ Set.range G.ports then [] else _) = _
    by_cases on : Sum.inr v ∈ Set.range G.ports
    · rw [ite_eq_left on, bare.2 v on]
      rfl
    · rw [ite_eq_right on]
      funext x
      rw [gradedProductTable_apply, List.map_singleton, List.prod_singleton,
        productRightLabel_table]
  rw [left, right]
  rfl

variable (word)

end Product

end SymPlGH.TwoSorted
