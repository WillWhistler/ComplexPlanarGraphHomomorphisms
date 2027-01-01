module

public import SymPlGH.Problem.Placed.PlacedUnaryField
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable

/-!
# A finite same-block palette paid by original unaries

The two field lists receive exact original graph realizations.
Both physical grade orders and the interaction block are unchanged.
The field of coefficients is the original one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

namespace PlacedUnaryField

/-- Identify the roots of a finite list of actual fields in list
order. The empty list is the unmarked isolated root. -/
def ofWordFamily {I : Type*}
    (grade : I → ZMod (R.shoreOrder side)) (table : I → Colour l r side → P.field.K)
    (place : ∀ i, PlacedUnaryField R side (grade i) (table i)) :
    (word : List I) →
    PlacedUnaryField R side (word.map grade).sum (fun x => (word.map (fun i => table i x)).prod)
  | [] => by
    have unit : shoreWordValue P side [] = fun _ => 1 := rfl
    simpa only [EffectiveProduct.markGrade,unit,List.map_nil,List.sum_nil,List.prod_nil,Nat.cast_zero]
      using ofWord R side []
  | i :: rest => (place i).mul (ofWordFamily grade table place rest)

end PlacedUnaryField

/-- Number the physical colours of the left table without changing
the combined ordered boundary. -/
def leftUnaryIndex : Colour l r false → Fin l
  | ⟨.inl x, _⟩ => x
  | ⟨.inr _, fits⟩ => by cases fits

/-- Number the physical colours of the right table. -/
def rightUnaryIndex : Colour l r true → Fin r
  | ⟨.inl _, fits⟩ => by cases fits
  | ⟨.inr y, _⟩ => y

/-- A same-interaction field palette with an actual original
one-port realization for each finite label. -/
structure PlacedUnaryPalette (R : ResiduePalette P) where
  leftFields : List (Fin l → P.field.K)
  rightFields : List (Fin r → P.field.K)
  left_grade : Fin leftFields.length → Fin R.leftOrder
  right_grade : Fin rightFields.length → Fin R.rightOrder
  leftPlacement : ∀ j, PlacedUnaryField R false (left_grade j).val
    (leftFields.get j ∘ leftUnaryIndex)
  rightPlacement : ∀ j, PlacedUnaryField R true (right_grade j).val
    (rightFields.get j ∘ rightUnaryIndex)

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R)

/-- The presentation with the field alphabets of the palette. -/
def presentation : Presentation l r :=
  {P with leftFields := A.leftFields, rightFields := A.rightFields}

/-- The residue palette of the presentation, with the shore orders of the root data. -/
def residuePalette : ResiduePalette A.presentation where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade j := (A.left_grade j).val
  right_grade j := (A.right_grade j).val
  leftGrade_lt j := (A.left_grade j).isLt
  rightGrade_lt j := (A.right_grade j).isLt

theorem cast_map_sum {I : Type*} (grade : I → ℕ) (order : ℕ) (word : List I) :
    ((word.map grade).sum : ZMod order) = (word.map (fun i => (grade i : ZMod order))).sum := by
  induction word with
  | nil => simp [List.sum_nil]
  | cons i w ih => simp [Nat.cast_add,ih]

/-- Any original left word of the paid label list has a native
realization, keeping its total legal grade. -/
def leftWordPlacement (word : List (Fin A.leftFields.length)) :
    PlacedUnaryField R false ((word.map (fun i => (A.left_grade i).val)).sum : ZMod R.leftOrder)
      (gradedProductTable A.leftFields word ∘ leftUnaryIndex) := by
  have grade := cast_map_sum (fun i => (A.left_grade i).val) R.leftOrder word
  have table (x : Colour l r false) :
      (word.map (fun i => A.leftFields.get i (leftUnaryIndex x))).prod =
        (gradedProductTable A.leftFields word ∘ leftUnaryIndex) x :=
    (gradedProductTable_apply _ _ _).symm
  exact grade.symm ▸ (funext table) ▸ PlacedUnaryField.ofWordFamily (R := R) (side := false)
    (fun i => ((A.left_grade i).val : ZMod R.leftOrder)) (fun i => A.leftFields.get i ∘ leftUnaryIndex)
    A.leftPlacement word

/-- An arbitrary right word is paid by its original unary
placements on the right shore. -/
def rightWordPlacement (word : List (Fin A.rightFields.length)) :
    PlacedUnaryField R true ((word.map (fun i => (A.right_grade i).val)).sum : ZMod R.rightOrder)
      (gradedProductTable A.rightFields word ∘ rightUnaryIndex) := by
  have grade := cast_map_sum (fun i => (A.right_grade i).val) R.rightOrder word
  have table (x : Colour l r true) :
      (word.map (fun i => A.rightFields.get i (rightUnaryIndex x))).prod =
        (gradedProductTable A.rightFields word ∘ rightUnaryIndex) x :=
    (gradedProductTable_apply _ _ _).symm
  exact grade.symm ▸ (funext table) ▸ PlacedUnaryField.ofWordFamily (R := R) (side := true)
    (fun i => ((A.right_grade i).val : ZMod R.rightOrder)) (fun i => A.rightFields.get i ∘ rightUnaryIndex)
    A.rightPlacement word

end PlacedUnaryPalette
end SymPlGH.TwoSorted
