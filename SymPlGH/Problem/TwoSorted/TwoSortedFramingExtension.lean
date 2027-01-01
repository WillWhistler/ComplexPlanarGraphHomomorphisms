module

public import SymPlGH.Problem.TwoSorted.TwoSortedConstructedFraming
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable
public import SymPlGH.Problem.FixedPowerExtension

/-!
# Exact framing and local raw type in a fixed overfield

The two shift generators are derived from actual unmarked unary
gadget rays and represented by literal mark words and pendants.
Their gauge roots are chosen once in a common exact overfield.
The same coefficient transport applies at each ordered boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {F : ExactFieldPresentation} (embed : P.field.K →+* F.K)

/-- Product root resources carried to the coefficient extension. -/
def ProductRootResources.coefficientExtend (H : ProductRootResources P) :
    ProductRootResources (P.coefficientExtend embed) where
  leftOrder := H.leftOrder
  leftPositive := H.leftPositive
  leftRootOrZero := by
    intro m x
    obtain ⟨mark,rfl⟩ := (coefficientLeftLabel embed).surjective m
    rw [coefficientLeftLabel_get]
    rcases H.leftRootOrZero mark x with zero | root
    · exact Or.inl ((congrArg embed zero).trans (map_zero embed))
    · exact Or.inr ((map_pow embed _ _).symm.trans ((congrArg embed root).trans (map_one embed)))
  rightOrder := H.rightOrder
  rightPositive := H.rightPositive
  rightRootOrZero := by
    intro m y
    obtain ⟨mark,rfl⟩ := (coefficientRightLabel embed).surjective m
    rw [coefficientRightLabel_get]
    rcases H.rightRootOrZero mark y with zero | root
    · exact Or.inl ((congrArg embed zero).trans (map_zero embed))
    · exact Or.inr ((map_pow embed _ _).symm.trans ((congrArg embed root).trans (map_one embed)))

variable {side : Bool}

/-- An unmarked unary carried to the coefficient extension. -/
def UnmarkedUnary.coefficientExtend (U : UnmarkedUnary R side) :
    UnmarkedUnary (R.coefficientExtend embed) side :=
  ⟨U.gadget.coefficientExtend embed,(U.gadget.coefficientExtend_unmarked_iff embed).mpr U.unmarked⟩

/-- Coefficient extension maps unary values. -/
theorem UnmarkedUnary.value_coefficientExtend (U : UnmarkedUnary R side) (x : Colour l r side) :
    (U.coefficientExtend embed).value x = embed (U.value x) :=
  U.gadget.coefficientExtend_tensor embed (fun _ => x.val)

def coefficientShoreLabel (side : Bool) :
    ShoreMark P side ≃ ShoreMark (P.coefficientExtend embed) side :=
  match side with
  | false => coefficientLeftLabel embed
  | true => coefficientRightLabel embed

private theorem shoreGrade_coefficient (mark : ShoreMark P side) :
    (R.coefficientExtend embed).shoreGrade side (coefficientShoreLabel embed side mark) =
      R.shoreGrade side mark := by
  cases side
  · exact congrArg R.left_grade ((coefficientLeftLabel embed).symm_apply_apply mark)
  · exact congrArg R.right_grade ((coefficientRightLabel embed).symm_apply_apply mark)

private theorem shoreWordValue_coefficient (marks : List (ShoreMark P side)) (x : Colour l r side) :
    shoreWordValue (P.coefficientExtend embed) side (marks.map (coefficientShoreLabel embed side)) x =
      embed (shoreWordValue P side marks x) := by
  obtain ⟨x,typed⟩ := x
  cases side
  · rcases x with x | x
    · calc
        _ = gradedProductTable (P.coefficientExtend embed).leftFields (marks.map (coefficientLeftLabel embed)) x :=
          shoreWordValue_left _ _
        _ = embed (gradedProductTable P.leftFields marks x) := coefficientLeftWord_get embed marks x
        _ = _ := congrArg embed (shoreWordValue_left marks x).symm
    · cases typed
  · rcases x with x | y
    · cases typed
    · calc
        _ = gradedProductTable (P.coefficientExtend embed).rightFields (marks.map (coefficientRightLabel embed)) y :=
          shoreWordValue_right _ _
        _ = embed (gradedProductTable P.rightFields marks y) := coefficientRightWord_get embed marks y
        _ = _ := congrArg embed (shoreWordValue_right marks y).symm

/-- An effective product carried to the coefficient extension. -/
def EffectiveProduct.coefficientExtend (W : EffectiveProduct R side) :
    EffectiveProduct (R.coefficientExtend embed) side :=
  ⟨W.marks.map (coefficientShoreLabel embed side),W.pendant.coefficientExtend embed⟩

/-- Coefficient extension keeps residues. -/
theorem EffectiveProduct.residue_coefficientExtend (W : EffectiveProduct R side) :
    (W.coefficientExtend embed).residue = W.residue := by
  have grades :
      (W.marks.map (coefficientShoreLabel embed side)).map ((R.coefficientExtend embed).shoreGrade side) =
        W.marks.map (R.shoreGrade side) := by
    rw [List.map_map]
    exact congrArg (fun f => W.marks.map f) (funext fun m => shoreGrade_coefficient embed m)
  simp [EffectiveProduct.residue,EffectiveProduct.markGrade,EffectiveProduct.coefficientExtend,
    grades,UnmarkedUnary.coefficientExtend,UnmarkedUnary.degree,ResidueBoundaryGadget.coefficientExtend,
    FieldedInput.coefficientEquiv]
  rfl

/-- Coefficient extension maps effect values. -/
theorem EffectiveProduct.value_coefficientExtend (W : EffectiveProduct R side) (x : Colour l r side) :
    (W.coefficientExtend embed).value x = embed (W.value x) := by
  simp only [EffectiveProduct.value,EffectiveProduct.coefficientExtend,shoreWordValue_coefficient,
    UnmarkedUnary.value_coefficientExtend,map_mul]

/-- Extending coefficients preserves the actual normalized shift,
its residue and its common power. -/
def NormalizedEffectiveShift.coefficientExtend {grade : ZMod (R.shoreOrder side)}
    (S : NormalizedEffectiveShift R side grade) :
    NormalizedEffectiveShift (R.coefficientExtend embed) side grade where
  product := S.product.coefficientExtend embed
  residue := (S.product.residue_coefficientExtend embed).trans S.residue
  base := S.base
  nonzero x := by
    rw [EffectiveProduct.value_coefficientExtend]
    exact (map_ne_zero embed).mpr (S.nonzero x)
  order := S.order
  positive := S.positive
  periodic x := by
    rw [EffectiveProduct.value_coefficientExtend,EffectiveProduct.value_coefficientExtend,
      ← map_div₀,← map_pow,S.periodic,map_one]

/-- The coefficient extension of a normalized effective shift has the embedded table. -/
theorem NormalizedEffectiveShift.table_coefficientExtend {grade : ZMod (R.shoreOrder side)}
    (S : NormalizedEffectiveShift R side grade) (x : Colour l r side) :
    (S.coefficientExtend embed).table x = embed (S.table x) := by
  simp only [NormalizedEffectiveShift.table,NormalizedEffectiveShift.coefficientExtend,
    EffectiveProduct.value_coefficientExtend,map_div₀]

end SymPlGH.TwoSorted
