module

public import SymPlGH.Problem.Selected.SelectedUnarySeed
public import SymPlGH.Problem.Placed.PlacedUnaryProduct

/-!
# The original marked language inside a selected unary augmentation

Each original label has a representative of the same grade and table
in the product roster. Relabelling a word preserves both data at every
vertex and leaves the graph, ordered terminals, and pins intact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SelectedUnaryBank

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

open SymPlGH

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)

theorem leftLabel_exists (i : Fin P.leftFields.length) :
    ∃ j : Fin (Q).leftFields.length,
      (S).left_grade j = R.left_grade i ∧ (Q).leftFields.get j = P.leftFields.get i := by
  obtain ⟨j,grade,table⟩ := productOneTable_leftBase B.seed.presentation B.seed.residuePalette roots (B.oldLeftLabel i)
  exact ⟨j,grade.trans (B.oldLeftLabel_grade i),table.trans (B.oldLeftLabel_table i)⟩

theorem rightLabel_exists (i : Fin P.rightFields.length) :
    ∃ j : Fin (Q).rightFields.length,
      (S).right_grade j = R.right_grade i ∧ (Q).rightFields.get j = P.rightFields.get i := by
  obtain ⟨j,grade,table⟩ := productOneTable_rightBase B.seed.presentation B.seed.residuePalette roots (B.oldRightLabel i)
  exact ⟨j,grade.trans (B.oldRightLabel_grade i),table.trans (B.oldRightLabel_table i)⟩

/-- A left-shore representative for an original literal label. -/
def productOldLeft (i : Fin P.leftFields.length) : Fin (Q).leftFields.length :=
  (B.leftLabel_exists roots i).choose

/-- A right-shore representative for an original literal label. -/
def productOldRight (i : Fin P.rightFields.length) : Fin (Q).rightFields.length :=
  (B.rightLabel_exists roots i).choose

private theorem leftWord_grade (w : List (Fin P.leftFields.length)) :
    ((w.map (B.productOldLeft roots)).map (S).left_grade).sum = (w.map R.left_grade).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i _ => (B.leftLabel_exists roots i).choose_spec.1))

private theorem rightWord_grade (w : List (Fin P.rightFields.length)) :
    ((w.map (B.productOldRight roots)).map (S).right_grade).sum = (w.map R.right_grade).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i _ => (B.rightLabel_exists roots i).choose_spec.1))

private theorem leftWord_table (w : List (Fin P.leftFields.length)) :
    gradedProductTable (Q).leftFields (w.map (B.productOldLeft roots)) = gradedProductTable P.leftFields w := by
  funext x
  simp only [gradedProductTable_apply,List.map_map]
  exact congrArg List.prod (List.map_congr_left
    (fun i _ => congrFun (B.leftLabel_exists roots i).choose_spec.2 x))

private theorem rightWord_table (w : List (Fin P.rightFields.length)) :
    gradedProductTable (Q).rightFields (w.map (B.productOldRight roots)) = gradedProductTable P.rightFields w := by
  funext x
  simp only [gradedProductTable_apply,List.map_map]
  exact congrArg List.prod (List.map_congr_left
    (fun i _ => congrFun (B.rightLabel_exists roots i).choose_spec.2 x))

variable {n : ℕ} {word : Fin n → Bool}

end SymPlGH.TwoSorted.SelectedUnaryBank
