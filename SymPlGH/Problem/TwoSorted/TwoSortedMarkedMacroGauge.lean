module

public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryMacro

/-!
# Compare a closed marked macro query with a framed value

The private rooted read is evaluated on the typed root colour.
If its effective local table equals the desired gauged source table
times a fixed scalar, the query has the product of those scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedMacroAssembly

open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {base : PlaneInput} {same opposite : ℕ} (C : MarkedMacroAssembly R base same opposite)

@[simp] theorem left_colour_tag (i : Fin l) :
    TwinPhaseCompletionData.nativeColourTag (Fin.castAdd r i) = 0 :=
  nativeColourTag_finSumFinEquiv (.inl i)

@[simp] theorem right_colour_tag (i : Fin r) :
    TwinPhaseCompletionData.nativeColourTag (Fin.natAdd l i) = 1 :=
  nativeColourTag_finSumFinEquiv (.inr i)

private theorem left_weights (v : Fin base.val.leftVertices) :
    (fun site => sideSupportedWeight (VariableMacroWeights.privateSide (.inl v) site)
      (C.weights.privateWeight (.inl v) site)) = (C.left v).privateWeight := by
  funext site x
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases site with i | i <;> rcases z with a | b
  all_goals
    simp [MarkedRootedMacro.privateWeight,VariableMacroWeights.privateSide,VariableMacroWeights.privateWeight,
      weights,supportedShoreWord,sideSupportedWeight,shoreSide,boolShoreTag,mergeShoreWeights]
  · exact (shoreWordValue_left _ _).symm
  · exact (shoreWordValue_right _ _).symm

private theorem right_weights (v : Fin base.val.rightVertices) :
    (fun site => sideSupportedWeight (VariableMacroWeights.privateSide (.inr v) site)
      (C.weights.privateWeight (.inr v) site)) = (C.right v).privateWeight := by
  funext site x
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases site with i | i <;> rcases z with a | b
  all_goals
    simp [MarkedRootedMacro.privateWeight,VariableMacroWeights.privateSide,VariableMacroWeights.privateWeight,
      weights,supportedShoreWord,sideSupportedWeight,shoreSide,boolShoreTag,mergeShoreWeights]
  · exact (shoreWordValue_right _ _).symm
  · exact (shoreWordValue_left _ _).symm

/-- An effective left table consists of the root mark word times
the supported private rooted sum. -/
theorem effectiveLeft_eq (v : Fin base.val.leftVertices) (x : Fin l) :
    C.weights.effectiveLeft C.leftCode C.rightCode P.block v x =
      gradedProductTable P.leftFields (C.left v).rootMarks x *
        (C.left v).rootedValue ⟨.inl x,rfl⟩ := by
  unfold VariableMacroWeights.effectiveLeft VariableMacroWeights.read
  rw [C.left_weights]
  rfl

/-- An effective right table uses the analogous private rooted sum. -/
theorem effectiveRight_eq (v : Fin base.val.rightVertices) (y : Fin r) :
    C.weights.effectiveRight C.leftCode C.rightCode P.block v y =
      gradedProductTable P.rightFields (C.right v).rootMarks y *
        (C.right v).rootedValue ⟨.inr y,rfl⟩ := by
  unfold VariableMacroWeights.effectiveRight VariableMacroWeights.read
  rw [C.right_weights]
  rfl

end SymPlGH.TwoSorted.MarkedMacroAssembly
