module

public import SymPlGH.Problem.Cyclic.CyclicMarkTags
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette

/-!
# Local instances and their full cyclic grade annotations

The tag records the residue of an incident half-edge count taken
with opposite sign at the placement. A legal annotation erases to a
locally legal instance. The lift preserves the graph and the mark
product at every vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)

/-- Actual vertex mark rows together with their full-period tags. -/
structure CyclicTaggedInput where
  graph : PlaneInput
  left : Fin graph.val.leftVertices → List (Fin P.leftFields.length × Fin period)
  right : Fin graph.val.rightVertices → List (Fin P.rightFields.length × Fin period)
  leftLift : ∀ v entry, entry ∈ left v → entry.2.val ≡ R.left_grade entry.1 [MOD R.leftOrder]
  rightLift : ∀ v entry, entry ∈ right v → entry.2.val ≡ R.right_grade entry.1 [MOD R.rightOrder]
  leftClosed : ∀ v, ((left v).map fun entry => entry.2.val).sum ≡ graph.val.leftDegree v [MOD period]
  rightClosed : ∀ v, ((right v).map fun entry => entry.2.val).sum ≡ graph.val.rightDegree v [MOD period]

namespace CyclicTaggedInput

variable {R period}

/-- Keep the actual graph and forget only the recorded lifts of the grades. -/
def fieldedInput (input : CyclicTaggedInput R period) : FieldedInput P where
  graph := input.graph
  leftMarks v := (input.left v).map Prod.fst
  rightMarks v := (input.right v).map Prod.fst

/-- Full-period closure implies the local residue law on both shores. -/
def localInput (input : CyclicTaggedInput R period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) : ResidueInput R :=
  ⟨input.fieldedInput,
    fun v => cyclicTaggedWord_erase_legal R.left_grade leftDivides (input.left v)
      (fun _ h => input.leftLift v _ h) (input.leftClosed v),
    fun v => cyclicTaggedWord_erase_legal R.right_grade rightDivides (input.right v)
      (fun _ h => input.rightLift v _ h) (input.rightClosed v)⟩

/-- Tag every legal mark word. Empty rows take a grade-zero unit. -/
def ofLocal (positive : 0 < period) (leftDivides : R.leftOrder ∣ period)
    (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (input : ResidueInput R) : CyclicTaggedInput R period where
  graph := input.val.graph
  left v := cyclicTaggedWord R.left_grade leftUnit positive R.leftPositive leftDivides
    (input.val.graph.val.leftDegree v) (input.val.leftMarks v)
  right v := cyclicTaggedWord R.right_grade rightUnit positive R.rightPositive rightDivides
    (input.val.graph.val.rightDegree v) (input.val.rightMarks v)
  leftLift v := (cyclicTaggedWord_legal R.left_grade leftUnit positive R.leftPositive
    leftDivides left_grade _ _ (input.property.1 v)).1
  rightLift v := (cyclicTaggedWord_legal R.right_grade rightUnit positive R.rightPositive
    rightDivides right_grade _ _ (input.property.2 v)).1
  leftClosed v := (cyclicTaggedWord_legal R.left_grade leftUnit positive R.leftPositive
    leftDivides left_grade _ _ (input.property.1 v)).2
  rightClosed v := (cyclicTaggedWord_legal R.right_grade rightUnit positive R.rightPositive
    rightDivides right_grade _ _ (input.property.2 v)).2

/-- Closing the degree with tags leaves the old fielded partition sum. -/
theorem ofLocal_value (positive : 0 < period) (leftDivides : R.leftOrder ∣ period)
    (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (leftValue : ∀ x, P.leftFields.get leftUnit x = 1)
    (rightValue : ∀ y, P.rightFields.get rightUnit y = 1)
    (input : ResidueInput R) :
    fieldedValue P (ofLocal positive leftDivides rightDivides leftUnit rightUnit
      left_grade right_grade input).fieldedInput = residueValue R input := by
  change _ = fieldedValue P input.val
  rw [fieldedValue_eq_weightedBaseValue,fieldedValue_eq_weightedBaseValue]
  apply congrArg₂ (input.val.graph.val.weightedBaseValue
    (Classical.choose input.val.graph.property) P.block)
  · funext v x
    simpa only [ofLocal,fieldedInput,List.map_map,Function.comp_def] using
      cyclicTaggedWord_product R.left_grade leftUnit positive R.leftPositive leftDivides
        (input.val.graph.val.leftDegree v) (input.val.leftMarks v)
        (fun mark => P.leftFields.get mark x) (leftValue x)
  · funext v y
    simpa only [ofLocal,fieldedInput,List.map_map,Function.comp_def] using
      cyclicTaggedWord_product R.right_grade rightUnit positive R.rightPositive rightDivides
        (input.val.graph.val.rightDegree v) (input.val.rightMarks v)
        (fun mark => P.rightFields.get mark y) (rightValue y)

end CyclicTaggedInput
end SymPlGH.TwoSorted
