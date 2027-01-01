module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Normalizing actual boundary moment words

Normalizing each marked row divides by a fixed nonzero factor.
The ordered drawing, ports, and degree grades are unchanged.
A word with no marks has factor one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d n : ℕ} (D : TwinPhaseCompletionData F l r c d)
    {word : Fin n → Bool}

def unnormalizeLeft : Fin D.normalizedCompletedPresentation.leftFields.length →
    Fin D.completedPresentation.leftFields.length :=
  Fin.cast (D.normalizedCompleted_leftFields_length.trans D.completed_leftFields_length.symm)

def unnormalizeRight : Fin D.normalizedCompletedPresentation.rightFields.length →
    Fin D.completedPresentation.rightFields.length :=
  Fin.cast (D.normalizedCompleted_rightFields_length.trans D.completed_rightFields_length.symm)

/-- The boundary gadget over the original palette. -/
def denormalizeBoundary (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    ResidueBoundaryGadget D.completedPalette word :=
  G.retableOnGraph (fun v => (G.input.leftMarks v).map D.unnormalizeLeft)
    (fun v => (G.input.rightMarks v).map D.unnormalizeRight) (by
      constructor
      · intro v away
        simpa only [List.map_map,Function.comp_def,unnormalizeLeft,
          completedPalette,normalizedCompletedPalette,Fin.val_cast] using G.legal.1 v away
      · intro v away
        simpa only [List.map_map,Function.comp_def,unnormalizeRight,
          completedPalette,normalizedCompletedPalette,Fin.val_cast] using G.legal.2 v away)

/-- Denormalized boundaries have unmarked terminals. -/
theorem denormalizeBoundary_unmarked (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    (bare : G.UnmarkedTerminals) : (D.denormalizeBoundary G).UnmarkedTerminals := by
  constructor
  · intro v h
    change (G.input.leftMarks v).map D.unnormalizeLeft = []
    rw [bare.1 v h,List.map_nil]
  · intro v h
    change (G.input.rightMarks v).map D.unnormalizeRight = []
    rw [bare.2 v h,List.map_nil]

def leftWordScale (marks : List (Fin D.normalizedCompletedPresentation.leftFields.length)) :
    F.K :=
  (marks.map (fun m => D.leftResidueDivisor (Fin.cast D.normalizedCompleted_leftFields_length m))).prod

def rightWordScale (marks : List (Fin D.normalizedCompletedPresentation.rightFields.length)) :
    F.K :=
  (marks.map (fun m => D.rightResidueDivisor (Fin.cast D.normalizedCompleted_rightFields_length m))).prod

private theorem leftWordScale_ne_zero (marks : List (Fin D.normalizedCompletedPresentation.leftFields.length)) :
    D.leftWordScale marks ≠ 0 := by
  induction marks with
  | nil => exact one_ne_zero
  | cons a t ih =>
    exact mul_ne_zero (D.leftResidueDivisor_ne_zero _) ih

private theorem rightWordScale_ne_zero (marks : List (Fin D.normalizedCompletedPresentation.rightFields.length)) :
    D.rightWordScale marks ≠ 0 := by
  induction marks with
  | nil => exact one_ne_zero
  | cons a t ih =>
    exact mul_ne_zero (D.rightResidueDivisor_ne_zero _) ih

set_option backward.isDefEq.respectTransparency false in
private theorem leftMomentWord_factor (marks : List (Fin D.normalizedCompletedPresentation.leftFields.length))
    (x : Fin c) :
    (show F.K from gradedProductTable D.completedPresentation.leftFields (marks.map D.unnormalizeLeft) x) =
      D.leftWordScale marks *
        (show F.K from gradedProductTable D.normalizedCompletedPresentation.leftFields marks x) := by
  rw [gradedProductTable_apply,gradedProductTable_apply]
  have factor (m : Fin D.normalizedCompletedPresentation.leftFields.length) :
      (show F.K from D.completedPresentation.leftFields.get (D.unnormalizeLeft m) x) =
        D.leftResidueDivisor (Fin.cast D.normalizedCompleted_leftFields_length m) *
          (show F.K from D.normalizedCompletedPresentation.leftFields.get m x) := by
    simp only [completedPresentation,normalizedCompletedPresentation,List.get_ofFn]
    let residue := Fin.cast D.normalizedCompleted_leftFields_length m
    change classMoment D.leftClass D.leftPhase x residue.val =
      D.leftResidueDivisor residue * D.normalizedLeftMoment residue x
    rw [normalizedLeftMoment,mul_comm,div_mul_cancel₀ _ (D.leftResidueDivisor_ne_zero _)]
  let source (m : Fin D.normalizedCompletedPresentation.leftFields.length) : F.K :=
    D.completedPresentation.leftFields.get (D.unnormalizeLeft m) x
  let normal (m : Fin D.normalizedCompletedPresentation.leftFields.length) : F.K :=
    D.normalizedCompletedPresentation.leftFields.get m x
  let scale (m : Fin D.normalizedCompletedPresentation.leftFields.length) : F.K :=
    D.leftResidueDivisor (Fin.cast D.normalizedCompleted_leftFields_length m)
  simp only [List.map_map]
  change (marks.map source).prod = (marks.map scale).prod * (marks.map normal).prod
  have equal : source = fun m => scale m * normal m := funext factor
  rw [equal,List.prod_map_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem rightMomentWord_factor (marks : List (Fin D.normalizedCompletedPresentation.rightFields.length))
    (x : Fin d) :
    (show F.K from gradedProductTable D.completedPresentation.rightFields (marks.map D.unnormalizeRight) x) =
      D.rightWordScale marks *
        (show F.K from gradedProductTable D.normalizedCompletedPresentation.rightFields marks x) := by
  rw [gradedProductTable_apply,gradedProductTable_apply]
  have factor (m : Fin D.normalizedCompletedPresentation.rightFields.length) :
      (show F.K from D.completedPresentation.rightFields.get (D.unnormalizeRight m) x) =
        D.rightResidueDivisor (Fin.cast D.normalizedCompleted_rightFields_length m) *
          (show F.K from D.normalizedCompletedPresentation.rightFields.get m x) := by
    simp only [completedPresentation,normalizedCompletedPresentation,List.get_ofFn]
    let residue := Fin.cast D.normalizedCompleted_rightFields_length m
    change classMoment D.rightClass D.rightPhase x residue.val =
      D.rightResidueDivisor residue * D.normalizedRightMoment residue x
    rw [normalizedRightMoment,mul_comm,div_mul_cancel₀ _ (D.rightResidueDivisor_ne_zero _)]
  let source (m : Fin D.normalizedCompletedPresentation.rightFields.length) : F.K :=
    D.completedPresentation.rightFields.get (D.unnormalizeRight m) x
  let normal (m : Fin D.normalizedCompletedPresentation.rightFields.length) : F.K :=
    D.normalizedCompletedPresentation.rightFields.get m x
  let scale (m : Fin D.normalizedCompletedPresentation.rightFields.length) : F.K :=
    D.rightResidueDivisor (Fin.cast D.normalizedCompleted_rightFields_length m)
  simp only [List.map_map]
  change (marks.map source).prod = (marks.map scale).prod * (marks.map normal).prod
  have equal : source = fun m => scale m * normal m := funext factor
  rw [equal,List.prod_map_mul]

/-- The normalization factor of a boundary gadget. -/
def boundaryNormalizationFactor (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) : F.K :=
  (∏ v : Fin G.input.graph.val.leftVertices, D.leftWordScale (G.input.leftMarks v)) *
    ∏ v : Fin G.input.graph.val.rightVertices, D.rightWordScale (G.input.rightMarks v)

/-- The boundary normalization factor is nonzero. -/
theorem boundaryNormalizationFactor_ne_zero
    (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    D.boundaryNormalizationFactor G ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => D.leftWordScale_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => D.rightWordScale_ne_zero _))

set_option backward.isDefEq.respectTransparency false in
/-- The same graph in the original moment palette is a nonzero
scalar multiple of the normalized tensor, even with arbitrary words. -/
theorem denormalizeBoundary_tensor (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    (fun pins => ((D.denormalizeBoundary G).tensor pins : F.K)) =
      @SMul.smul F.K ((Fin n → Fin c ⊕ Fin d) → F.K) inferInstance (D.boundaryNormalizationFactor G) G.tensor := by
  funext pins
  let H := D.denormalizeBoundary G
  let normalLeft (v : Fin G.input.graph.val.leftVertices) (x : Fin c) : F.K :=
    gradedProductTable D.normalizedCompletedPresentation.leftFields (G.input.leftMarks v) x
  let normalRight (v : Fin G.input.graph.val.rightVertices) (x : Fin d) : F.K :=
    gradedProductTable D.normalizedCompletedPresentation.rightFields (G.input.rightMarks v) x
  let sourceLeft (v : Fin G.input.graph.val.leftVertices) (x : Fin c) : F.K :=
    gradedProductTable D.completedPresentation.leftFields (H.input.leftMarks v) x
  let sourceRight (v : Fin G.input.graph.val.rightVertices) (x : Fin d) : F.K :=
    gradedProductTable D.completedPresentation.rightFields (H.input.rightMarks v) x
  let leftScale (v : Fin G.input.graph.val.leftVertices) := D.leftWordScale (G.input.leftMarks v)
  let rightScale (v : Fin G.input.graph.val.rightVertices) := D.rightWordScale (G.input.rightMarks v)
  have left : sourceLeft = fun v x => leftScale v * normalLeft v x :=
    funext fun v => funext fun x => D.leftMomentWord_factor (G.input.leftMarks v) x
  have right : sourceRight = fun v x => rightScale v * normalRight v x :=
    funext fun v => funext fun x => D.rightMomentWord_factor (G.input.rightMarks v) x
  let original : F.K := H.tensor pins
  let normalized : F.K := G.tensor pins
  have target : normalized = G.weightedRead D.core normalLeft normalRight pins :=
    G.tensor_eq_weightedRead pins
  change original = D.boundaryNormalizationFactor G * normalized
  calc
    _ = G.weightedRead D.core sourceLeft sourceRight pins := H.tensor_eq_weightedRead pins
    _ = _ := by
      rw [left,right]
      exact (G.weightedRead_mul_vertexScalars D.core normalLeft normalRight leftScale rightScale pins).trans
        (congrArg (D.boundaryNormalizationFactor G * ·) target.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The unmarked normalized rays lie among the completed rays. -/
theorem unmarkedNormalizedRays_subset_completed :
    (show Set (Submodule F.K ((Fin n → Fin c ⊕ Fin d) → F.K)) from
      ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word) ⊆
    (show Set (Submodule F.K ((Fin n → Fin c ⊕ Fin d) → F.K)) from
      ResidueBoundaryGadget.unmarkedRays D.completedPalette word) := by
  rintro _ ⟨_,⟨G,bare,live,rfl⟩,rfl⟩
  let H := D.denormalizeBoundary G
  let source : (Fin n → Fin c ⊕ Fin d) → F.K := H.tensor
  let normal : (Fin n → Fin c ⊕ Fin d) → F.K := G.tensor
  have value : source = D.boundaryNormalizationFactor G • normal := D.denormalizeBoundary_tensor G
  have present : H.tensor ≠ 0 := by
    change source ≠ 0
    rw [value]
    exact smul_ne_zero (D.boundaryNormalizationFactor_ne_zero G) (show normal ≠ 0 from live)
  refine ⟨H.tensor,⟨H,D.denormalizeBoundary_unmarked G bare,present,rfl⟩,?_⟩
  change projectiveRay F.K source = projectiveRay F.K normal
  rw [value, projectiveRay_smul_nonzero F.K _ (D.boundaryNormalizationFactor_ne_zero G)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
