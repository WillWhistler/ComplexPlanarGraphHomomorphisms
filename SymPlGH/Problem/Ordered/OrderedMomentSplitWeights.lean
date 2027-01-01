module

public import SymPlGH.Problem.Ordered.OrderedMomentSplit
public import SymPlGH.Problem.Native.NativeSplitClassWeights
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Moment products read from a split private vertex

A nonempty word carries its exact product of moments. The empty
word is represented by the zeroth moment and contributes its
common fibre cardinality as a scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d n : ℕ} (D : TwinPhaseCompletionData F l r c d)
    {word : Fin n → Bool}

/-- The two nonzero zeroth moments, independent of the class on
each shore. -/
structure UniformZerothMoments where
  left : F.Kˣ
  right : F.Kˣ
  leftMoment : ∀ i, classMoment D.leftClass D.leftPhase i 0 = (left : F.K)
  rightMoment : ∀ j, classMoment D.rightClass D.rightPhase j 0 = (right : F.K)

/-- Class moments depend only on the residue of the grade. -/
theorem physicalClassMoment_modEq (x : Fin c ⊕ Fin d) {a b : ℕ} (same : a ≡ b [MOD D.period]) :
    D.physicalClassMoment x a = D.physicalClassMoment x b := by
  rcases x with i | j
  · rw [D.physicalClassMoment_left,D.physicalClassMoment_left]
    exact classMoment_eq_of_modEq _ _ _ D.leftPhase_pow same i
  · rw [D.physicalClassMoment_right,D.physicalClassMoment_right]
    exact classMoment_eq_of_modEq _ _ _ D.rightPhase_pow same j

variable {D} {H : D.MomentBoundary (word := word)}

/-- The product of the physical class moments of the grades marked at a vertex. -/
def momentProductAt (v : ShoreVertices H.input.graph.val) (x : Fin c ⊕ Fin d) : F.K :=
  ((vertexMomentGrades H v).map (D.physicalClassMoment x)).prod

/-- The scale of a private vertex with empty word: the uniform zeroth moment of its shore, and one
    otherwise. -/
def emptyWordScale (Z : D.UniformZerothMoments) (v : ShoreVertices H.input.graph.val) : F.K :=
  if v ∉ Set.range H.ports ∧ vertexMomentGrades H v = [] then
    if shoreSide v then Z.right else Z.left
  else 1

/-- The empty word scale is nonzero. -/
theorem emptyWordScale_ne_zero (Z : D.UniformZerothMoments) (v : ShoreVertices H.input.graph.val) :
    emptyWordScale (H := H) Z v ≠ 0 := by
  unfold emptyWordScale
  split_ifs <;> simp

namespace OrderedMomentSplit

variable (S : D.OrderedMomentSplit H)

/-- The vertex weight of the split: at a private vertex the product of the moments of its blocks,
    and one at a port. -/
def weight (v : ShoreVertices H.input.graph.val) (x : Fin c ⊕ Fin d) : F.K :=
  if interior : v ∉ Set.range H.ports then
    ∏ i, D.physicalClassMoment x (S.size ⟨v,interior⟩ i)
  else 1

/-- The weight of a private site at colour `x` is the product of the physical class moments of `x`
    at the sizes of the site. -/
theorem weight_private (v : PrivateSites H) (x : Fin c ⊕ Fin d) :
    S.weight v.val x = ∏ i, D.physicalClassMoment x (S.size v i) := by
  simp only [weight,dite_eq_left v.property]

/-- Terminal sites have weight 1. -/
theorem weight_terminal (i : Fin n) (x : Fin c ⊕ Fin d) : S.weight (H.ports i) x = 1 := by
  simp only [weight,Set.mem_range_self,not_true_eq_false,dite_false]

/-- The private weight is the moment product, corrected by the degree-zero moment for an empty
    word. -/
theorem privateWeight_eq_momentProduct (v : PrivateSites H) (x : Fin c ⊕ Fin d) :
    S.weight v.val x =
      (if vertexMomentGrades H v.val = [] then D.physicalClassMoment x 0 else 1) * momentProductAt v.val x := by
  rw [S.weight_private]
  calc
    _ = ∏ i, D.physicalClassMoment x ((privateMomentWord H v).grade i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact D.physicalClassMoment_modEq x (S.residues v i)
    _ = _ := MomentWord.ofList_product _ _

private theorem zerothMoment_read (Z : D.UniformZerothMoments) (v : ShoreVertices H.input.graph.val)
    (x : Fin c ⊕ Fin d) (fits : shoreSide x = shoreSide v) :
    D.physicalClassMoment x 0 = if shoreSide v then (Z.right : F.K) else Z.left := by
  rcases v with v | v <;> rcases x with x | x
  · exact (D.physicalClassMoment_left x 0).trans (Z.leftMoment x)
  · cases fits
  · cases fits
  · exact (D.physicalClassMoment_right x 0).trans (Z.rightMoment x)

/-- The split weight is the empty word scale times the moment product. -/
theorem weight_eq_scaledProduct (Z : D.UniformZerothMoments) (bare : H.UnmarkedTerminals)
    (v : ShoreVertices H.input.graph.val) (x : Fin c ⊕ Fin d) (fits : shoreSide x = shoreSide v) :
    S.weight v x = emptyWordScale Z v * momentProductAt v x := by
  by_cases privateSite : v ∉ Set.range H.ports
  · rw [S.privateWeight_eq_momentProduct ⟨v,privateSite⟩,zerothMoment_read Z v x fits]
    by_cases empty : vertexMomentGrades H v = [] <;> simp [emptyWordScale,privateSite,empty]
  · have mem := not_not.mp privateSite
    obtain ⟨i,rfl⟩ := mem
    rw [S.weight_terminal]
    have empty : vertexMomentGrades H (H.ports i) = [] := by
      rcases h : H.ports i with v | v
      · have marks := bare.1 v ⟨i,h⟩
        simp [vertexMomentGrades,marks]
      · have marks := bare.2 v ⟨i,h⟩
        simp [vertexMomentGrades,marks]
    simp [emptyWordScale,momentProductAt,empty]

set_option backward.isDefEq.respectTransparency false in
private theorem momentProduct_left (v : Fin H.input.graph.val.leftVertices) (x : Fin c) :
    momentProductAt (.inl v) (.inl x) =
      gradedProductTable D.completedPresentation.leftFields (H.input.leftMarks v) x := by
  rw [gradedProductTable_apply]
  simp only [momentProductAt,vertexMomentGrades,Sum.elim_inl,List.map_map,
    completedPresentation,List.get_ofFn]
  apply congrArg List.prod
  refine List.map_congr_left (fun mark _ => ?_)
  exact D.physicalClassMoment_left x mark.val

set_option backward.isDefEq.respectTransparency false in
private theorem momentProduct_right (v : Fin H.input.graph.val.rightVertices) (x : Fin d) :
    momentProductAt (.inr v) (.inr x) =
      gradedProductTable D.completedPresentation.rightFields (H.input.rightMarks v) x := by
  rw [gradedProductTable_apply]
  simp only [momentProductAt,vertexMomentGrades,Sum.elim_inr,List.map_map,
    completedPresentation,List.get_ofFn]
  apply congrArg List.prod
  refine List.map_congr_left (fun mark _ => ?_)
  exact D.physicalClassMoment_right x mark.val

/-- The total scale of the split: the product of the empty-word scales of all vertices. -/
def scalar (Z : D.UniformZerothMoments) : F.K :=
  (∏ v : Fin H.input.graph.val.leftVertices, emptyWordScale (H := H) Z (.inl v)) *
    ∏ v : Fin H.input.graph.val.rightVertices, emptyWordScale (H := H) Z (.inr v)

/-- The zeroth moment scalar is nonzero. -/
theorem scalar_ne_zero (Z : D.UniformZerothMoments (F := F) (c := c) (d := d)) :
    scalar (H := H) Z ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => emptyWordScale_ne_zero Z _))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => emptyWordScale_ne_zero Z _))

/-- The split row weights read the original moment-product tensor,
with exactly the empty-word factors. -/
theorem weightedRead_eq_tensor (Z : D.UniformZerothMoments) (bare : H.UnmarkedTerminals)
    (pins : Fin n → Fin c ⊕ Fin d) :
    H.weightedRead D.core (fun v x => S.weight (.inl v) (.inl x))
        (fun v x => S.weight (.inr v) (.inr x)) pins =
      scalar (H := H) Z * (show F.K from H.tensor pins) := by
  rw [H.tensor_eq_weightedRead]
  have left (v : Fin H.input.graph.val.leftVertices) (x : Fin c) :
      S.weight (.inl v) (.inl x) = emptyWordScale Z (.inl v) *
        (show F.K from gradedProductTable D.completedPresentation.leftFields (H.input.leftMarks v) x) :=
    (S.weight_eq_scaledProduct Z bare (.inl v) (.inl x) rfl).trans
      (congrArg (_ * ·) (momentProduct_left v x))
  have right (v : Fin H.input.graph.val.rightVertices) (x : Fin d) :
      S.weight (.inr v) (.inr x) = emptyWordScale Z (.inr v) *
        (show F.K from gradedProductTable D.completedPresentation.rightFields (H.input.rightMarks v) x) :=
    (S.weight_eq_scaledProduct Z bare (.inr v) (.inr x) rfl).trans
      (congrArg (_ * ·) (momentProduct_right v x))
  simp_rw [left,right]
  exact H.weightedRead_mul_vertexScalars (K := F.K) D.core _ _ _ _ pins

end OrderedMomentSplit
end SymPlGH.TwoSorted.TwinPhaseCompletionData
