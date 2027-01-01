module

public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientPalette
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays
public import SymPlGH.Core.ProjectiveCoefficientExtension

/-!
# Actual ordered gadgets under coefficient extension

The typed ports and all incidence data are unchanged. Each tensor
entry in the extended language is the image of the same reading in
the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {F : ExactFieldPresentation} (embed : P.field.K →+* F.K) {word : Fin n → Bool}

/-- Keep the same actual ordered gadget and extend its coefficients. -/
def coefficientExtend (G : ResidueBoundaryGadget R word) :
    ResidueBoundaryGadget (R.coefficientExtend embed) word where
  input := FieldedInput.coefficientEquiv embed G.input
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := (R.lawOffBoundary_coefficientEquiv embed G.input _).mpr G.legal

private def coefficientRestrict (H : ResidueBoundaryGadget (R.coefficientExtend embed) word) :
    ResidueBoundaryGadget R word where
  input := (FieldedInput.coefficientEquiv embed).symm H.input
  ports := H.ports
  typed := H.typed
  ordered := H.ordered
  legal := by
    let labels := FieldedInput.coefficientEquiv embed
    let S := R.coefficientExtend embed
    apply (R.lawOffBoundary_coefficientEquiv embed (labels.symm H.input) _).mp
    constructor
    · intro v off
      have rows : (labels (labels.symm H.input)).leftMarks v = H.input.leftMarks v := by
        simp [labels,FieldedInput.coefficientEquiv,List.map_map,Function.comp_def]
      change (((labels (labels.symm H.input)).leftMarks v).map S.left_grade).sum % S.leftOrder =
        H.input.graph.val.leftDegree v % S.leftOrder
      rw [rows]
      exact H.legal.1 v off
    · intro v off
      have rows : (labels (labels.symm H.input)).rightMarks v = H.input.rightMarks v := by
        simp [labels,FieldedInput.coefficientEquiv,List.map_map,Function.comp_def]
      change (((labels (labels.symm H.input)).rightMarks v).map S.right_grade).sum % S.rightOrder =
        H.input.graph.val.rightDegree v % S.rightOrder
      rw [rows]
      exact H.legal.2 v off

/-- Coefficient extension of gadgets is surjective. -/
theorem coefficientExtend_surjective :
    Function.Surjective (coefficientExtend (R := R) (word := word) embed) := by
  intro H
  refine ⟨coefficientRestrict embed H,?_⟩
  rcases H with ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩
  simp [coefficientExtend,coefficientRestrict,FieldedInput.coefficientEquiv,
    List.map_map,Function.comp_def]

/-- Coefficient extension preserves unmarked terminals in both directions. -/
theorem coefficientExtend_unmarked_iff (G : ResidueBoundaryGadget R word) :
    (G.coefficientExtend embed).UnmarkedTerminals ↔ G.UnmarkedTerminals := by
  constructor <;> intro bare <;> constructor <;> intro v terminal
  · exact List.map_eq_nil_iff.mp (bare.1 v terminal)
  · exact List.map_eq_nil_iff.mp (bare.2 v terminal)
  · simp only [coefficientExtend,FieldedInput.coefficientEquiv,Equiv.coe_fn_mk,bare.1 v terminal,List.map_nil]
  · simp only [coefficientExtend,FieldedInput.coefficientEquiv,Equiv.coe_fn_mk,bare.2 v terminal,List.map_nil]

private theorem map_pinIndicator {A : Type} [DecidableEq A] (pin : Option A) (x : A) :
    embed (pinIndicator (F := P.field.K) pin x) = pinIndicator (F := F.K) pin x := by
  cases pin with
  | none => exact map_one embed
  | some a =>
    by_cases h : x = a <;> simp [pinIndicator,h]

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient map commutes with every pinned tensor read. -/
theorem coefficientExtend_tensor (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) :
    (G.coefficientExtend embed).tensor colour = embed (G.tensor colour) := by
  rw [(G.coefficientExtend embed).tensor_eq_weightedRead,G.tensor_eq_weightedRead]
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · simp only [weightedRead,ite_eq_left typed, GraphCode.weightedBaseValue,map_sum,map_mul,map_prod]
    apply Finset.sum_congr rfl
    intro left _
    apply Finset.sum_congr rfl
    intro right _
    simp only [coefficientExtend,FieldedInput.coefficientEquiv,Equiv.coe_fn_mk,map_pinIndicator]
    congr 1
    · congr 1
      apply Finset.prod_congr rfl
      intro v _
      exact congrArg (fun u : F.K => u * pinIndicator (boundaryLeftPin G.ports colour v) (left v))
        (coefficientLeftWord_get embed (G.input.leftMarks v) (left v))
    · apply Finset.prod_congr rfl
      intro v _
      exact congrArg (fun u : F.K => u * pinIndicator (boundaryRightPin G.ports colour v) (right v))
        (coefficientRightWord_get embed (G.input.rightMarks v) (right v))
  · simp only [weightedRead,ite_eq_right typed,map_zero]

private theorem tensorSet_coefficientExtend :
    unmarkedNonzeroTensors (R.coefficientExtend embed) word =
      (fun f => embed ∘ f) '' unmarkedNonzeroTensors R word := by
  have read (G : ResidueBoundaryGadget R word) :
      (G.coefficientExtend embed).tensor = embed ∘ G.tensor :=
    funext (G.coefficientExtend_tensor embed)
  have live (f : (Fin n → Fin l ⊕ Fin r) → P.field.K) :
      embed ∘ f ≠ 0 ↔ f ≠ 0 := by
    constructor
    · intro nonzero zero
      apply nonzero
      rw [zero]
      exact funext (fun _ => map_zero embed)
    · intro nonzero zero
      apply nonzero
      funext colour
      apply embed.injective
      exact (congrFun zero colour).trans (map_zero embed).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨H,bare,nonzero,rfl⟩
    obtain ⟨G,rfl⟩ := coefficientExtend_surjective embed H
    have existsRead : G.tensor ∈ unmarkedNonzeroTensors R word :=
      ⟨G,(G.coefficientExtend_unmarked_iff embed).mp bare,
        (live _).mp (read G ▸ nonzero),rfl⟩
    exact ⟨G.tensor,existsRead,(read G).symm⟩
  · rintro _ ⟨_,⟨G,bare,nonzero,rfl⟩,rfl⟩
    exact ⟨G.coefficientExtend embed,(G.coefficientExtend_unmarked_iff embed).mpr bare,
      (read G).symm ▸ (live _).mpr nonzero,read G⟩

/-- The same actual unmarked ordered language has finite raw type in
either exact coefficient field. -/
theorem finite_unmarkedRays_coefficientExtend_iff :
    (unmarkedRays (R.coefficientExtend embed) word).Finite ↔ (unmarkedRays R word).Finite := by
  unfold unmarkedRays
  rw [tensorSet_coefficientExtend]
  refine ⟨finite_projectiveRays_of_coefficientMap embed _,?_⟩
  intro finite
  let lift (ray : Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule F.K ((Fin n → Fin l ⊕ Fin r) → F.K) :=
    Submodule.span F.K ((fun f => embed ∘ f) '' (ray : Set _))
  have same : projectiveRay F.K '' ((fun f => embed ∘ f) '' unmarkedNonzeroTensors R word) =
      lift '' (projectiveRay P.field.K '' unmarkedNonzeroTensors R word) := by
    rw [Set.image_image,Set.image_image]
    congr 1
    funext f
    exact (span_coefficientMap_ray embed f).symm
  have liftedFinite : (projectiveRay F.K '' ((fun f => embed ∘ f) '' unmarkedNonzeroTensors R word)).Finite :=
    same.symm ▸ finite.image lift
  exact liftedFinite

end SymPlGH.TwoSorted.ResidueBoundaryGadget
