module

public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# Neutral boundary padding by isolated vertices

There is a native marked unit at any ordered shore word. Its
graph has just the exposed vertices, with no edges or marks.
Taking a disjoint union with such a word leaves the tensor
unchanged on the original pins under any fixed typed padding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r n m : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (word : Fin n → Bool)

def splitBoundaryWord :
    Fin n ≃ ({i // word i = false} ⊕ {i // word i = true}) where
  toFun i := if h : word i = true then .inr ⟨i,h⟩
    else .inl ⟨i,Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by by_cases h : word i = true <;> simp [h]
  right_inv := by
    rintro (⟨i,h⟩ | ⟨i,h⟩) <;> simp [h]

def unitBoundaryCode : GraphCode :=
  ⟨Fintype.card {i // word i = false}, Fintype.card {i // word i = true}, []⟩

theorem unitBoundaryCode_valid : (unitBoundaryCode word).Valid := fun e => e.elim0

def unitBoundaryNumber : Fin n ≃ ShoreVertices (unitBoundaryCode word) :=
  (splitBoundaryWord word).trans ((Fintype.equivFin _).sumCongr (Fintype.equivFin _))

theorem unitBoundaryNumber_typed (i : Fin n) :
    shoreSide (unitBoundaryNumber word i) = word i := by
  change shoreSide (Sum.map (Fintype.equivFin _) (Fintype.equivFin _) (splitBoundaryWord word i)) = word i
  by_cases h : word i = true
  · simp [splitBoundaryWord,h,shoreSide]
  · simp [splitBoundaryWord,h,shoreSide]

def unitBoundaryDrawing : PlaneDrawing (toPlanarHomGraph
    ((unitBoundaryCode word).toGraph (unitBoundaryCode_valid word))) where
  point v := (((unitBoundaryNumber word).symm v).val,0)
  point_injective := by
    intro u v same
    apply (unitBoundaryNumber word).symm.injective
    apply Fin.ext
    have atPoint := congrArg Prod.fst same
    change (((unitBoundaryNumber word).symm u).val : ℝ) =
      (((unitBoundaryNumber word).symm v).val : ℝ) at atPoint
    exact_mod_cast atPoint
  curve e := e.elim0
  curve_zero e := e.elim0
  curve_one e := e.elim0
  interior_injective e := e.elim0
  interior_avoids e := e.elim0

def unitBoundaryPlane : PlaneInput :=
  ⟨unitBoundaryCode word,unitBoundaryCode_valid word,fromPlanarHomGraph_isPlane ⟨unitBoundaryDrawing word⟩⟩

/-- The original palette's graph of distinct unmarked isolated
vertices at the specified ordered boundary. -/
def unitBoundary : ResidueBoundaryGadget R word where
  input := noFieldsInput P (unitBoundaryPlane word)
  ports := (unitBoundaryNumber word).toEmbedding
  typed := unitBoundaryNumber_typed word
  ordered := by
    refine ⟨unitBoundaryDrawing word,fun _ => le_rfl,fun e => e.elim0,fun _ => rfl,?_⟩
    intro i j lt
    change (((unitBoundaryNumber word).symm ((unitBoundaryNumber word) i)).val : ℝ) <
      (((unitBoundaryNumber word).symm ((unitBoundaryNumber word) j)).val : ℝ)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact_mod_cast lt
  legal := by
    have onto : Function.Surjective (unitBoundaryNumber word).toEmbedding := (unitBoundaryNumber word).surjective
    exact ⟨fun v h => (h (onto (.inl v))).elim,fun v h => (h (onto (.inr v))).elim⟩

/-- Every port of the unit boundary has current zero. -/
theorem unitBoundary_portCurrent (i : Fin n) : (unitBoundary R word).portCurrent i = 0 := by
  unfold portCurrent ResiduePalette.vertexCurrent
  change R.currentAt (boundaryVertexDegree (unitBoundaryCode word) (unitBoundaryNumber word i))
    (Sum.elim (fun _ => []) (fun _ => []) (unitBoundaryNumber word i))
    (Sum.elim (fun _ => []) (fun _ => []) (unitBoundaryNumber word i)) = 0
  cases unitBoundaryNumber word i with
  | inl v =>
    change R.currentAt ((unitBoundaryCode word).leftDegree v) [] [] = 0
    rw [show (unitBoundaryCode word).leftDegree v = 0 from rfl]
    simp [ResiduePalette.currentAt]
  | inr v =>
    change R.currentAt ((unitBoundaryCode word).rightDegree v) [] [] = 0
    rw [show (unitBoundaryCode word).rightDegree v = 0 from rfl]
    simp [ResiduePalette.currentAt]

private theorem fully_pinned_weight {A B K : Type} [Fintype A] [DecidableEq B] [CommSemiring K]
    (pins x : A → B) :
    (∏ i, if x i = pins i then (1 : K) else 0) = if x = pins then 1 else 0 := by
  by_cases same : x = pins
  · simp [same]
  · obtain ⟨i,bad⟩ := not_forall.mp (show ¬ ∀ i, x i = pins i from fun h => same (funext h))
    rw [ite_eq_right same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad)

set_option backward.isDefEq.respectTransparency false in
/-- A well-typed assignment pins every isolated vertex once
and contributes exactly one. -/
theorem unitBoundary_tensor (pins : Fin n → Fin l ⊕ Fin r)
    (fit : ∀ i, shoreSide (pins i) = word i) :
    (unitBoundary R word).tensor pins = 1 := by
  rw [ResidueBoundaryGadget.tensor,ite_eq_left fit]
  let e := unitBoundaryNumber word
  have atPort (v : ShoreVertices (unitBoundaryCode word)) :
      portState (unitBoundary R word).ports pins v = some (pins (e.symm v)) := by
    have hit : (unitBoundary R word).ports (e.symm v) = v := e.apply_symm_apply v
    exact (congrArg (portState (unitBoundary R word).ports pins) hit).symm.trans
      (portState_atPort (unitBoundary R word).ports pins (e.symm v))
  have left (v : Fin (unitBoundaryCode word).leftVertices) :
      ∃ x, pins (e.symm (.inl v)) = .inl x := by
    have typed := fit (e.symm (.inl v))
    rw [← unitBoundaryNumber_typed word (e.symm (.inl v))] at typed
    change shoreSide (pins (e.symm (.inl v))) = shoreSide (e (e.symm (.inl v))) at typed
    rw [e.apply_symm_apply] at typed
    rcases h : pins (e.symm (.inl v)) with x | y
    · exact ⟨x,rfl⟩
    · rw [h] at typed
      cases typed
  have right (v : Fin (unitBoundaryCode word).rightVertices) :
      ∃ y, pins (e.symm (.inr v)) = .inr y := by
    have typed := fit (e.symm (.inr v))
    rw [← unitBoundaryNumber_typed word (e.symm (.inr v))] at typed
    change shoreSide (pins (e.symm (.inr v))) = shoreSide (e (e.symm (.inr v))) at typed
    rw [e.apply_symm_apply] at typed
    rcases h : pins (e.symm (.inr v)) with x | y
    · rw [h] at typed
      cases typed
    · exact ⟨y,rfl⟩
  choose lp hl using left
  choose rp hr using right
  have readLeft : (fun v : Fin (unitBoundaryCode word).leftVertices =>
      (portState (unitBoundary R word).ports pins (.inl v)).bind leftState) = fun v => some (lp v) := by
    funext v
    rw [atPort (.inl v),hl]
    rfl
  have readRight : (fun v : Fin (unitBoundaryCode word).rightVertices =>
      (portState (unitBoundary R word).ports pins (.inr v)).bind rightState) = fun v => some (rp v) := by
    funext v
    rw [atPort (.inr v),hr]
    rfl
  change (noFieldsInput P (unitBoundaryPlane word)).pinnedValue
    (fun v : Fin (unitBoundaryCode word).leftVertices =>
      (portState (unitBoundary R word).ports pins (.inl v)).bind leftState)
    (fun v : Fin (unitBoundaryCode word).rightVertices =>
      (portState (unitBoundary R word).ports pins (.inr v)).bind rightState) = 1
  rw [readLeft,readRight]
  rw [noFieldsInput_pinnedValue_eq_weightedEdgeTableValue]
  have noEdges (weights : Fin (unitBoundaryPlane word).val.edges.length → P.field.K) :
      (∏ i, weights i) = 1 := Fin.prod_univ_zero weights
  simp only [weightedEdgeTableValue,noEdges,one_mul]
  change (∑ x : Fin (unitBoundaryCode word).leftVertices → Fin l,
    ∑ y : Fin (unitBoundaryCode word).rightVertices → Fin r,
      (∏ i, if x i = lp i then 1 else (0 : P.field.K)) *
      (∏ j, if y j = rp j then 1 else (0 : P.field.K))) = 1
  calc
    _ = ∑ x : Fin (unitBoundaryCode word).leftVertices → Fin l,
        ∑ y : Fin (unitBoundaryCode word).rightVertices → Fin r,
          (if x = lp then (1 : P.field.K) else 0) * (if y = rp then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      exact congrArg₂ (· * ·) (fully_pinned_weight lp x) (fully_pinned_weight rp y)
    _ = (∑ x : Fin (unitBoundaryCode word).leftVertices → Fin l, if x = lp then (1 : P.field.K) else 0) *
        (∑ y : Fin (unitBoundaryCode word).rightVertices → Fin r, if y = rp then 1 else 0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm)
    _ = 1 := by simp


variable {R word} {padding : Fin m → Bool}

/-- Add the neutral unit vertices after the actual ordered word. -/
def withBoundaryPadding (G : ResidueBoundaryGadget R word) :
    ResidueBoundaryGadget R (Fin.append word padding) :=
  G.disjointMarked (unitBoundary R padding)

/-- Boundary padding does not change the tensor on the old ports. -/
theorem withBoundaryPadding_tensor (G : ResidueBoundaryGadget R word)
    (pins : Fin n → Fin l ⊕ Fin r) (extra : Fin m → Fin l ⊕ Fin r)
    (fit : ∀ i, shoreSide (extra i) = padding i) :
    (G.withBoundaryPadding (padding := padding)).tensor (Fin.append pins extra) = G.tensor pins := by
  rw [withBoundaryPadding,G.disjointMarked_tensor,
    show Fin.append pins extra ∘ Fin.natAdd n = extra from funext (Fin.append_right _ _),
    show Fin.append pins extra ∘ Fin.castAdd m = pins from funext (Fin.append_left _ _),
    unitBoundary_tensor R padding extra fit,mul_one]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
