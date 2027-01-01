module

public import SymPlGH.Problem.Marked.MarkedSourceTurn

/-!
# Actual marked source bundles

Replicate the single native edge without changing either exposed
vertex or adding fields. Each endpoint sees the number of retained
occurrences as its compensated current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev MarkedSourceBundle.sourceEdge := (markedSourceTurnTranspose R).gadget
open MarkedSourceBundle

def sourceBundleForward (copies : ℕ) :
    ResidueBoundaryGadget R (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) where
  input := (sourceEdge R).input.replicateEdgeOccurrences (fun _ => copies)
  ports := (sourceEdge R).ports
  typed := (sourceEdge R).typed
  ordered := (sourceEdge R).ordered.replicateEdgeOccurrences _ _
  legal := by
    constructor <;> intro v privateSite <;> change Fin 1 at v <;> rw [Fin.eq_zero v] at privateSite
    · exact (privateSite ⟨0,rfl⟩).elim
    · exact (privateSite ⟨1,rfl⟩).elim

private theorem sourceBundle_leftDegree (copies : ℕ) :
    (sourceBundleForward R copies).input.graph.val.leftDegree (0 : Fin 1) = copies := by
  let G : GraphCode := ⟨1,1,[(0,0)]⟩
  have read := G.leftDegree_replicateEdgeOccurrences (fun _ => copies) (0 : Fin 1)
  change (G.replicateEdgeOccurrences (fun _ => copies)).leftDegree (0 : Fin 1) = _
  refine read.trans ?_
  change (∑ e ∈ (Finset.univ : Finset (Fin 1)).filter
    (fun e => (([(0,0)] : List (ℕ × ℕ)).get e).1 = 0), copies) = _
  simp

private theorem sourceBundle_rightDegree (copies : ℕ) :
    (sourceBundleForward R copies).input.graph.val.rightDegree (0 : Fin 1) = copies := by
  let G : GraphCode := ⟨1,1,[(0,0)]⟩
  have read := G.rightDegree_replicateEdgeOccurrences (fun _ => copies) (0 : Fin 1)
  change (G.replicateEdgeOccurrences (fun _ => copies)).rightDegree (0 : Fin 1) = _
  refine read.trans ?_
  change (∑ e ∈ (Finset.univ : Finset (Fin 1)).filter
    (fun e => (([(0,0)] : List (ℕ × ℕ)).get e).2 = 0), copies) = _
  simp

set_option backward.isDefEq.respectTransparency false in
theorem sourceBundle_current (copies : ℕ) (i : Fin 2) :
    (sourceBundleForward R copies).portCurrent i = (copies : R.PortCurrent) := by
  let G := sourceBundleForward R copies
  have index : i = 0 ∨ i = 1 := by
    have all : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact all i
  rcases index with rfl | rfl
  · have place : G.ports 0 = .inl (0 : Fin 1) := rfl
    unfold portCurrent ResiduePalette.vertexCurrent
    rw [place]
    change R.currentAt (G.input.graph.val.leftDegree (0 : Fin 1)) [] [] = _
    rw [sourceBundle_leftDegree R copies]
    simp [ResiduePalette.currentAt]
    rfl
  · have place : G.ports 1 = .inr (0 : Fin 1) := rfl
    unfold portCurrent ResiduePalette.vertexCurrent
    rw [place]
    change R.currentAt (G.input.graph.val.rightDegree (0 : Fin 1)) [] [] = _
    rw [sourceBundle_rightDegree R copies]
    simp [ResiduePalette.currentAt]
    rfl

/-- Replace the source passage by a literal bundle with the
corresponding incoming and outgoing charges. -/
def markedSourceTurnBundle (copies : ℕ) :
    MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => -(copies : R.PortCurrent)) (fun _ => (copies : R.PortCurrent)) where
  gadget := (sourceBundleForward R copies).turnOperatorCut
  entry _ := by rw [turnOperatorCut_entryCurrent,sourceBundle_current,add_neg_cancel]; rfl
  exit _ := by rw [turnOperatorCut_exitCurrent,sourceBundle_current,sub_self]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem bundle_pinned_value (copies : ℕ) (x : Fin l) (y : Fin r) :
    (sourceBundleForward R copies).input.pinnedValue (fun _ => some x) (fun _ => some y) =
      P.block x y ^ copies := by
  let G := (sourceEdge R).input.graph
  let L (_ : Fin 1) (a : Fin l) : P.field.K := if a = x then 1 else 0
  let W (_ : Fin 1) (b : Fin r) : P.field.K := if b = y then 1 else 0
  have h : (sourceBundleForward R copies).input = noFieldsInput P (G.replicateEdgeOccurrences (fun _ => copies)) := rfl
  rw [h,noFieldsInput_pinnedValue_eq_weightedEdgeTableValue]
  change weightedEdgeTableValue (G.replicateEdgeOccurrences (fun _ => copies)).val
    (Classical.choose (G.replicateEdgeOccurrences (fun _ => copies)).property)
    (fun _ => P.block) L W = _
  refine (weightedEdgeTableValue_replicateEdgeOccurrences G (fun _ => copies) P.block L W).trans ?_
  let term (a : Fin 1 → Fin l) (b : Fin 1 → Fin r) :=
    P.block (a 0) (b 0) ^ copies * L 0 (a 0) * W 0 (b 0)
  change (∑ a : Fin 1 → Fin l, ∑ b : Fin 1 → Fin r,
    (∏ _ : Fin 1, P.block (a 0) (b 0) ^ copies) * (∏ v : Fin 1, L v (a v)) *
      (∏ v : Fin 1, W v (b v))) = _
  simp only [Fin.prod_univ_one]
  change (∑ a : Fin 1 → Fin l, ∑ b : Fin 1 → Fin r, term a b) = _
  rw [← (Equiv.funUnique (Fin 1) (Fin l)).symm.sum_comp]
  conv_lhs => enter [2,a]; rw [← (Equiv.funUnique (Fin 1) (Fin r)).symm.sum_comp]
  change (∑ a : Fin l, ∑ b : Fin r,
    P.block a b ^ copies * (if a = x then 1 else 0) * (if b = y then 1 else 0)) = _
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

set_option backward.isDefEq.respectTransparency false in
/-- The turned source bundle with `copies` strands has table `block(x, y)^copies` at the left
    colour `x` and right colour `y`. -/
theorem markedSourceTurnBundle_table (copies : ℕ) (x : Fin l) (y : Fin r) :
    (markedSourceTurnBundle R copies).table (fun _ => Sum.inl x) (fun _ => Sum.inr y) =
      P.block x y ^ copies := by
  let pins := operatorContour (fun _ : Fin 1 => Sum.inl (β := Fin r) x)
    (fun _ : Fin 1 => Sum.inr (α := Fin l) y)
  change (sourceBundleForward R copies).turnOperatorCut.tensor (operatorContour
    (fun _ : Fin 1 => Sum.inr y) (fun _ : Fin 1 => Sum.inl x)) = _
  rw [turnOperatorCut_tensor]
  change (sourceBundleForward R copies).tensor pins = _
  have fits (i : Fin 2) : shoreSide (pins i) =
      operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) i := by
    fin_cases i <;> rfl
  rw [tensor_eq_boundaryPins _ _ fits]
  have left : boundaryLeftPin (sourceBundleForward R copies).ports pins = fun _ => some x := by
    funext v
    change Fin 1 at v
    rw [Fin.eq_zero v]
    change (portState _ pins ((sourceBundleForward R copies).ports 0)).bind leftState = _
    rw [portState_atPort]
    rfl
  have right : boundaryRightPin (sourceBundleForward R copies).ports pins = fun _ => some y := by
    funext v
    change Fin 1 at v
    rw [Fin.eq_zero v]
    change (portState _ pins ((sourceBundleForward R copies).ports 1)).bind rightState = _
    rw [portState_atPort]
    rfl
  rw [left,right]
  exact bundle_pinned_value R copies x y

end SymPlGH.TwoSorted
