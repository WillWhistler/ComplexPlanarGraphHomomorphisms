module

public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport

/-!
# Raw rays of an unmarked powered palette

Bundle replication realizes the powered interaction in the
original palette. The two shore divisibilities restore the
native residue laws while keeping every pin and ordered port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {l r : ℕ}

/-- A field-free block with two degree moduli. -/
def unmarkedResiduePalette (field : ExactFieldPresentation)
    (block : Fin l → Fin r → field.K) (left right : ℕ) (leftPositive : 0 < left) (rightPositive : 0 < right) :
    ResiduePalette (unmarkedPresentation field block) where
  leftOrder := left
  rightOrder := right
  leftPositive := leftPositive
  rightPositive := rightPositive
  left_grade := Fin.elim0
  right_grade := Fin.elim0
  leftGrade_lt mark := Fin.elim0 mark
  rightGrade_lt mark := Fin.elim0 mark

/-- Every left vertex of a fielded input over an unmarked presentation has an empty mark word. -/
theorem unmarked_leftMarks_nil (field : ExactFieldPresentation)
    (block : Fin l → Fin r → field.K) (X : FieldedInput (unmarkedPresentation field block))
    (v : Fin X.graph.val.leftVertices) : X.leftMarks v = [] := by
  let marks := X.leftMarks v
  change List (Fin 0) at marks
  change marks = []
  cases marks with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c

/-- Every right vertex of a fielded input over an unmarked presentation has an empty mark word. -/
theorem unmarked_rightMarks_nil (field : ExactFieldPresentation)
    (block : Fin l → Fin r → field.K) (X : FieldedInput (unmarkedPresentation field block))
    (v : Fin X.graph.val.rightVertices) : X.rightMarks v = [] := by
  let marks := X.rightMarks v
  change List (Fin 0) at marks
  change marks = []
  cases marks with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c

theorem replicate_const_leftDegree (g : GraphCode) (exponent : ℕ) (v : Fin g.leftVertices) :
    (g.replicateEdgeOccurrences (fun _ => exponent)).leftDegree v = g.leftDegree v * exponent := by
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  simp only [GraphCode.leftDegree, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem replicate_const_rightDegree (g : GraphCode) (exponent : ℕ) (v : Fin g.rightVertices) :
    (g.replicateEdgeOccurrences (fun _ => exponent)).rightDegree v = g.rightDegree v * exponent := by
  rw [GraphCode.rightDegree_replicateEdgeOccurrences]
  simp only [GraphCode.rightDegree, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

namespace ResidueBoundaryGadget

variable {P : Presentation l r} {n : ℕ} {word : Fin n → Bool}

variable (R : ResiduePalette P) (exponent period : ℕ) (positive : 0 < period)
variable (left : R.leftOrder ∣ period * exponent) (right : R.rightOrder ∣ period * exponent)

local notation "B" => (fun x y => P.block x y ^ exponent)
local notation "S" => unmarkedResiduePalette P.field B period period positive positive

/-- Replicate every edge of a powered unmarked gadget, retaining its
actual boundary and certifying both native degree laws. -/
def expandUnmarkedPower (G : ResidueBoundaryGadget S word) : ResidueBoundaryGadget R word where
  input := noFieldsInput P (G.input.graph.replicateEdgeOccurrences (fun _ => exponent))
  ports := G.ports
  typed := G.typed
  ordered := G.ordered.replicateEdgeOccurrences G.input.graph (fun _ => exponent)
  legal := by
    constructor
    · intro v inside
      change Fin G.input.graph.val.leftVertices at v
      have degree := G.legal.1 v inside
      rw [unmarked_leftMarks_nil P.field B, List.map_nil, List.sum_nil, Nat.zero_mod] at degree
      change 0 = G.input.graph.val.leftDegree v % period at degree
      have div : period ∣ G.input.graph.val.leftDegree v :=
        Nat.dvd_of_mod_eq_zero degree.symm
      change 0 % R.leftOrder = (G.input.graph.val.replicateEdgeOccurrences (fun _ => exponent)).leftDegree v % R.leftOrder
      rw [replicate_const_leftDegree, Nat.zero_mod,
        Nat.mod_eq_zero_of_dvd (left.trans (Nat.mul_dvd_mul_right div exponent))]
    · intro v inside
      change Fin G.input.graph.val.rightVertices at v
      have degree := G.legal.2 v inside
      rw [unmarked_rightMarks_nil P.field B, List.map_nil, List.sum_nil, Nat.zero_mod] at degree
      change 0 = G.input.graph.val.rightDegree v % period at degree
      have div : period ∣ G.input.graph.val.rightDegree v :=
        Nat.dvd_of_mod_eq_zero degree.symm
      change 0 % R.rightOrder = (G.input.graph.val.replicateEdgeOccurrences (fun _ => exponent)).rightDegree v % R.rightOrder
      rw [replicate_const_rightDegree, Nat.zero_mod,
        Nat.mod_eq_zero_of_dvd (right.trans (Nat.mul_dvd_mul_right div exponent))]

/-- The replicated gadget has exactly the original powered
tensor on both valid and wrong-shore assignments. -/
theorem expandUnmarkedPower_tensor (G : ResidueBoundaryGadget S word) :
    (expandUnmarkedPower R exponent period positive left right G).tensor = G.tensor := by
  funext colour
  by_cases correct : ∀ i, shoreSide (colour i) = word i
  · rw [tensor_eq_boundaryPins _ _ correct, tensor_eq_boundaryPins _ _ correct]
    let leftPin := boundaryLeftPin G.ports colour
    let rightPin := boundaryRightPin G.ports colour
    change (noFieldsInput P (G.input.graph.replicateEdgeOccurrences (fun _ => exponent))).pinnedValue
      leftPin rightPin = G.input.pinnedValue leftPin rightPin
    refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P
      (G.input.graph.replicateEdgeOccurrences (fun _ => exponent)) leftPin rightPin).trans ?_
    refine (weightedEdgeTableValue_replicateEdgeOccurrences G.input.graph (fun _ => exponent) P.block
      (fun v x => match leftPin v with | none => 1 | some a => if x = a then 1 else 0)
      (fun v x => match rightPin v with | none => 1 | some a => if x = a then 1 else 0)).trans ?_
    unfold FieldedInput.pinnedValue
    congr 1
    · funext v a
      rw [unmarked_leftMarks_nil P.field B]
      cases leftPin v <;> simp [pinnedMarkWeight] <;> rfl
    · funext v a
      rw [unmarked_rightMarks_nil P.field B]
      cases rightPin v <;> simp [pinnedMarkWeight] <;> rfl
  · first | rw [tensor, tensor, ite_eq_right correct, ite_eq_right correct] | (rw [tensor]; dsimp only; rw [tensor, ite_eq_right correct, ite_eq_right correct])
    rfl

include left right in
/-- Native finiteness descends to unmarked powers with compatible
degree moduli, on every fixed ordered shore word. -/
theorem unmarkedPower_rays_finite (finite : (rays R word).Finite) :
    (rays S word).Finite := by
  refine finite.subset ?_
  rintro ray ⟨G, live, rfl⟩
  let H := expandUnmarkedPower R exponent period positive left right G
  have exactTensor := expandUnmarkedPower_tensor R exponent period positive left right G
  have nonzero : H.tensor ≠ 0 := exactTensor.symm ▸ live
  exact ⟨H, nonzero, congrArg (projectiveRay P.field.K) exactTensor⟩

end ResidueBoundaryGadget

end SymPlGH.TwoSorted
