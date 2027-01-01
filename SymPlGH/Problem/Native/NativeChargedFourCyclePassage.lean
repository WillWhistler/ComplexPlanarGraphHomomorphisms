module

public import SymPlGH.Problem.AllBoundaryFourCycle
public import SymPlGH.Problem.Field.FieldReaderCycleTags
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# The charged passage of an ordered four-cycle

The two neutral left anchors are exposed between the input and
output of the right carrier. Every edge bundle has its original
signed exponent. The cut has no private vertices or marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.AllBoundaryFourCycle

open SymPlGH.TwoSorted.FieldReaderCycle (code code_valid bundleCopies bundle_left_degree bundleRightDegree_field
  bundleRightDegree_control fieldDegree controlDegree)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical Matrix BigOperators

variable {l r period : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (a b : Fin period)

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "LeftRight" => Fin.append one[false] one[true]
local notation "RightLeft" => Fin.append one[true] one[false]
local notation "Colour" => Fin l ⊕ Fin r

def expandedPlane : PlaneInput := plane.replicateEdgeOccurrences (bundleCopies a b)

def NativeChargedFourCyclePassage.expanded :
    ResidueBoundaryGadget R word where
  input := noFieldsInput P (expandedPlane a b)
  ports
  typed i := by fin_cases i <;> rfl
  ordered := plane_ordered.replicateEdgeOccurrences plane (bundleCopies a b)
  legal := by
    constructor <;> intro v privateSite <;> change Fin 2 at v <;> fin_cases v
    · exact (privateSite ⟨1,rfl⟩).elim
    · exact (privateSite ⟨3,rfl⟩).elim
    · exact (privateSite ⟨0,rfl⟩).elim
    · exact (privateSite ⟨2,rfl⟩).elim
open NativeChargedFourCyclePassage

theorem NativeChargedFourCyclePassage.contourWord : word = operatorContour LeftRight RightLeft := by
  funext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem portCurrent_left (i : Fin 2) :
    ((expanded R a b).portCurrent (if i = 0 then 1 else 3)).1 = (2*period : ℕ) := by
  have place (i : Fin 2) : (expanded R a b).ports (if i = 0 then 1 else 3) = .inl i := by
    fin_cases i <;> rfl
  unfold ResidueBoundaryGadget.portCurrent
  rw [place i]
  change (R.currentAt ((expandedPlane a b).val.leftDegree i) [] []).1 = _
  simp only [ResiduePalette.currentAt,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]
  exact congrArg (fun n : ℕ => (n : ZMod R.leftOrder)) (bundle_left_degree a b i)

set_option backward.isDefEq.respectTransparency false in
private theorem portCurrent_first :
    ((expanded R a b).portCurrent 0).2 = (fieldDegree a b : ℕ) := by
  change (R.currentAt ((expandedPlane a b).val.rightDegree (0 : Fin 2)) [] []).2 = _
  simp only [ResiduePalette.currentAt,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]
  exact congrArg (fun n : ℕ => (n : ZMod R.rightOrder)) (bundleRightDegree_field a b)

set_option backward.isDefEq.respectTransparency false in
private theorem portCurrent_last :
    ((expanded R a b).portCurrent 2).2 = (controlDegree a b : ℕ) := by
  change (R.currentAt ((expandedPlane a b).val.rightDegree (1 : Fin 2)) [] []).2 = _
  simp only [ResiduePalette.currentAt,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]
  exact congrArg (fun n : ℕ => (n : ZMod R.rightOrder)) (bundleRightDegree_control a b)

variable (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  {current : R.PortCurrent} (grade : current.2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))

include leftDivides in
theorem left_neutral (i : Fin 2) :
    ((expanded R a b).portCurrent (if i = 0 then 1 else 3)).1 = 0 := by
  rw [portCurrent_left, Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr leftDivides,mul_zero]

include rightDivides grade in
theorem first_balanced :
    ((expanded R a b).portCurrent 0).2 + current.2 = 0 := by
  rw [portCurrent_first, grade, fieldDegree, Nat.cast_add,Nat.cast_add,Nat.cast_sub b.isLt.le,
    (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides]
  ring

include rightDivides grade in
theorem last_balanced :
    ((expanded R a b).portCurrent 2).2 - current.2 = 0 := by
  rw [portCurrent_last, grade, controlDegree, Nat.cast_add,Nat.cast_add,Nat.cast_sub a.isLt.le,
    (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides]
  ring

/-- The literal phase passage with prescribed input and output
currents. The two shores are exchanged in the order of the cut. -/
def chargedPassage :
    MarkedRectangularOperator R LeftRight RightLeft
      (Fin.append one[0] one[current]) (Fin.append one[current] one[0]) where
  gadget := contourWord ▸ expanded R a b
  entry i := by
    rw [castMarkedWord_current]
    fin_cases i
    · change ((expanded R a b).portCurrent 1).1 + 0 = 0
      rw [add_zero]
      exact left_neutral R a b leftDivides 0
    · exact first_balanced R a b rightDivides grade
  exit i := by
    rw [castMarkedWord_current]
    fin_cases i
    · exact last_balanced R a b rightDivides grade
    · change ((expanded R a b).portCurrent 3).1 - 0 = 0
      rw [sub_zero]
      exact left_neutral R a b leftDivides 1

private theorem pinProduct {J C K : Type} [Fintype J] [DecidableEq C] [CommSemiring K] (f g : J → C) :
    (∏ j, if f j = g j then (1 : K) else 0) = if f = g then 1 else 0 := by
  by_cases same : f = g
  · simp [same]
  · rw [ite_eq_right same]
    have off : ∃ j, f j ≠ g j := by
      by_contra! all
      exact same (funext all)
    obtain ⟨i,off⟩ := off
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right off

set_option backward.isDefEq.respectTransparency false in
private theorem expanded_pinned (x z : Fin l) (y v : Fin r) :
    (expanded R a b).tensor (![Sum.inr y,Sum.inl x,Sum.inr v,Sum.inl z] : Fin 4 → Colour) =
      P.block x y^(period+a.val) * P.block z y^(period-b.val) *
        P.block z v^(period+b.val) * P.block x v^(period-a.val) := by
  let G := expanded R a b
  let pins : Fin 4 → Colour := ![Sum.inr y,Sum.inl x,Sum.inr v,Sum.inl z]
  let L : Fin 2 → Fin l := ![x,z]
  let W : Fin 2 → Fin r := ![y,v]
  have typed (i : Fin 4) : shoreSide (pins i) = word i := by fin_cases i <;> rfl
  have lp : boundaryLeftPin G.ports pins = some ∘ L := by
    funext j
    change Fin 2 at j
    fin_cases j
    · change (portState G.ports pins (G.ports 1)).bind leftState = some x
      rw [portState_atPort]; rfl
    · change (portState G.ports pins (G.ports 3)).bind leftState = some z
      rw [portState_atPort]; rfl
  have rp : boundaryRightPin G.ports pins = some ∘ W := by
    funext j
    change Fin 2 at j
    fin_cases j
    · change (portState G.ports pins (G.ports 0)).bind rightState = some y
      rw [portState_atPort]; rfl
    · change (portState G.ports pins (G.ports 2)).bind rightState = some v
      rw [portState_atPort]; rfl
  change G.tensor pins = _
  rw [G.tensor_eq_boundaryPins _ typed,lp,rp]
  change (noFieldsInput P (expandedPlane a b)).pinnedValue (some ∘ L) (some ∘ W) = _
  rw [noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (expandedPlane a b)]
  refine (weightedEdgeTableValue_replicateEdgeOccurrences plane (bundleCopies a b) P.block
    (fun i x => if x = L i then 1 else 0) (fun i y => if y = W i then 1 else 0)).trans ?_
  let product (s : Fin 2 → Fin l) (t : Fin 2 → Fin r) :=
    ∏ e : Fin code.edges.length, P.block (s ⟨(code.edges.get e).1,(code_valid e).1⟩)
      (t ⟨(code.edges.get e).2,(code_valid e).2⟩) ^ bundleCopies a b e
  change (∑ s : Fin 2 → Fin l, ∑ t : Fin 2 → Fin r,
    product s t * (∏ i, if s i = L i then (1 : P.field.K) else 0) *
      (∏ i, if t i = W i then (1 : P.field.K) else 0)) = _
  simp_rw [pinProduct]
  rw [Finset.sum_eq_single L]
  · simp only [mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change (∏ e : Fin 4, P.block (L ⟨(code.edges.get e).1,(code_valid e).1⟩)
      (W ⟨(code.edges.get e).2,(code_valid e).2⟩) ^ bundleCopies a b e) = _
    rw [Fin.prod_univ_four]
    rfl
  · intro s _ off
    simp [off]
  · simp

/-- The ordered cut reads exactly the four original powers. -/
theorem chargedPassage_table (x z : Fin l) (y v : Fin r) :
    (chargedPassage R a b leftDivides rightDivides grade).table
      (Fin.append one[Sum.inr v] one[Sum.inl z]) (Fin.append one[Sum.inl x] one[Sum.inr y]) =
      P.block x y^(period+a.val) * P.block z y^(period-b.val) *
        P.block z v^(period+b.val) * P.block x v^(period-a.val) := by
  change (contourWord ▸ expanded R a b : ResidueBoundaryGadget R (operatorContour LeftRight RightLeft)).tensor
    (operatorContour (Fin.append one[Sum.inl x] one[Sum.inr y]) (Fin.append one[Sum.inr v] one[Sum.inl z])) = _
  rw [castMarkedWord_tensor]
  have pins : operatorContour (Fin.append one[Sum.inl x] one[Sum.inr y]) (Fin.append one[Sum.inr v] one[Sum.inl z]) =
      (![Sum.inr y,Sum.inl x,Sum.inr v,Sum.inl z] : Fin 4 → Colour) := by
    funext i
    fin_cases i <;> rfl
  rw [pins,expanded_pinned]

end SymPlGH.TwoSorted.AllBoundaryFourCycle
