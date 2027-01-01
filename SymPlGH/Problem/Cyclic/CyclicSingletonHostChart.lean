module

public import SymPlGH.Problem.Cyclic.CyclicFramedOpenedHostLeaf
public import SymPlGH.Problem.Marked.MarkedForgetNeutralOutput
public import SymPlGH.Problem.OpenedCheckerboardLeaf

/-!
# The actual two-shore chart of the cyclic matrix host

Close the neutral label on each original host inclusion. The
ordered product of the left and right rank-one matrices then
identifies the two physical shores with the two charged host
rails, retaining the fixed scale of the native maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Host" => Fin.append one[false] one[false]
local notation "HostGrade" => Fin.append one[1] one[-1]
local notation "K" => D.presentation.field.K
local notation "Colour" => Fin q ⊕ Fin q

private def leftColour : Fin q ↪ Colour := ⟨Sum.inl,Sum.inl_injective⟩

private theorem leftColour_complete (z : Colour) (typed : shoreSide z = false) :
    z ∈ Set.range (leftColour (q := q)) := by
  cases z with
  | inl x => exact ⟨x,rfl⟩
  | inr y => cases typed

def closedLeaf (side : Bool) :
    MarkedRectangularOperator Local one[side] Host 0 HostGrade :=
  (C.openedHostLeaf side).forgetLastNeutralOutput

private theorem closedLeaf_read (positive : 0 < q) (side : Bool) (a b x : Fin q) :
    (C.closedLeaf side).table (physicalChannelNumbering leftColour (a,b)) (decoderOutput side x) =
      openedHostLeafScale (D := D) side * C.hostMatrix side x a b := by
  rw [closedLeaf,table_forgetLastNeutralOutput]
  let host := physicalChannelNumbering leftColour (a,b)
  have read (z : Colour) :
      (C.openedHostLeaf side).table (Fin.append host one[z]) (decoderOutput side x) =
        if z = decoderOutput side x 0 then openedHostLeafScale (D := D) side * C.hostMatrix side x a b else 0 := by
    by_cases typed : shoreSide z = side
    · obtain ⟨i,eq⟩ := decoderOutputEmbedding_complete side one[z] (fun _ => typed)
      have colour : decoderOutput side i 0 = z := congrFun eq 0
      change decoderOutput side i = one[z] at eq
      rw [← eq]
      have hostOrder : host = Fin.append one[Sum.inl a] one[Sum.inl b] := by
        funext j
        fin_cases j <;> rfl
      rw [hostOrder,C.openedHostLeaf_table positive]
      have matching : z = decoderOutput side x 0 ↔ i=x := by
        rw [← colour]
        constructor
        · intro same
          apply (decoderOutputEmbedding side).injective
          funext j
          rw [Fin.eq_zero j]
          exact same
        · rintro rfl
          rfl
      simp only [matching]
    · have different : z ≠ decoderOutput side x 0 := by
        intro same
        exact typed (same ▸ decoderOutput_shore side x 0)
      rw [ite_eq_right different]
      apply (C.openedHostLeaf side).table_eq_zero_of_wrong_output
      intro legal
      have atRead := legal (Fin.natAdd 2 (0 : Fin 1))
      exact typed (by simpa only [Fin.append_right] using atRead)
  change (∑ z : Colour,
    (C.openedHostLeaf side).table (Fin.append host one[z]) (decoderOutput side x)) = _
  simp only [read,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem CyclicSingletonHostChart.neutralPair : Fin.append (0 : Fin 1 → (Local).PortCurrent) (0 : Fin 1 → (Local).PortCurrent) = 0 := by
  funext i
  fin_cases i <;> rfl
open CyclicSingletonHostChart

/-- The actual chart sends a left colour and a right colour to the
ordered row-column coordinates of their product in the host. -/
def singletonHostChartPlacement :
    MarkedRectangularOperator Local (Fin.append one[false] one[true]) Host 0 HostGrade :=
  (((C.closedLeaf false).parallel (C.closedLeaf true)).series C.hostThrough.nativeGradedHostProduct)
    |>.castWordsAndCurrents rfl rfl neutralPair rfl

/-- The exact factor before the product of the normalized rank-one
host inclusions. -/
def singletonHostChartScale (frame : FramedProductData P R) : frame.presentation.field.K :=
  ((q : frame.presentation.field.K)^2)^3 *
    (openedHostLeafScale (D := frame) false * openedHostLeafScale (D := frame) true)

/-- The singleton host chart scale is nonzero. -/
theorem singletonHostChartScale_ne_zero (positive : 0 < q) : singletonHostChartScale D ≠ 0 := by
  let : CharZero K := D.presentation.field.charZero
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne')))
    (mul_ne_zero (openedHostLeafScale_ne_zero positive false) (openedHostLeafScale_ne_zero positive true))

/-- The left matrix inclusion keeps exactly the selected row of
the right inclusion. -/
theorem singletonHostMatrixProduct_apply (a b x y : Fin q) :
    (C.hostMatrix false x * C.hostMatrix true y) a b =
      if a = x then C.hostMatrix true y x b else 0 := by
  rw [Matrix.mul_apply]
  change (∑ j : Fin q, (if a=x ∧ j=x then 1 else 0) * C.hostMatrix true y j b) = _
  by_cases same : a=x <;> simp [same,ite_mul]

private theorem singletonHostChartPlacement_numbered (positive : 0 < q) (a b x y : Fin q) :
    C.singletonHostChartPlacement.table (physicalChannelNumbering leftColour (a,b))
      (Fin.append (decoderOutput false x) (decoderOutput true y)) =
      singletonHostChartScale D * (C.hostMatrix false x * C.hostMatrix true y) a b := by
  rw [singletonHostChartPlacement,table_castWordsAndCurrents]
  let J := (C.closedLeaf false).parallel (C.closedLeaf true)
  let M := C.hostThrough.nativeGradedHostProduct
  let number (i : Fin q × Fin q) := physicalChannelNumbering leftColour i
  let source := Fin.append (decoderOutput false x) (decoderOutput true y)
  have middle := J.table_series_submatrix M (fun _ : Unit => source)
    (physicalMatrixProductPins leftColour) number (physicalMatrixProductPins_complete leftColour leftColour_complete)
  have formula := congrFun (congrFun middle (a,b)) ()
  rw [Matrix.mul_apply] at formula
  change (J.series M).table (number (a,b)) source = _ at formula
  change (J.series M).table (number (a,b)) source = _
  rw [formula]
  have entry (i j k t : Fin q) :
      M.table (number (a,b)) (physicalMatrixProductPins leftColour ((i,j),(k,t))) *
        J.table (physicalMatrixProductPins leftColour ((i,j),(k,t))) source =
      (if a=i ∧ j=k ∧ b=t then ((q : K)^2)^3 else 0) *
        ((openedHostLeafScale (D := D) false * (if i=x ∧ j=x then 1 else 0)) *
          (openedHostLeafScale (D := D) true * C.hostMatrix true y k t)) := by
    rw [C.hostThrough.table_nativeGradedHostProduct leftColour ((q : K)^2) (C.hostThrough_table positive)]
    change (if a=i ∧ j=k ∧ b=t then ((q : K)^2)^3 else 0) *
      J.table (Fin.append (number (i,j)) (number (k,t))) source = _
    rw [table_parallel,C.closedLeaf_read positive,C.closedLeaf_read positive]
    rfl
  change (∑ z : (Fin q × Fin q) × (Fin q × Fin q),
    M.table (number (a,b)) (physicalMatrixProductPins leftColour z) *
      J.table (physicalMatrixProductPins leftColour z) source) = _
  simp only [entry]
  rw [Finset.sum_eq_single ((x,x),(x,b))]
  · rw [C.singletonHostMatrixProduct_apply]
    by_cases same : a=x
    · simp [same,singletonHostChartScale]
      ring
    · simp [same]
  · rintro ⟨⟨i,j⟩,⟨k,t⟩⟩ _ different
    by_cases label : i=x ∧ j=x
    · by_cases contraction : a=i ∧ j=k ∧ b=t
      · exfalso
        apply different
        exact Prod.ext (Prod.ext label.1 label.2) (Prod.ext (contraction.2.1.symm.trans label.2) contraction.2.2.symm)
      · simp [contraction]
    · simp [label]
  · simp

/-- The normalized field table is the ordered product of the left
and right rank-one matrices at the actual chart. -/
theorem singletonHostChartPlacement_table (positive : 0 < q) (a b x y : Fin q) :
    C.singletonHostChartPlacement.table (Fin.append (decoderOutput false a) (decoderOutput false b))
      (Fin.append (decoderOutput false x) (decoderOutput true y)) =
      singletonHostChartScale D * (C.hostMatrix false x * C.hostMatrix true y) a b := by
  have numbered : Fin.append (decoderOutput false a) (decoderOutput false b) =
      physicalChannelNumbering leftColour (a,b) := by
    funext i
    fin_cases i <;> rfl
  rw [numbered]
  exact C.singletonHostChartPlacement_numbered positive a b x y

end SymPlGH.TwoSorted.FramedCyclicPresentation
