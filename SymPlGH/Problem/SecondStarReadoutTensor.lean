module

public import SymPlGH.Problem.SecondStarReadoutResidue

/-!
# The two-wheel tensor over the original field

Parallel edge occurrences give powers of the original block.
Summing independently over the centre colours gives the eight
local tables, leaving two pinned rows and five free rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SecondStarReadout

open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r}

/-- The sum over one star centre with its three row colours fixed. -/
def columnTable (P : Presentation l r) (period : ℕ) (c : Centre) (row : Slot → Fin l) : P.field.K :=
  ∑ y : Fin r, ∏ a : Slot, P.block (row a) y ^ armCopies period c a

def SecondStarReadoutTensor.pinRows (colour : Fin 2 → Fin l) (v : Row) : Option (Fin l) :=
  if v = 0 then some (colour 0) else if v = 1 then some (colour 1) else none
open SecondStarReadoutTensor

private theorem tensor_eq_pinnedValue (R : ResiduePalette P) (period : ℕ) (large : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (colour : Fin 2 → Fin l) :
    (residueGadget R period large leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
      (noFieldsInput P (plane period)).pinnedValue (pinRows colour) (fun _ => none) := by
  let G := residueGadget R period large leftPeriod rightPeriod
  apply G.tensor_inl_eq_of_leftPins colour (pinRows colour)
  · intro i v hit
    change Row at v
    change ports i = Sum.inl v at hit
    fin_cases i
    · have hv : v = 0 := (Sum.inl.inj hit).symm
      simp [pinRows, hv]
    · have hv : v = 1 := (Sum.inl.inj hit).symm
      simp [pinRows, hv]
  · intro v outside
    change Row at v
    change Sum.inl v ∉ Set.range ports at outside
    have offZero : v ≠ 0 := fun h => outside ⟨0, congrArg Sum.inl h.symm⟩
    have offOne : v ≠ 1 := fun h => outside ⟨1, congrArg Sum.inl h.symm⟩
    simp [pinRows, offZero, offOne]

theorem SecondStarReadoutTensor.pinWeight_product (colour : Fin 2 → Fin l) (x : Row → Fin l) :
    (∏ v : Row, match pinRows colour v with
      | none => (1 : P.field.K)
      | some a => if x v = a then 1 else 0) =
      if x 0 = colour 0 ∧ x 1 = colour 1 then 1 else 0 := by
  simp only [Fin.prod_univ_succ, pinRows]
  by_cases eq₀ : x 0 = colour 0 <;> by_cases eq₁ : x 1 = colour 1 <;> simp [eq₀, eq₁]

private theorem edgeProduct (P : Presentation l r) (period : ℕ) (x : Row → Fin l) (y : Centre → Fin r) :
    (∏ e : Fin frameCode.edges.length,
      P.block (x ⟨(frameCode.edges.get e).1, (frameCode_valid e).1⟩)
        (y ⟨(frameCode.edges.get e).2, (frameCode_valid e).2⟩) ^ copies period e) =
      ∏ c : Centre, ∏ a : Slot, P.block (x (armRow c a)) (y c) ^ armCopies period c a := by
  rw [← edgeNumber.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl (fun a _ => ?_))
  have read := frameCode_get (c, a)
  have left : (⟨(frameCode.edges.get (edgeNumber (c, a))).1, (frameCode_valid (edgeNumber (c, a))).1⟩ :
      Row) = armRow c a := Fin.ext (congrArg Prod.fst read)
  have right : (⟨(frameCode.edges.get (edgeNumber (c, a))).2, (frameCode_valid (edgeNumber (c, a))).2⟩ :
      Centre) = c := Fin.ext (congrArg Prod.snd read)
  simp only [left, right, copies, Equiv.symm_apply_apply]

/-- The actual tensor is the sum of the product of the eight
centre tables with the two port colours fixed. -/
theorem tensor_eq_sum_columnTables (R : ResiduePalette P) (period : ℕ) (large : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (colour : Fin 2 → Fin l) :
    (residueGadget R period large leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
      ∑ x : Row → Fin l, if x 0 = colour 0 ∧ x 1 = colour 1 then
        ∏ c : Centre, columnTable P period c (fun a => x (armRow c a)) else 0 := by
  let weight (v : Row) (x : Fin l) : P.field.K :=
    match pinRows colour v with
    | none => 1
    | some a => if x = a then 1 else 0
  refine (tensor_eq_pinnedValue R period large leftPeriod rightPeriod colour).trans ?_
  refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (plane period)
    (pinRows colour) (fun _ => none)).trans ?_
  refine (weightedEdgeTableValue_replicateEdgeOccurrences framePlane (copies period) P.block
    weight (fun _ _ => 1)).trans ?_
  unfold weightedEdgeTableValue
  refine Finset.sum_congr rfl (fun x _ => ?_)
  change Row → Fin l at x
  change (∑ y : Centre → Fin r, (∏ e : Fin frameCode.edges.length,
      P.block (x ⟨(frameCode.edges.get e).1, (frameCode_valid e).1⟩)
        (y ⟨(frameCode.edges.get e).2, (frameCode_valid e).2⟩) ^ copies period e) *
      (∏ v : Row, weight v (x v)) * (∏ _ : Centre, (1 : P.field.K))) = _
  have product : (∏ v : Row, weight v (x v)) =
      if x 0 = colour 0 ∧ x 1 = colour 1 then (1 : P.field.K) else 0 := pinWeight_product colour x
  rw [product, Finset.prod_const_one]
  split_ifs
  · simp only [mul_one]
    refine (Finset.sum_congr rfl (fun y _ => edgeProduct P period x y)).trans ?_
    exact (Fintype.prod_sum (fun c (y : Fin r) =>
      ∏ a : Slot, P.block (x (armRow c a)) y ^ armCopies period c a)).symm
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]

end SymPlGH.TwoSorted.SecondStarReadout
