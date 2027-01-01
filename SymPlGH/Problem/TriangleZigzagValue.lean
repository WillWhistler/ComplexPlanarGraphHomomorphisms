module

public import SymPlGH.Problem.TriangleZigzagTransfer

/-!
# The triangle zigzag binary tensor

The value of the ordered two-port residue gadget is the diagonal
entry of a transfer power. Its three local tables are the realized
signed-star tensors over the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r}

/-- The common-neighbour sum for one column and its ordered rows. -/
def columnTable (P : Presentation l r) (period : ℕ) (p : Fin 3) (a b c : Fin l) : P.field.K :=
  ∑ y : Fin r, ∏ i : Fin 3, P.block (![a, b, c] i) y ^ triangleZigzagCopies period p i

private theorem zero_ne_one (j : ℕ) : (0 : Site j) ≠ 1 := by
  intro h
  exact (show (0 : ℕ) ≠ 1 by decide) (congrArg Fin.val h)

def TriangleZigzagValue.pinRows (j : ℕ) (colour : Fin 2 → Fin l) (i : Site j) : Option (Fin l) :=
  if i = 0 then some (colour 0) else if i = 1 then some (colour 1) else none
open TriangleZigzagValue

private theorem tensor_eq_pinRows (R : ResiduePalette P) (j period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (colour : Fin 2 → Fin l) :
    (residueGadget R j period positive leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
    (noFieldsInput P (plane j period)).pinnedValue (pinRows j colour) (fun _ => none) := by
  let G := residueGadget R j period positive leftPeriod rightPeriod
  apply G.tensor_inl_eq_of_leftPins colour (pinRows j colour)
  · intro i v hit
    change ports j i = Sum.inl v at hit
    fin_cases i
    · have hv : v = (0 : Site j) := (Sum.inl.inj hit).symm
      simp [hv, pinRows]
    · have hv : v = (1 : Site j) := (Sum.inl.inj hit).symm
      simp [hv, pinRows, (zero_ne_one j).symm]
  · intro v miss
    change Site j at v
    change Sum.inl v ∉ Set.range (ports j) at miss
    have h0 : v ≠ 0 := fun h => miss ⟨0, congrArg Sum.inl h.symm⟩
    have h1 : v ≠ 1 := fun h => miss ⟨1, congrArg Sum.inl h.symm⟩
    simp [pinRows, h0, h1]

theorem TriangleZigzagValue.pinWeight_product (P : Presentation l r) (j : ℕ) (colour : Fin 2 → Fin l)
    (x : Site j → Fin l) :
    (∏ i : Site j, match pinRows j colour i with
      | none => (1 : P.field.K)
      | some a => if x i = a then 1 else 0) =
    if (x 0, x 1) = (colour 0, colour 1) then 1 else 0 := by
  let p (i : Site j) (k : Fin 2) : P.field.K := if x i = colour k then 1 else 0
  have factor (i : Site j) : (match pinRows j colour i with
      | none => (1 : P.field.K)
      | some a => if x i = a then 1 else 0) =
      (if i = 0 then p i 0 else 1) * (if i = 1 then p i 1 else 1) := by
    by_cases h0 : i = 0
    · simp [h0, pinRows, p, zero_ne_one j]
    · by_cases h1 : i = 1 <;> simp [pinRows, p, h0, h1]
  simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, p]
  by_cases h0 : x 0 = colour 0 <;> by_cases h1 : x 1 = colour 1 <;> simp [h0, h1, Prod.mk.injEq]

private theorem frame_product (P : Presentation l r) (j period : ℕ)
    (x : Site j → Fin l) (y : Site j → Fin r) :
    (∏ e : Fin (frameCode j).edges.length,
      P.block
        (x ⟨((frameCode j).edges.get e).1, (frameCode_valid j e).1⟩)
        (y ⟨((frameCode j).edges.get e).2, (frameCode_valid j e).2⟩) ^ copies j period e) =
    ∏ c : Site j, ∏ i : Fin 3, P.block (x (armRow c i)) (y c) ^ triangleZigzagCopies period (phase c) i := by
  rw [← (edgeNumber j).prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro i _
  have h := frameCode_get j (c, i)
  have left : (⟨((frameCode j).edges.get (edgeNumber j (c, i))).1,
      (frameCode_valid j (edgeNumber j (c, i))).1⟩ : Site j) = armRow c i :=
    Fin.ext (congrArg Prod.fst h)
  have right : (⟨((frameCode j).edges.get (edgeNumber j (c, i))).2,
      (frameCode_valid j (edgeNumber j (c, i))).2⟩ : Site j) = c :=
    Fin.ext (congrArg Prod.snd h)
  simp only [left, right, copies, Equiv.symm_apply_apply]

private theorem columns_product (P : Presentation l r) (j period : ℕ) (x : Site j → Fin l) :
    (∑ y : Site j → Fin r, ∏ c : Site j,
      ∏ i : Fin 3, P.block (x (armRow c i)) (y c) ^ triangleZigzagCopies period (phase c) i) =
    ∏ c : Site j, columnTable P period (phase c) (x (c - 1)) (x c) (x (c + 1)) := by
  rw [← Fintype.prod_sum (fun (c : Site j) (y : Fin r) =>
    ∏ i : Fin 3, P.block (x (armRow c i)) y ^ triangleZigzagCopies period (phase c) i)]
  apply Finset.prod_congr rfl
  intro c _
  unfold columnTable
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i <;> rfl

/-- The exact binary of the ordered triangle zigzag. The exponent
is the number of three-column blocks in the prism. -/
theorem tensor_eq_transferPower (R : ResiduePalette P) (j period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (colour : Fin 2 → Fin l) :
    (residueGadget R j period positive leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
      (transfer (columnTable P period) ^ (2 * j + 2)) (colour 0, colour 1) (colour 0, colour 1) := by
  let weight (v : Site j) (x : Fin l) : P.field.K :=
    match pinRows j colour v with
    | none => 1
    | some a => if x = a then 1 else 0
  refine (tensor_eq_pinRows R j period positive leftPeriod rightPeriod colour).trans ?_
  refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (plane j period) (pinRows j colour)
    (fun _ => none)).trans ?_
  refine (weightedEdgeTableValue_replicateEdgeOccurrences (framePlane j) (copies j period) P.block
    weight (fun _ _ => 1)).trans ?_
  rw [← pinned_product_eq_matrixPower j (columnTable P period) (colour 0, colour 1)]
  unfold weightedEdgeTableValue
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y : Site j → Fin r,
    (∏ e : Fin (frameCode j).edges.length,
      P.block (x ⟨((frameCode j).edges.get e).1, (frameCode_valid j e).1⟩)
        (y ⟨((frameCode j).edges.get e).2, (frameCode_valid j e).2⟩) ^ copies j period e) *
    (∏ v : Site j, match pinRows j colour v with
      | none => (1 : P.field.K)
      | some a => if x v = a then 1 else 0) * (∏ _ : Site j, (1 : P.field.K))) = _
  simp only [pinWeight_product P j colour x, Finset.prod_const_one, mul_one]
  split_ifs
  · simp only [mul_one]
    exact (Finset.sum_congr rfl (fun y _ => frame_product P j period x y)).trans
      (columns_product P j period x)
  · simp

/-- A common normalization of the three column tensors contributes
one copy of the scale for each column of the prism. -/
theorem tensor_eq_scaledTransferPower (R : ResiduePalette P) (j period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (colour : Fin 2 → Fin l) (scale : P.field.K)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (normalize : ∀ p a b c, columnTable P period p a b c = scale * tables p a b c) :
    (residueGadget R j period positive leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
      scale ^ (6 * j + 6) * (transfer tables ^ (2 * j + 2)) (colour 0, colour 1) (colour 0, colour 1) := by
  rw [tensor_eq_transferPower R j period positive leftPeriod rightPeriod colour,
    ← pinned_product_eq_matrixPower j (columnTable P period) (colour 0, colour 1),
    ← pinned_product_eq_matrixPower j tables (colour 0, colour 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp only [normalize, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_zero]

end SymPlGH.TwoSorted.TriangleZigzag
