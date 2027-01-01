module

public import SymPlGH.Problem.StarCubeResidue
public import SymPlGH.Problem.Odd.OddCharacterTable
public import SymPlGH.Problem.SignedBundlePowers

/-!
# Exact evaluation of the signed radial cube

After parallel replication, summing each corner colour produces
one local star table. Its sign is chosen by the parity of the corner.
The two exposed faces keep their prescribed row colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Matrix

/-- Contract the colour at one corner over its three faces. -/
def columnTable {l r : ℕ} (P : Presentation l r) (period : ℕ) (c : Corner)
    (rows : Axis → Fin l) : P.field.K :=
  ∑ y : Fin r, ∏ a : Axis, P.block (rows a) y ^ armCopies period c a

def StarCubeValue.pinRows {l : ℕ} (colour : Fin 2 → Fin l) (v : Face) : Option (Fin l) :=
  if v = 0 then some (colour 0) else if v = 2 then some (colour 1) else none
open StarCubeValue

theorem pinned_product {l : ℕ} {K : Type*} [CommSemiring K] (colour : Fin 2 → Fin l)
    (x : Face → Fin l) :
    (∏ v : Face, match pinRows colour v with
      | none => (1 : K)
      | some a => if x v = a then 1 else 0) =
    if x 0 = colour 0 ∧ x 2 = colour 1 then 1 else 0 := by
  let weight (i : Fin 2) (v : Face) : K := if x v = colour i then 1 else 0
  have factor (v : Face) : (match pinRows colour v with
      | none => (1 : K)
      | some a => if x v = a then 1 else 0) =
      (if v = 0 then weight 0 v else 1) * (if v = 2 then weight 1 v else 1) := by
    by_cases v₀ : v = 0
    · simp [v₀, pinRows, weight]
    · by_cases v₂ : v = 2 <;> simp [v₀, v₂, pinRows, weight]
  simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, weight]
  by_cases e₀ : x 0 = colour 0 <;> by_cases e₂ : x 2 = colour 1 <;> simp [e₀, e₂]

private theorem edgeProduct {l r : ℕ} (P : Presentation l r) (period : ℕ)
    (x : Face → Fin l) (y : Corner → Fin r) :
    (∏ e : Fin frameCode.edges.length,
      P.block (x ⟨(frameCode.edges.get e).1, (frameCode_valid e).1⟩)
        (y ⟨(frameCode.edges.get e).2, (frameCode_valid e).2⟩) ^ copies period e) =
    ∏ c : Corner, ∏ a : Axis, P.block (x (armFace c a)) (y c) ^ armCopies period c a := by
  rw [← edgeNumber.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro a _
  have read := frameCode_get (c, a)
  have left : (⟨(frameCode.edges.get (edgeNumber (c, a))).1,
      (frameCode_valid (edgeNumber (c, a))).1⟩ : Face) = armFace c a :=
    Fin.ext (congrArg Prod.fst read)
  have right : (⟨(frameCode.edges.get (edgeNumber (c, a))).2,
      (frameCode_valid (edgeNumber (c, a))).2⟩ : Corner) = c :=
    Fin.ext (congrArg Prod.snd read)
  simp only [left, right, copies, Equiv.symm_apply_apply]

/-- The physical binary tensor is the product of its corner tables
summed over the four unpinned faces. -/
theorem tensor_eq_sum_cornerTables {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) (colour : Fin 2 → Fin l) :
    (residueGadget R period positive leftPeriod rightPeriod).tensor (fun i => .inl (colour i)) =
      ∑ x : Face → Fin l, if x 0 = colour 0 ∧ x 2 = colour 1 then
        ∏ c : Corner, columnTable P period c (fun a => x (armFace c a)) else 0 := by
  let G := residueGadget R period positive leftPeriod rightPeriod
  have pins : G.tensor (fun i => .inl (colour i)) =
      (noFieldsInput P (plane period)).pinnedValue (pinRows colour) (fun _ => none) := by
    apply G.tensor_inl_eq_of_leftPins colour (pinRows colour)
    · intro i v h
      change Face at v
      change ports i = Sum.inl v at h
      fin_cases i
      · have hv : v = 0 := (Sum.inl.inj h).symm
        simp [pinRows, hv]
      · have hv : v = 2 := (Sum.inl.inj h).symm
        simp [pinRows, hv]
    · intro v miss
      change Face at v
      change Sum.inl v ∉ Set.range ports at miss
      have v₀ : v ≠ 0 := fun h => miss ⟨0, congrArg Sum.inl h.symm⟩
      have v₂ : v ≠ 2 := fun h => miss ⟨1, congrArg Sum.inl h.symm⟩
      simp [pinRows, v₀, v₂]
  let weight (v : Face) (x : Fin l) : P.field.K :=
    match pinRows colour v with
    | none => 1
    | some a => if x = a then 1 else 0
  refine pins.trans ((noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P (plane period) (pinRows colour)
    (fun _ => none)).trans ((weightedEdgeTableValue_replicateEdgeOccurrences framePlane (copies period) P.block
      weight (fun _ _ => 1)).trans ?_))
  unfold weightedEdgeTableValue
  apply Finset.sum_congr rfl
  intro x _
  change Face → Fin l at x
  change (∑ y : Corner → Fin r,
      (∏ e : Fin frameCode.edges.length, P.block
        (x ⟨(frameCode.edges.get e).1, (frameCode_valid e).1⟩)
        (y ⟨(frameCode.edges.get e).2, (frameCode_valid e).2⟩) ^ copies period e) *
      (∏ v : Face, weight v (x v)) * (∏ _ : Corner, (1 : P.field.K))) = _
  have product : (∏ v : Face, weight v (x v)) =
      if x 0 = colour 0 ∧ x 2 = colour 1 then (1 : P.field.K) else 0 := pinned_product colour x
  rw [product, Finset.prod_const_one]
  split_ifs
  · simp only [mul_one]
    refine Eq.trans (Finset.sum_congr rfl (fun y _ => edgeProduct P period x y)) ?_
    exact (Fintype.prod_sum (fun c (y : Fin r) =>
      ∏ a : Axis, P.block (x (armFace c a)) y ^ armCopies period c a)).symm
  · simp

/-- An even corner contributes the normalized star times the block
order. At an odd corner the star is conjugated. -/
theorem embed_columnTable_eq_star {q : ℕ} {P : Presentation q q}
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (read : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (torsion : ∀ i j, H i j ^ period = 1)
    (c : Corner) (rows : Axis → Fin q) :
    embed (columnTable P period c rows) = (q : ℂ) *
      (if evenCorner c then universalStar H (rows 0) (rows 1) (rows 2)
        else conj (universalStar H (rows 0) (rows 1) (rows 2))) := by
  let term (j : Fin q) := conj (H (rows 0) j) * H (rows 1) j ^ 2 * conj (H (rows 2) j)
  have orderLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rows 0).isLt.pos.ne'
  have inverse (i j : Fin q) : (H i j)⁻¹ = conj (H i j) :=
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne')
  have eval (j : Fin q) : (∏ a : Axis, (H (rows a) j) ^ armCopies period c a) =
      if evenCorner c then term j else conj (term j) := by
    simp only [armCopies, pow_residue_eq_zpow _ period positive (torsion _ _), Fin.prod_univ_three]
    by_cases h : evenCorner c = true
    · simp [signedArms, h, term, inverse]
    · have a₀ : signedArms c 0 = 1 := by simp [signedArms, h]
      have a₁ : signedArms c 1 = -2 := by simp [signedArms, h]
      have a₂ : signedArms c 2 = 1 := by simp [signedArms, h]
      rw [a₀, a₁, a₂, ite_eq_right h, zpow_one, zpow_one,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, ← inv_pow, inverse]
      simp [term]
  simp only [columnTable, map_sum, map_prod, map_pow, read, eval, universalStar, Complex.star_def]
  by_cases h : evenCorner c = true
  · simp only [h, ite_true, mul_inv_cancel_left₀ orderLive, term]
  · simp [h, orderLive, term]

end SymPlGH.TwoSorted.StarCube
