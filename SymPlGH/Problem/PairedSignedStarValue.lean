module

public import SymPlGH.Problem.PairedSignedStarTags

/-!
# Exact tensor of the signed pair of stars

The four boundary pins fix the original code and carrier
vertices. The middle column retains its entire mark word.
The two private rows then sum independently.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PairedSignedStars

open scoped Classical

/-- The two free row colours are numbered by the two literal vertices. -/
private def rowColours {A : Type*} : (Fin 2 → A) ≃ A × A where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  left_inv := fun x => funext (fun i => by fin_cases i <;> rfl)
  right_inv := fun x => by rcases x with ⟨a, b⟩; rfl

private def columnColours {A : Type*} (i j a b k : A) : Fin 5 → A :=
  ![i, k, j, a, b]

private theorem sum_fourPins {A K : Type*} [Fintype A] [DecidableEq A] [AddCommMonoid K]
    (i j a b : A) (f : (Fin 5 → A) → K) :
    (∑ y : Fin 5 → A, if y 0 = i ∧ y 2 = j ∧ y 3 = a ∧ y 4 = b then f y else 0) =
      ∑ k : A, f (columnColours i j a b k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => columnColours i j a b k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    simp [columnColours]
  · intro k _ k' _ equal
    exact congrFun equal (1 : Fin 5)
  · intro y mem
    obtain ⟨hi, hj, ha, hb⟩ := (Finset.mem_filter.mp mem).2
    refine ⟨y 1, Finset.mem_univ _, funext fun t => ?_⟩
    fin_cases t <;> simp [columnColours, hi, hj, ha, hb]

/-- The product at the positively oriented row centre. -/
def positiveStarWeight {A B K : Type*} [CommSemiring K] (block : A → B → K)
    (period : ℕ) (i k j a : B) (x : A) : K :=
  block x i * block x k * block x j ^ (period - 1) * block x a ^ (period - 1)

/-- The product at the negatively oriented row centre. -/
def negativeStarWeight {A B K : Type*} [CommSemiring K] (block : A → B → K)
    (period : ℕ) (i k j b : B) (y : A) : K :=
  block y i ^ (period - 1) * block y k ^ (period - 1) * block y j * block y b

private theorem frame_edge_weight {A B K : Type*} [CommSemiring K] (block : A → B → K)
    (period : ℕ) (x : Fin 2 → A) (y : Fin 5 → B) :
    (∏ e : Fin code.edges.length, block
      (x ⟨(code.edges.get e).1, (valid e).1⟩)
      (y ⟨(code.edges.get e).2, (valid e).2⟩) ^ copies period e) =
      positiveStarWeight block period (y 0) (y 1) (y 2) (y 3) (x 0) *
      negativeStarWeight block period (y 0) (y 1) (y 2) (y 4) (x 1) := by
  simp [Fin.prod_univ_succ, code, copies, positiveStarWeight, negativeStarWeight]
  ring

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)

private def pinnedColumns (i j a b : Fin r) : Fin 5 → Option (Fin r) :=
  ![some i, none, some j, some a, some b]

private theorem pinProduct (i j a b : Fin r) (mask : Fin r → P.field.K) (y : Fin 5 → Fin r) :
    (∏ v : Fin 5, (if v = 1 then mask (y v) else 1) * pinIndicator (pinnedColumns i j a b v) (y v)) =
      if y 0 = i ∧ y 2 = j ∧ y 3 = a ∧ y 4 = b then mask (y 1) else 0 := by
  by_cases h₀ : y 0 = i <;> by_cases h₂ : y 2 = j <;> by_cases h₃ : y 3 = a <;> by_cases h₄ : y 4 = b <;>
    simp [Fin.prod_univ_succ, pinnedColumns, pinIndicator, h₀, h₂, h₃, h₄]

/-- The two-star tensor in the original coefficient field, with
every boundary occurrence and the private mask kept literal. -/
theorem taggedGadget_tensor
    (positive : 0 < period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (marks : List (Fin P.rightFields.length × Fin period))
    (lifts : ∀ mark ∈ marks, mark.2.val ≡ R.right_grade mark.1 [MOD R.rightOrder])
    (grade : (marks.map fun mark => mark.2.val).sum ≡ 0 [MOD period]) (i j a b : Fin r) :
    let G := (taggedGadget R period positive marks lifts grade).toLocal leftDivides rightDivides
    let mask : Fin r → P.field.K := fun k => (marks.map fun mark => P.rightFields.get mark.1 k).prod
    G.tensor ![.inr i, .inr b, .inr j, .inr a] =
      ∑ k, mask k *
        (∑ x, positiveStarWeight P.block period i k j a x) *
        (∑ y, negativeStarWeight P.block period i k j b y) := by
  let G := (taggedGadget R period positive marks lifts grade).toLocal leftDivides rightDivides
  let colour : Fin 4 → Fin l ⊕ Fin r := ![.inr i, .inr b, .inr j, .inr a]
  let mask : Fin r → P.field.K := fun k => (marks.map fun mark => P.rightFields.get mark.1 k).prod
  have typed (v : Fin 4) : shoreSide (colour v) = true := by fin_cases v <;> rfl
  have matchType (v : Fin 4) : shoreSide (colour v) = shoreSide (G.ports v) := by
    rw [typed, G.typed]
  have leftPin : boundaryLeftPin G.ports colour = fun _ => none := by
    funext v
    apply (boundaryLeftPin_eq_none_iff _ _ matchType v).2
    rintro ⟨e, he⟩
    fin_cases e <;> exact Sum.inr_ne_inl he
  have rightPin : boundaryRightPin G.ports colour = pinnedColumns i j a b := by
    funext v
    change Fin 5 at v
    fin_cases v
    · exact congrArg (fun p => p.bind rightState) (portState_atPort G.ports colour 0)
    · apply (boundaryRightPin_eq_none_iff _ _ matchType _).2
      rintro ⟨e, he⟩
      fin_cases e <;> exact (by decide : _ ≠ _) (Sum.inr.inj he)
    · exact congrArg (fun p => p.bind rightState) (portState_atPort G.ports colour 2)
    · exact congrArg (fun p => p.bind rightState) (portState_atPort G.ports colour 3)
    · exact congrArg (fun p => p.bind rightState) (portState_atPort G.ports colour 1)
  have leftRead (v : Fin 2) (x : Fin l) :
      ((G.input.leftMarks v).map (fun mark => P.leftFields.get mark x)).prod = 1 := rfl
  have rightRead (v : Fin 5) (x : Fin r) :
      ((G.input.rightMarks v).map (fun mark => P.rightFields.get mark x)).prod =
        if v = 1 then mask x else 1 := by
    by_cases same : v = 1 <;> simp [G, taggedGadget, CyclicBoundaryGadget.toLocal, same, mask, List.map_map,
      Function.comp_def]
  change G.tensor colour = _
  rw [G.tensor_eq_boundaryPins colour typed, FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator,
    leftPin, rightPin]
  have leftWeight : (fun (v : Fin 2) (x : Fin l) =>
      ((G.input.leftMarks v).map (fun mark => P.leftFields.get mark x)).prod *
        pinIndicator (none : Option (Fin l)) x) = fun _ _ => 1 := by
    funext v x
    rw [leftRead]
    simp [pinIndicator]
  have rightWeight : (fun (v : Fin 5) (x : Fin r) =>
      ((G.input.rightMarks v).map (fun mark => P.rightFields.get mark x)).prod *
        pinIndicator (pinnedColumns i j a b v) x) =
      fun (v : Fin 5) (x : Fin r) =>
        (if v = 1 then mask x else 1) * pinIndicator (pinnedColumns i j a b v) x := by
    funext v x
    rw [rightRead]
  change (plane period).val.weightedBaseValue (Classical.choose (plane period).property) P.block
    (fun (v : Fin 2) x => ((G.input.leftMarks v).map (fun mark => P.leftFields.get mark x)).prod *
      pinIndicator (none : Option (Fin l)) x)
    (fun (v : Fin 5) x => ((G.input.rightMarks v).map (fun mark => P.rightFields.get mark x)).prod *
      pinIndicator (pinnedColumns i j a b v) x) = _
  rw [leftWeight, rightWeight]
  let w (v : Fin 5) (y : Fin r) :=
    (if v = 1 then mask y else 1) * pinIndicator (pinnedColumns i j a b v) y
  have edgeValue : (plane period).val.weightedBaseValue (Classical.choose (plane period).property)
      P.block (fun _ _ => 1) w =
    weightedEdgeTableValue (plane period).val (Classical.choose (plane period).property)
      (fun _ => P.block) (fun _ _ => 1) w := by rfl
  refine edgeValue.trans ?_
  refine (weightedEdgeTableValue_replicateEdgeOccurrences frame (copies period) P.block
    (fun _ _ => 1) w).trans ?_
  let edge (x : Fin 2 → Fin l) (y : Fin 5 → Fin r) :=
    ∏ e : Fin code.edges.length, P.block
      (x ⟨(code.edges.get e).1, (valid e).1⟩)
      (y ⟨(code.edges.get e).2, (valid e).2⟩) ^ copies period e
  have eliminate (x : Fin 2 → Fin l) :
      (∑ y : Fin 5 → Fin r, edge x y *
        (if y 0 = i ∧ y 2 = j ∧ y 3 = a ∧ y 4 = b then mask (y 1) else 0)) =
      ∑ k : Fin r, positiveStarWeight P.block period i k j a (x 0) *
        negativeStarWeight P.block period i k j b (x 1) * mask k := by
    simp only [mul_ite, mul_zero]
    refine (sum_fourPins i j a b (fun y => edge x y * mask (y 1))).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    have h := frame_edge_weight P.block period x (columnColours i j a b k)
    exact congrArg (fun v : P.field.K => v * mask k) h
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one, mul_one, w, pinProduct]
  change (∑ x : Fin 2 → Fin l, ∑ y : Fin 5 → Fin r, edge x y *
      (if y 0 = i ∧ y 2 = j ∧ y 3 = a ∧ y 4 = b then mask (y 1) else 0)) = _
  simp only [eliminate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← rowColours.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x : Fin l, ∑ y : Fin l, mask k *
          positiveStarWeight P.block period i k j a x * negativeStarWeight P.block period i k j b y := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      change positiveStarWeight P.block period i k j a x *
          negativeStarWeight P.block period i k j b y * mask k =
        mask k * positiveStarWeight P.block period i k j a x *
          negativeStarWeight P.block period i k j b y
      ring
    _ = _ := Finset.sum_comm

end SymPlGH.TwoSorted.PairedSignedStars
