module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftReverse
public import SymPlGH.Problem.TwoSorted.TwoSortedMomentBoundaryFrames

/-!
# Diagonal gauge on ordered open graphs

The absorbed powers at private vertices are read through the graded
field words. The exposed vertices have no local field and retain
one gauge factor per incident edge at their pinned colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool}

namespace ResidueBoundaryGadget

/-- The ordered ports carry no local fields. -/
def UnmarkedTerminals (G : ResidueBoundaryGadget R word) : Prop :=
  (∀ v, Sum.inl v ∈ Set.range G.ports → G.input.leftMarks v = []) ∧
  (∀ v, Sum.inr v ∈ Set.range G.ports → G.input.rightMarks v = [])

/-- Keep the actual ordered graph and replace the two mark rows. -/
def retableOnGraph {Q : Presentation l r} {S : ResiduePalette Q}
    (G : ResidueBoundaryGadget R word)
    (left : Fin G.input.graph.val.leftVertices → List (Fin Q.leftFields.length))
    (right : Fin G.input.graph.val.rightVertices → List (Fin Q.rightFields.length))
    (legal : S.LawOffBoundary ⟨G.input.graph,left,right⟩ (Set.range G.ports)) :
    ResidueBoundaryGadget S word :=
  ⟨⟨G.input.graph,left,right⟩,G.ports,G.typed,G.ordered,legal⟩

end ResidueBoundaryGadget

/-- Separate a scalar at each vertex from the weighted graph sum. -/
theorem weightedBaseValue_mul_vertexScalars
    {L R K : Type} [Fintype L] [Fintype R] [CommRing K] (g : GraphCode) (valid : g.Valid)
    (kernel : L → R → K)
    (left : Fin g.leftVertices → L → K) (right : Fin g.rightVertices → R → K)
    (leftScale : Fin g.leftVertices → K) (rightScale : Fin g.rightVertices → K) :
    g.weightedBaseValue valid kernel (fun v x => leftScale v * left v x)
        (fun v y => rightScale v * right v y) =
      ((∏ v, leftScale v) * ∏ v, rightScale v) * g.weightedBaseValue valid kernel left right := by
  unfold GraphCode.weightedBaseValue
  simp only [Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

namespace ResidueBoundaryGadget

/-- Evaluate the same open incidence graph with explicit local
weights and the specified rectangular block. -/
def weightedRead {K : Type} [Field K] (G : ResidueBoundaryGadget R word)
    (kernel : Fin l → Fin r → K)
    (left : Fin G.input.graph.val.leftVertices → Fin l → K)
    (right : Fin G.input.graph.val.rightVertices → Fin r → K)
    (colour : Fin n → Fin l ⊕ Fin r) : K :=
  if ∀ i, shoreSide (colour i) = word i then
    G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) kernel
      (fun v x => left v x * pinIndicator (boundaryLeftPin G.ports colour v) x)
      (fun v y => right v y * pinIndicator (boundaryRightPin G.ports colour v) y)
  else 0

/-- The boundary tensor of a gadget is its weighted read with the block kernel. -/
theorem tensor_eq_weightedRead (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) :
    G.tensor colour =
      G.weightedRead P.block (fun v => gradedProductTable P.leftFields (G.input.leftMarks v))
        (fun v => gradedProductTable P.rightFields (G.input.rightMarks v)) colour := by
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · rw [G.tensor_eq_boundaryPins colour typed,FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator]
    simp only [weightedRead,ite_eq_left typed,gradedProductTable_apply]
  · simp [tensor,weightedRead,typed]

/-- Multiplying the vertex weights by scalars multiplies the weighted read by their product. -/
theorem weightedRead_mul_vertexScalars
    {K : Type} [Field K] (G : ResidueBoundaryGadget R word)
    (kernel : Fin l → Fin r → K)
    (left : Fin G.input.graph.val.leftVertices → Fin l → K)
    (right : Fin G.input.graph.val.rightVertices → Fin r → K)
    (leftScale : Fin G.input.graph.val.leftVertices → K)
    (rightScale : Fin G.input.graph.val.rightVertices → K)
    (colour : Fin n → Fin l ⊕ Fin r) :
    G.weightedRead kernel (fun v x => leftScale v * left v x)
        (fun v y => rightScale v * right v y) colour =
      ((∏ v, leftScale v) * ∏ v, rightScale v) * G.weightedRead kernel left right colour := by
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · simp only [weightedRead,ite_eq_left typed,mul_assoc]
    simpa only [mul_assoc] using weightedBaseValue_mul_vertexScalars G.input.graph.val
      (Classical.choose G.input.graph.property) kernel
      (fun v x => left v x * pinIndicator (boundaryLeftPin G.ports colour v) x)
      (fun v y => right v y * pinIndicator (boundaryRightPin G.ports colour v) y)
      leftScale rightScale
  · simp [weightedRead,typed]

end ResidueBoundaryGadget

private theorem gauge_at_pin {A K : Type} [DecidableEq A] [CommSemiring K]
    (pin : Option A) (original framed gauge : A → K)
    (interior : pin = none → ∀ a, original a = framed a * gauge a)
    (terminal : pin ≠ none → ∀ a, original a = 1 ∧ framed a = 1)
    (x : A) :
    (framed x * pinIndicator pin x) * gauge x =
      (pin.map gauge).getD 1 * (original x * pinIndicator pin x) := by
  cases pin with
  | none => simp [pinIndicator,interior rfl]
  | some a =>
    by_cases same : x = a
    · subst x
      obtain ⟨originalOne,framedOne⟩ := terminal (by simp) a
      simp [pinIndicator,originalOne,framedOne]
    · simp [pinIndicator,same]

namespace FramedProductData

variable (D : FramedProductData P R)

/-- Finite full gauge exponents at the ordered boundary. -/
def boundaryGaugePattern {Q : Presentation l r} {S : ResiduePalette Q}
    (G : ResidueBoundaryGadget S word) : Fin n → Fin D.leftPeriod × Fin D.rightPeriod :=
  fun i =>
    let degree := TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.ports i)
    (⟨degree % D.leftPeriod,Nat.mod_lt _ D.leftPeriodPositive⟩,
      ⟨degree % D.rightPeriod,Nat.mod_lt _ D.rightPeriodPositive⟩)

/-- The invertible exposed diagonal for one boundary exponent word. -/
def exposedGauge (pattern : Fin n → Fin D.leftPeriod × Fin D.rightPeriod)
    (colour : Fin n → Fin l ⊕ Fin r) : P.field.K :=
  ∏ i, match colour i with
    | Sum.inl x => D.leftGauge x ^ (pattern i).1.val
    | Sum.inr y => D.rightGauge y ^ (pattern i).2.val

private theorem leftGauge_ne_zero (x : Fin l) : D.leftGauge x ≠ 0 := by
  intro zero
  have order := D.leftGaugeOrder x
  rw [zero,zero_pow D.leftPeriodPositive.ne'] at order
  exact zero_ne_one order

private theorem rightGauge_ne_zero (y : Fin r) : D.rightGauge y ≠ 0 := by
  intro zero
  have order := D.rightGaugeOrder y
  rw [zero,zero_pow D.rightPeriodPositive.ne'] at order
  exact zero_ne_one order

/-- Exposed gauges are nonzero. -/
theorem exposedGauge_ne_zero (pattern : Fin n → Fin D.leftPeriod × Fin D.rightPeriod)
    (colour : Fin n → Fin l ⊕ Fin r) : D.exposedGauge pattern colour ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases colour i with x | y
  · exact pow_ne_zero _ (D.leftGauge_ne_zero x)
  · exact pow_ne_zero _ (D.rightGauge_ne_zero y)

private theorem pinnedPowers_eq_exposedGauge {Q : Presentation l r} {S : ResiduePalette Q}
    (G : ResidueBoundaryGadget S word)
    (colour : Fin n → Fin l ⊕ Fin r) (typed : ∀ i, shoreSide (colour i) = word i) :
    ((∏ v, ((boundaryLeftPin G.ports colour v).map
          (fun x => D.leftGauge x ^ G.input.graph.val.leftDegree v)).getD 1) *
      ∏ v, ((boundaryRightPin G.ports colour v).map
          (fun y => D.rightGauge y ^ G.input.graph.val.rightDegree v)).getD 1) =
      D.exposedGauge (D.boundaryGaugePattern G) colour := by
  let weight (v : ShoreVertices G.input.graph.val) (col : Fin l ⊕ Fin r) : P.field.K :=
    match v,col with
    | .inl v,.inl x => D.leftGauge x ^ G.input.graph.val.leftDegree v
    | .inr v,.inr y => D.rightGauge y ^ G.input.graph.val.rightDegree v
    | _,_ => 1
  calc
    _ = ∏ v : ShoreVertices G.input.graph.val, ((portState G.ports colour v).map (weight v)).getD 1 := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        unfold boundaryLeftPin
        rcases portState G.ports colour (.inl v) with _ | (a | b) <;> rfl
      · apply Finset.prod_congr rfl
        intro v _
        unfold boundaryRightPin
        rcases portState G.ports colour (.inr v) with _ | (a | b) <;> rfl
    _ = ∏ i, weight (G.ports i) (colour i) := prod_portState G.ports colour weight
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have same := (typed i).trans (G.typed i).symm
      rcases hv : G.ports i with v | v <;> rcases hc : colour i with x | y
      · simpa only [weight,hv,hc,exposedGauge,boundaryGaugePattern,
          TwinPhaseCompletionData.boundaryVertexDegree,Sum.elim_inl] using
          pow_eq_pow_mod (G.input.graph.val.leftDegree v) (D.leftGaugeOrder x)
      · simp [hv,hc,shoreSide] at same
      · simp [hv,hc,shoreSide] at same
      · simpa only [weight,hv,hc,exposedGauge,boundaryGaugePattern,
          TwinPhaseCompletionData.boundaryVertexDegree,Sum.elim_inr] using
          pow_eq_pow_mod (G.input.graph.val.rightDegree v) (D.rightGaugeOrder y)

set_option backward.isDefEq.respectTransparency false in
/-- The absorbed interior factors and the exposed degree gauge
determine the weighted reading of the gauged block. -/
theorem weightedRead_gauged_eq_exposedGauge_mul
    {Q : Presentation l r} {S : ResiduePalette Q} (G : ResidueBoundaryGadget S word)
    (originalLeft framedLeft : Fin G.input.graph.val.leftVertices → Fin l → P.field.K)
    (originalRight framedRight : Fin G.input.graph.val.rightVertices → Fin r → P.field.K)
    (leftRead : ∀ v, Sum.inl v ∉ Set.range G.ports → ∀ x,
      originalLeft v x = framedLeft v x * D.leftGauge x ^ G.input.graph.val.leftDegree v)
    (rightRead : ∀ v, Sum.inr v ∉ Set.range G.ports → ∀ y,
      originalRight v y = framedRight v y * D.rightGauge y ^ G.input.graph.val.rightDegree v)
    (leftBare : ∀ v, Sum.inl v ∈ Set.range G.ports → ∀ x,
      originalLeft v x = 1 ∧ framedLeft v x = 1)
    (rightBare : ∀ v, Sum.inr v ∈ Set.range G.ports → ∀ y,
      originalRight v y = 1 ∧ framedRight v y = 1)
    (colour : Fin n → Fin l ⊕ Fin r) :
    G.weightedRead (fun x y => D.leftGauge x * P.block x y * D.rightGauge y) framedLeft framedRight colour =
      D.exposedGauge (D.boundaryGaugePattern G) colour * G.weightedRead P.block originalLeft originalRight colour := by
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · have matching (i : Fin n) : shoreSide (colour i) = shoreSide (G.ports i) :=
      (typed i).trans (G.typed i).symm
    let g := G.input.graph.val
    let valid := Classical.choose G.input.graph.property
    let lpin := boundaryLeftPin G.ports colour
    let rpin := boundaryRightPin G.ports colour
    have leftPinRead (v : Fin g.leftVertices) (x : Fin l) :
        (framedLeft v x * pinIndicator (lpin v) x) * D.leftGauge x ^ g.leftDegree v =
          ((lpin v).map (fun z => D.leftGauge z ^ g.leftDegree v)).getD 1 *
            (originalLeft v x * pinIndicator (lpin v) x) := by
      apply gauge_at_pin
      · intro privateVertex
        exact leftRead v ((boundaryLeftPin_eq_none_iff _ _ matching v).mp privateVertex)
      · intro boundary
        apply leftBare v
        by_contra privateVertex
        exact boundary ((boundaryLeftPin_eq_none_iff _ _ matching v).mpr privateVertex)
    have rightPinRead (v : Fin g.rightVertices) (y : Fin r) :
        (framedRight v y * pinIndicator (rpin v) y) * D.rightGauge y ^ g.rightDegree v =
          ((rpin v).map (fun z => D.rightGauge z ^ g.rightDegree v)).getD 1 *
            (originalRight v y * pinIndicator (rpin v) y) := by
      apply gauge_at_pin
      · intro privateVertex
        exact rightRead v ((boundaryRightPin_eq_none_iff _ _ matching v).mp privateVertex)
      · intro boundary
        apply rightBare v
        by_contra privateVertex
        exact boundary ((boundaryRightPin_eq_none_iff _ _ matching v).mpr privateVertex)
    simp only [ResidueBoundaryGadget.weightedRead,ite_eq_left typed]
    change g.weightedBaseValue valid (fun x y => D.leftGauge x * P.block x y * D.rightGauge y)
        (fun v x => framedLeft v x * pinIndicator (lpin v) x)
        (fun v y => framedRight v y * pinIndicator (rpin v) y) =
      D.exposedGauge (D.boundaryGaugePattern G) colour *
        g.weightedBaseValue valid P.block
          (fun v x => originalLeft v x * pinIndicator (lpin v) x)
          (fun v y => originalRight v y * pinIndicator (rpin v) y)
    rw [GraphCode.weightedBaseValue_gauge]
    simp only [leftPinRead,rightPinRead]
    rw [weightedBaseValue_mul_vertexScalars,D.pinnedPowers_eq_exposedGauge G colour typed]
  · simp [ResidueBoundaryGadget.weightedRead,typed]

set_option backward.isDefEq.respectTransparency false in
/-- When every private row absorbs its degree gauge, the framed
reading differs by exactly the exposed diagonal. -/
theorem tensor_retableOnGraph_eq_exposedGauge_mul
    (G : ResidueBoundaryGadget R word)
    (left : Fin G.input.graph.val.leftVertices → List (Fin D.presentation.leftFields.length))
    (right : Fin G.input.graph.val.rightVertices → List (Fin D.presentation.rightFields.length))
    (legal : D.residuePalette.LawOffBoundary ⟨G.input.graph,left,right⟩ (Set.range G.ports))
    (sourceBare : G.UnmarkedTerminals)
    (targetBare : (G.retableOnGraph left right legal).UnmarkedTerminals)
    (leftRead : ∀ v, Sum.inl v ∉ Set.range G.ports → ∀ x,
      gradedProductTable P.leftFields (G.input.leftMarks v) x =
        Mul.mul (α := P.field.K) (gradedProductTable D.presentation.leftFields (left v) x)
          (D.leftGauge x ^ G.input.graph.val.leftDegree v))
    (rightRead : ∀ v, Sum.inr v ∉ Set.range G.ports → ∀ y,
      gradedProductTable P.rightFields (G.input.rightMarks v) y =
        Mul.mul (α := P.field.K) (gradedProductTable D.presentation.rightFields (right v) y)
          (D.rightGauge y ^ G.input.graph.val.rightDegree v))
    (colour : Fin n → Fin l ⊕ Fin r) :
    (G.retableOnGraph left right legal).tensor colour =
      D.exposedGauge (D.boundaryGaugePattern G) colour * G.tensor colour := by
  let H : ResidueBoundaryGadget D.residuePalette word := G.retableOnGraph left right legal
  let originalLeft (v : Fin G.input.graph.val.leftVertices) :=
    gradedProductTable P.leftFields (G.input.leftMarks v)
  let originalRight (v : Fin G.input.graph.val.rightVertices) :=
    gradedProductTable P.rightFields (G.input.rightMarks v)
  let framedLeft (v : Fin G.input.graph.val.leftVertices) : Fin l → P.field.K :=
    gradedProductTable D.presentation.leftFields (left v)
  let framedRight (v : Fin G.input.graph.val.rightVertices) : Fin r → P.field.K :=
    gradedProductTable D.presentation.rightFields (right v)
  change H.tensor colour = _
  rw [H.tensor_eq_weightedRead,G.tensor_eq_weightedRead]
  exact D.weightedRead_gauged_eq_exposedGauge_mul G originalLeft framedLeft originalRight framedRight
    leftRead rightRead
    (fun v terminal x => by
      have empty : left v = [] := targetBare.1 v terminal
      simp [originalLeft,framedLeft,sourceBare.1 v terminal,empty,gradedProductTable])
    (fun v terminal y => by
      have empty : right v = [] := targetBare.2 v terminal
      simp [originalRight,framedRight,sourceBare.2 v terminal,empty,gradedProductTable])
    colour

end FramedProductData
end SymPlGH.TwoSorted
