module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenScalars
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenRead
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue
public import SymPlGH.Problem.PinnedTwinMoments

/-!
# Exact boundary tensor of the ordered two-primary lift

Interior marks cancel their host gauge at legal residues. A
terminal remains pinned at its physical colour and contributes its
residual gauge, which is determined by the terminal's charge.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- The retained colour of a colour on each shore. -/
def quotientColour : (Fin q ⊕ Fin q) → (Fin n ⊕ Fin n) :=
  Sum.map (D.retained false) (D.retained true)

/-- Quotient colours keep the shore. -/
@[simp] theorem quotientColour_side (x : Fin q ⊕ Fin q) :
    shoreSide (quotientColour D x) = shoreSide x := by cases x <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem left_fibre (unmarked : G.UnmarkedTerminals) (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i) (v : Fin G.input.graph.val.leftVertices) (x : Fin n) :
    (∑ i : Fin q, if D.retained false i = x then
      (effectiveLeft D G v i * pinIndicator (boundaryLeftPin G.ports colour v) i) *
        D.gauge false i ^ G.input.graph.val.leftDegree v else 0) =
      leftScale D G colour v *
        (((gradedProductTable D.inducedPalette.leftFields (G.input.leftMarks v) x : P.field.K) *
          pinIndicator (boundaryLeftPin G.ports (quotientColour D ∘ colour) v) x) *
           D.phase false x ^ G.input.graph.val.leftDegree v) := by
  let pin := boundaryLeftPin G.ports colour v
  have off := boundaryLeftPin_eq_none_iff G.ports colour (fun i => (typed i).trans (G.typed i).symm) v
  have legal (absent : pin = none) :
      EffectiveProduct.markGrade R false (D.leftSourceWord G.input v) ≡
        G.input.graph.val.leftDegree v [MOD D.projectedOrder false] :=
    (D.sourceWord_grade false (G.input.leftMarks v)).trans (G.legal.1 v (off.mp absent))
  have bare (present : pin ≠ none) : D.leftSourceWord G.input v = [] := by
    have atPort : Sum.inl v ∈ Set.range G.ports := by
      by_contra no_port
      exact present (off.mpr no_port)
    exact congrArg (List.map (D.sourceLabel false)) (unmarked.1 v atPort)
  have read := fibre_read D false (G.input.graph.val.leftDegree v) (D.leftSourceWord G.input v) pin x legal bare
  rw [D.leftSourceWord_read] at read
  simpa only [quotientColour,boundaryLeftPin_mapClass,effectiveLeft,attachedWordValue,leftScale,pin] using read

set_option backward.isDefEq.respectTransparency false in
private theorem rightFibre (unmarked : G.UnmarkedTerminals) (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i) (v : Fin G.input.graph.val.rightVertices) (y : Fin n) :
    (∑ i : Fin q, if D.retained true i = y then
      (effectiveRight D G v i * pinIndicator (boundaryRightPin G.ports colour v) i) *
        D.gauge true i ^ G.input.graph.val.rightDegree v else 0) =
      rightScale D G colour v *
        (((gradedProductTable D.inducedPalette.rightFields (G.input.rightMarks v) y : P.field.K) *
          pinIndicator (boundaryRightPin G.ports (quotientColour D ∘ colour) v) y) *
           D.phase true y ^ G.input.graph.val.rightDegree v) := by
  let pin := boundaryRightPin G.ports colour v
  have off := boundaryRightPin_eq_none_iff G.ports colour (fun i => (typed i).trans (G.typed i).symm) v
  have legal (absent : pin = none) :
      EffectiveProduct.markGrade R true (D.rightSourceWord G.input v) ≡
        G.input.graph.val.rightDegree v [MOD D.projectedOrder true] :=
    (D.sourceWord_grade true (G.input.rightMarks v)).trans (G.legal.2 v (off.mp absent))
  have bare (present : pin ≠ none) : D.rightSourceWord G.input v = [] := by
    have atPort : Sum.inr v ∈ Set.range G.ports := by
      by_contra no_port
      exact present (off.mpr no_port)
    exact congrArg (List.map (D.sourceLabel true)) (unmarked.2 v atPort)
  have read := fibre_read D true (G.input.graph.val.rightDegree v) (D.rightSourceWord G.input v) pin y legal bare
  rw [D.rightSourceWord_read] at read
  simpa only [quotientColour,boundaryRightPin_mapClass,effectiveRight,attachedWordValue,rightScale,pin] using read

set_option backward.isDefEq.respectTransparency false in
private theorem poweredHost_tensor (unmarked : G.UnmarkedTerminals) (colour : Fin arity → Fin q ⊕ Fin q) :
    poweredHostRead D G colour =
      Mul.mul (α := P.field.K) ((scale D G : P.field.K) * diagonal D G colour)
        (G.tensor (quotientColour D ∘ colour)) := by
  let g := G.input.graph.val
  let valid := Classical.choose G.input.graph.property
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · have projected : ∀ i, shoreSide ((quotientColour D ∘ colour) i) = word i :=
      fun i => (quotientColour_side D (colour i)).trans (typed i)
    have edgeTable :
        (fun i j => P.block i j ^ D.period.power) =
          fun i j => D.gauge false i * D.powered.core (D.retained false i) (D.retained true j) * D.gauge true j :=
      funext fun i => funext fun j => D.powered.read i j
    rw [poweredHostRead,ite_eq_left typed,edgeTable,GraphCode.weightedBaseValue_gauge,
      GraphCode.weightedBaseValue_contractClassFibres]
    rw [funext fun v => funext (left_fibre D G unmarked colour typed v),
      funext fun v => funext (rightFibre D G unmarked colour typed v)]
    rw [weightedBaseValue_mul_vertexScalars,scale_product D G colour typed]
    have target :=
      G.tensor_eq_weightedRead (quotientColour D ∘ colour)
    rw [ResidueBoundaryGadget.weightedRead,ite_eq_left projected] at target
    rw [target]
    change _ = Mul.mul (α := P.field.K) _
      (g.weightedBaseValue valid (fun x y => D.phase false x * D.powered.core x y * D.phase true y) _ _)
    first | rw [GraphCode.weightedBaseValue_gauge] | (dsimp only; rw [GraphCode.weightedBaseValue_gauge])
    rfl
  · have wrongProjected : ¬ ∀ i, shoreSide ((quotientColour D ∘ colour) i) = word i := by
      intro all
      exact typed (by simpa only [Function.comp_def,quotientColour_side] using all)
    first | rw [poweredHostRead,ite_eq_right typed,ResidueBoundaryGadget.tensor,ite_eq_right wrongProjected] | (rw [poweredHostRead, ite_eq_right typed, ResidueBoundaryGadget.tensor]; dsimp only; rw [ite_eq_right wrongProjected])
    exact (mul_zero _).symm

/-- The actual ordered lift reads the projected tensor with one known
positive integer and the degree-dependent diagonal. -/
theorem assemble_tensor (unmarked : G.UnmarkedTerminals) (colour : Fin arity → Fin q ⊕ Fin q) :
    (assemble D G).tensor colour =
      Mul.mul (α := P.field.K) ((scale D G : P.field.K) * diagonal D G colour)
        (G.tensor (quotientColour D ∘ colour)) :=
  (assemble_tensor_poweredHost D G colour).trans (poweredHost_tensor D G unmarked colour)

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
