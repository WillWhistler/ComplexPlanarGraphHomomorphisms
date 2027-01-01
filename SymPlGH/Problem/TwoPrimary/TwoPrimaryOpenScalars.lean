module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenFibre
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenGeometry

/-!
# The scalar and phase of the open projection

Every interior host vertex contributes its discarded-colour count.
Every exposed port contributes its residual phase at the pinned
colour. Its full original degree is used in the exponent.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- The gauge at a boundary vertex: the residual gauge raised to its degree. -/
def boundaryGauge (v : Host D G) (colour : Fin q ⊕ Fin q) : P.field.K :=
  Sum.elim (fun x => residualGauge D false x ^ boundaryVertexDegree G.input.graph.val v)
    (fun y => residualGauge D true y ^ boundaryVertexDegree G.input.graph.val v) colour

/-- The diagonal factor of a boundary colouring: the product of the boundary gauges at the ports. -/
def diagonal (colour : Fin arity → Fin q ⊕ Fin q) : P.field.K :=
  ∏ i, boundaryGauge D G (G.ports i) (colour i)

/-- The integer scale of the open projection. -/
def scale : ℕ :=
  m ^ (G.input.graph.val.leftVertices + G.input.graph.val.rightVertices - arity) *
    ((∏ v, D.wordScale false (D.leftSourceWord G.input v)) *
      ∏ v, D.wordScale true (D.rightSourceWord G.input v))

/-- The scale of the open projection is positive. -/
theorem scale_pos (positive : 0 < q) : 0 < scale D G := by
  unfold scale
  exact Nat.mul_pos (pow_pos (Nat.zero_lt_of_lt (D.reference false).isLt) _)
    (Nat.mul_pos
      (Finset.prod_pos fun _ _ => D.wordScale_pos false _ positive)
      (Finset.prod_pos fun _ _ => D.wordScale_pos true _ positive))

private theorem portState_side (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i)
    {v : Host D G} {x : Fin q ⊕ Fin q} (read : portState G.ports colour v = some x) :
    shoreSide x = shoreSide v := by
  unfold portState at read
  split at read
  · rename_i hit
    have h := (typed (Classical.choose hit)).trans (G.typed (Classical.choose hit)).symm
    rw [Classical.choose_spec hit] at h
    exact (congrArg shoreSide (Option.some.inj read).symm).trans h
  · cases read

private theorem portScale_product (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i) :
    ((∏ v : Fin G.input.graph.val.leftVertices,
      pinScale D false (G.input.graph.val.leftDegree v) (boundaryLeftPin G.ports colour v)) *
     ∏ v : Fin G.input.graph.val.rightVertices,
      pinScale D true (G.input.graph.val.rightDegree v) (boundaryRightPin G.ports colour v)) =
      diagonal D G colour / (m : P.field.K)^arity := by
  let weight (v : Host D G) (x : Fin q ⊕ Fin q) := boundaryGauge D G v x / (m : P.field.K)
  have left (v : Fin G.input.graph.val.leftVertices) :
      pinScale D false (G.input.graph.val.leftDegree v) (boundaryLeftPin G.ports colour v) =
        ((portState G.ports colour (.inl v)).map (weight (.inl v))).getD 1 := by
    unfold boundaryLeftPin
    rcases read : portState G.ports colour (.inl v) with _ | (x | y)
    · rfl
    · rfl
    · cases portState_side D G colour typed read
  have right (v : Fin G.input.graph.val.rightVertices) :
      pinScale D true (G.input.graph.val.rightDegree v) (boundaryRightPin G.ports colour v) =
        ((portState G.ports colour (.inr v)).map (weight (.inr v))).getD 1 := by
    unfold boundaryRightPin
    rcases read : portState G.ports colour (.inr v) with _ | (x | y)
    · rfl
    · cases portState_side D G colour typed read
    · rfl
  simp only [left,right]
  calc
    _ = ∏ v : Host D G, ((portState G.ports colour v).map (weight v)).getD 1 :=
      (Fintype.prod_sum_type _).symm
    _ = ∏ i, weight (G.ports i) (colour i) := prod_portState G.ports colour weight
    _ = _ := by simp only [weight,diagonal,Finset.prod_div_distrib,Fin.prod_const]

/-- The scale at a left vertex for a boundary colouring. -/
def leftScale (colour : Fin arity → Fin q ⊕ Fin q) (v : Fin G.input.graph.val.leftVertices) : P.field.K :=
  (m : P.field.K) * (D.wordScale false (D.leftSourceWord G.input v) : P.field.K) *
    pinScale D false (G.input.graph.val.leftDegree v) (boundaryLeftPin G.ports colour v)

/-- The scale at a right vertex for a boundary colouring. -/
def rightScale (colour : Fin arity → Fin q ⊕ Fin q) (v : Fin G.input.graph.val.rightVertices) : P.field.K :=
  (m : P.field.K) * (D.wordScale true (D.rightSourceWord G.input v) : P.field.K) *
    pinScale D true (G.input.graph.val.rightDegree v) (boundaryRightPin G.ports colour v)

/-- For a correctly typed port colouring, the product of all left and right vertex scales is the
    assembly scale times the diagonal factor. -/
theorem scale_product (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i) :
    ((∏ v, leftScale D G colour v) * ∏ v, rightScale D G colour v) =
      (scale D G : P.field.K) * diagonal D G colour := by
  let vl := G.input.graph.val.leftVertices
  let vr := G.input.graph.val.rightVertices
  have bound : arity ≤ vl+vr := by
    simpa only [Fintype.card_fin,Fintype.card_sum] using Fintype.card_le_of_injective G.ports G.ports.injective
  let l := ∏ v, (D.wordScale false (D.leftSourceWord G.input v) : P.field.K)
  let r := ∏ v, (D.wordScale true (D.rightSourceWord G.input v) : P.field.K)
  let lp := ∏ v : Fin vl, pinScale D false (G.input.graph.val.leftDegree v) (boundaryLeftPin G.ports colour v)
  let rp := ∏ v : Fin vr, pinScale D true (G.input.graph.val.rightDegree v) (boundaryRightPin G.ports colour v)
  have diagonalRead : lp * rp = diagonal D G colour / (m : P.field.K)^arity :=
    portScale_product D G colour typed
  have live : (m : P.field.K)^arity ≠ 0 := pow_ne_zero _ (discardedCount_ne_zero D)
  have splitPower : (m : P.field.K)^(vl+vr) = (m : P.field.K)^(vl+vr-arity) * (m : P.field.K)^arity := by
    rw [← pow_add,Nat.sub_add_cancel bound]
  simp only [leftScale,rightScale,scale,Finset.prod_mul_distrib,Fin.prod_const,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  change ((m : P.field.K)^vl * l * lp) * ((m : P.field.K)^vr * r * rp) =
    ((m : P.field.K)^(vl+vr-arity) * (l*r)) * diagonal D G colour
  calc
    _ = ((m : P.field.K)^vl * (m : P.field.K)^vr) * ((l*r) * (lp*rp)) := by ac_rfl
    _ = _ := by
      rw [diagonalRead,← pow_add,splitPower]
      field_simp

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
