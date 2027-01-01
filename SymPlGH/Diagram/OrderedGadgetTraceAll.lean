module

public import SymPlGH.Diagram.OrderedGadgetPartialTrace
public import SymPlGH.Diagram.OrderedGadgetVerticalOperator

/-!
# Complete operator trace

Repeatedly close the adjacent last row and column ports until the operator
has no boundary. This gives a planar closed gadget whose value is exactly
the matrix trace. The result includes width zero, empty finite domains and
the cyclic law for vertically composed operators.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u
variable {R : Type u} {d : ℕ}

/-- Close all matching column and row wires from the centre outward. -/
def traceAll : (width : ℕ) →
    OrderedGadget R d (width + width) → OrderedGadget R d 0
  | 0, gadget => gadget.castPortCount (by omega)
  | width + 1, gadget => traceAll width gadget.partialTraceLast

/-- Full trace preserves componentwise outer-planarity. -/
theorem traceAll_planar (width : ℕ)
    (gadget : OrderedGadget R d (width + width))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (traceAll width gadget).IsComponentwiseOuterPlane := by
  induction width with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane _ gadget hplanar
  | succ width induction =>
      exact induction gadget.partialTraceLast
        (partialTraceLast_planar gadget hplanar)

/-- Every closed pair reduces structural size by at least three entries. -/
theorem itemCount_traceAll_add_three_mul_le (width : ℕ)
    (gadget : OrderedGadget R d (width + width)) :
    (traceAll width gadget).itemCount + 3 * width ≤ gadget.itemCount := by
  induction width with
  | zero => simp [traceAll]
  | succ width induction =>
      have hlast := itemCount_partialTraceLast_add_three_le gadget
      have hrest := induction gadget.partialTraceLast
      change (traceAll width gadget.partialTraceLast).itemCount +
        3 * (width + 1) ≤ gadget.itemCount
      omega

/-- The exact closed value is the sum of the operator's diagonal entries. -/
theorem evaluate_traceAll_eq_sum [CommSemiring R] (width : ℕ)
    (gadget : OrderedGadget R d (width + width)) :
    (traceAll width gadget).evaluate Fin.elim0 =
      ∑ assignment : Fin width → Domain d,
        gadget.operatorMatrix assignment assignment := by
  induction width with
  | zero =>
      simp only [traceAll, evaluate_castPortCount]
      rw [Fintype.sum_subsingleton
        (a := fun index : Fin 0 => Fin.elim0 index)]
      rw [operatorMatrix_apply]
      congr 1
      funext index
      exact Fin.elim0 index
  | succ width induction =>
      change (traceAll width gadget.partialTraceLast).evaluate Fin.elim0 = _
      rw [induction gadget.partialTraceLast]
      let reindex : ((Fin width → Domain d) × Domain d) ≃
          (Fin (width + 1) → Domain d) :=
        (Equiv.prodComm _ _).trans
          (Fin.snocEquiv (fun _ => Domain d))
      calc
        (∑ assignment : Fin width → Domain d,
          gadget.partialTraceLast.operatorMatrix
            assignment assignment) =
          ∑ assignment : Fin width → Domain d,
            ∑ value : Domain d,
              gadget.operatorMatrix
                (Fin.snoc assignment value)
                (Fin.snoc assignment value) := by
              apply Finset.sum_congr rfl
              intro assignment _
              exact operatorMatrix_partialTraceLast
                gadget assignment assignment
        _ = ∑ pair : (Fin width → Domain d) × Domain d,
              gadget.operatorMatrix
                (Fin.snoc pair.1 pair.2)
                (Fin.snoc pair.1 pair.2) := by
              rw [Fintype.sum_prod_type]
        _ = ∑ assignment : Fin (width + 1) → Domain d,
              gadget.operatorMatrix assignment assignment := by
              apply Fintype.sum_equiv reindex
              intro pair
              rfl

/-- The closed-value trace pairing of two operator gadgets. The order
matches the convention that vertical composition reads `second * first`. -/
def tracePairing [CommSemiring R] (width : ℕ)
    (first second : OrderedGadget R d (width + width)) : R :=
  (traceAll width (first.verticalCompose second)).evaluate Fin.elim0

end SymPlGH.Diagram.OrderedGadget
