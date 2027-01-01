module

public import SymPlGH.Problem.TwoSorted.TwoSortedWordResidueEdgeScale
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Uniform edge scaling for ordered boundary gadgets

A scalar on every edge contributes a single factor to the pinned
boundary tensor. The ordered ports, their charges, and all mark rows
are independent of the edge scaling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool}

/-- Read the same actual gadget with the edge-scaled interaction. -/
def edgeScaleEquiv (scale : P.field.K) :
    ResidueBoundaryGadget R word ≃ ResidueBoundaryGadget (R.edgeScaled scale) word where
  toFun G := G.retableOnGraph G.input.leftMarks G.input.rightMarks G.legal
  invFun G := G.retableOnGraph G.input.leftMarks G.input.rightMarks G.legal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Edge scaling preserves unmarked terminals in both directions. -/
@[simp] theorem edgeScaleEquiv_unmarked_iff (scale : P.field.K) (G : ResidueBoundaryGadget R word) :
    (edgeScaleEquiv scale G).UnmarkedTerminals ↔ G.UnmarkedTerminals := Iff.rfl

/-- Edge scaling keeps the charge. -/
@[simp] theorem edgeScaleEquiv_charge (scale : P.field.K) (G : ResidueBoundaryGadget R word) :
    (edgeScaleEquiv scale G).charge = G.charge := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Parallel edges contribute with their full multiplicity. -/
theorem edgeScaleEquiv_tensor (scale : P.field.K) (G : ResidueBoundaryGadget R word) :
    (edgeScaleEquiv scale G).tensor = scale ^ G.input.graph.val.edges.length • G.tensor := by
  funext colour
  change (edgeScaleEquiv scale G).tensor colour =
    scale ^ G.input.graph.val.edges.length * G.tensor colour
  rw [(edgeScaleEquiv scale G).tensor_eq_weightedRead,G.tensor_eq_weightedRead]
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · simp only [weightedRead,ite_eq_left typed,edgeScaleEquiv,Equiv.coe_fn_mk,retableOnGraph,
      Presentation.edgeScaled,GraphCode.weightedBaseValue,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc,Finset.mul_sum]
  · simp [weightedRead,typed]

/-- For a nonzero scale, an edge scaled gadget has nonzero tensor exactly when the original does. -/
theorem edgeScaleEquiv_tensor_ne_zero_iff (scale : P.field.K) (nonzero : scale ≠ 0)
    (G : ResidueBoundaryGadget R word) :
    (show (Fin n → Fin l ⊕ Fin r) → P.field.K from (edgeScaleEquiv scale G).tensor) ≠ 0 ↔
      G.tensor ≠ 0 := by
  rw [edgeScaleEquiv_tensor]
  exact not_congr ((smul_eq_zero).trans (or_iff_right (pow_ne_zero _ nonzero)))

/-- For a nonzero scale, edge scaling preserves the projective ray of the tensor. -/
theorem edgeScaleEquiv_ray (scale : P.field.K) (nonzero : scale ≠ 0)
    (G : ResidueBoundaryGadget R word) :
    projectiveRay P.field.K
      (show (Fin n → Fin l ⊕ Fin r) → P.field.K from (edgeScaleEquiv scale G).tensor) =
      projectiveRay P.field.K G.tensor := by
  rw [edgeScaleEquiv_tensor,projectiveRay_smul_nonzero _ _ (pow_ne_zero _ nonzero)]

/-- At each fixed terminal charge the nonzero unmarked rays agree exactly. -/
theorem edgeScaled_unmarkedRaysAt_eq (scale : P.field.K) (nonzero : scale ≠ 0)
    (charge : ChargeWord R word) :
    unmarkedRaysAt (R.edgeScaled scale) word charge = unmarkedRaysAt R word charge := by
  apply Set.Subset.antisymm
  · rintro _ ⟨H,bare,grades,live,read⟩
    obtain ⟨G,rfl⟩ := (edgeScaleEquiv scale).surjective H
    exact ⟨G,(edgeScaleEquiv_unmarked_iff scale G).mp bare,
      (edgeScaleEquiv_charge scale G).symm.trans grades,
      (edgeScaleEquiv_tensor_ne_zero_iff scale nonzero G).mp live,
      (edgeScaleEquiv_ray scale nonzero G).symm.trans read⟩
  · rintro _ ⟨G,bare,grades,live,read⟩
    exact ⟨edgeScaleEquiv scale G,(edgeScaleEquiv_unmarked_iff scale G).mpr bare,
      (edgeScaleEquiv_charge scale G).trans grades,
      (edgeScaleEquiv_tensor_ne_zero_iff scale nonzero G).mpr live,
      (edgeScaleEquiv_ray scale nonzero G).trans read⟩

/-- For a nonzero scale, the edge scaled palette has finitely many unmarked rays exactly when the
    original does. -/
theorem finite_unmarkedRays_edgeScaled_iff (scale : P.field.K) (nonzero : scale ≠ 0) :
    (unmarkedRays (R.edgeScaled scale) word).Finite ↔ (unmarkedRays R word).Finite := by
  rw [unmarkedRays_finite_iff_all_charges (R.edgeScaled scale) word,
    unmarkedRays_finite_iff_all_charges R word]
  exact forall_congr' fun charge =>
    iff_of_eq (congrArg Set.Finite (edgeScaled_unmarkedRaysAt_eq scale nonzero charge))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
