module

public import SymPlGH.Source.Checkerboard.CheckerboardForestDartSwap
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism

/-!
# The original contours read by a live checkerboard map

Keep the actual original dart embedding and the two forests.
The current vertex and face walks are exact first returns after
crossing the selected edges on their respective sides.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {source : MapCode} (well : source.WellFormed)

/-- The two scans follow the original rotations and cross exactly
the previously joined physical edges. -/
structure CheckerboardContourRead {D : Type*} (active : PermutationSystem D)
    (origin : D → Fin source.dartCount) (primalEdges dualEdges : Set source.CanonicalEdgeDart) : Prop where
  injective : Function.Injective origin
  fresh : ∀ d, source.checkerboardEdgeName well (origin d) ∉ primalEdges ∪ dualEdges
  primal : FirstReturnOnEmbedding (source.rotationPermutation well * checkerboardForestDartSwap well primalEdges)
    active.left origin
  dual : FirstReturnOnEmbedding
    ((source.rotationPermutation well * source.pairingPermutation well) * checkerboardForestDartSwap well dualEdges)
    (active.left * active.right) origin

namespace CheckerboardContourRead

variable {well} {D E : Type*} {active : PermutationSystem D} {after : PermutationSystem E}
variable {origin : D → Fin source.dartCount} {primalEdges dualEdges : Set source.CanonicalEdgeDart}

/-- A contour read transports along an isomorphism of the active map. -/
protected theorem relabel (before : CheckerboardContourRead well active origin primalEdges dualEdges)
    (chart : active.Isomorphism after) :
    CheckerboardContourRead well after (origin ∘ chart.pointEquiv.symm) primalEdges dualEdges where
  injective := before.injective.comp chart.pointEquiv.symm.injective
  fresh d := before.fresh (chart.pointEquiv.symm d)
  primal := before.primal.relabel_index chart.pointEquiv.symm _ (fun d => by
    apply chart.pointEquiv.injective
    simpa only [Equiv.apply_symm_apply] using (chart.left_commutes (chart.pointEquiv.symm d)).symm)
  dual := before.dual.relabel_index chart.pointEquiv.symm _ (fun d => by
    apply chart.pointEquiv.injective
    simpa only [Equiv.apply_symm_apply] using (chart.product_commutes (chart.pointEquiv.symm d)).symm)

/-- Every local survivor remains fresh when the new edge sets only
append the two displayed physical pairs. -/
theorem of_cut (before : CheckerboardContourRead well active origin primalEdges dualEdges)
    {newPrimal newDual : Set source.CanonicalEdgeDart} (retained : E ↪ D) (a b : D)
    (mate : ∀ d, origin (active.right d) = source.pairing (origin d))
    (kept : ∀ d, retained d ∉ [a, b, active.right a, active.right b])
    (within : newPrimal ∪ newDual ⊆
      insert (source.checkerboardEdgeName well (origin a))
        (insert (source.checkerboardEdgeName well (origin b)) (primalEdges ∪ dualEdges)))
    (primal : FirstReturnOnEmbedding (source.rotationPermutation well * checkerboardForestDartSwap well newPrimal)
      after.left (origin ∘ retained))
    (dual : FirstReturnOnEmbedding
      ((source.rotationPermutation well * source.pairingPermutation well) * checkerboardForestDartSwap well newDual)
      (after.left * after.right) (origin ∘ retained)) :
    CheckerboardContourRead well after (origin ∘ retained) newPrimal newDual where
  injective := before.injective.comp retained.injective
  fresh d := by
    have distinct (p : D) (away : retained d ≠ p) (awayMate : retained d ≠ active.right p) :
        source.checkerboardEdgeName well (origin (retained d)) ≠ source.checkerboardEdgeName well (origin p) := by
      intro same
      rcases (source.checkerboardEdgeName_eq_iff_samePhysicalEdge well _ _).mp same with first | second
      · exact away (before.injective first)
      · rw [← mate] at second
        exact awayMate (before.injective second)
    have avoid : retained d ≠ a ∧ retained d ≠ b ∧ retained d ≠ active.right a ∧
        retained d ≠ active.right b := by simpa using kept d
    intro retired
    rcases Set.mem_insert_iff.mp (within retired) with same | tail
    · exact (distinct a avoid.1 avoid.2.2.1) same
    rcases Set.mem_insert_iff.mp tail with same | earlier
    · exact (distinct b avoid.2.1 avoid.2.2.2) same
    · exact before.fresh (retained d) earlier
  primal := primal
  dual := dual

end CheckerboardContourRead

/-- The two unedited physical scans return after one successor. -/
theorem checkerboardContourRead_initial :
    CheckerboardContourRead well (source.componentPermutationSystem well) id ∅ ∅ := by
  constructor
  · exact fun _ _ eq => eq
  · simp
  · simp only [checkerboardForestDartSwap_empty,mul_one]
    intro d
    exact ⟨1, Nat.zero_lt_one, by rw [pow_one]; rfl, fun _ positive early => by omega⟩
  · simp only [checkerboardForestDartSwap_empty,mul_one]
    intro d
    exact ⟨1, Nat.zero_lt_one, by rw [pow_one]; rfl, fun _ positive early => by omega⟩

end SymPlGH.Source.MapCode
