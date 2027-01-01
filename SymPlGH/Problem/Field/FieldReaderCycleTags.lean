module

public import SymPlGH.Problem.Field.FieldReaderCycleDrawing
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets

/-!
# Literal tags of the mixed reader cycle

The two neutral left sites see complementary bundles. The interior
right field is placed at the degree of its own full tag. The
exposed control then has the opposite tag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open scoped Classical

variable {period : ℕ}

/-- Positive representatives of the four signed arm exponents,
in occurrence order. The sum at either left site is twice the period. -/
def bundleCopies (a b : Fin period) : Fin code.edges.length → ℕ :=
  ![period + a.val,period - b.val,period + b.val,period - a.val]

/-- The plane input with the bundle replicated by the tags. -/
def bundlePlane (a b : Fin period) : PlaneInput :=
  frame.replicateEdgeOccurrences (bundleCopies a b)

/-- The bundle plane has ordered boundary ports. -/
theorem bundle_ordered (a b : Fin period) : (bundlePlane a b).HasOrderedBoundary ports :=
  frame_ordered.replicateEdgeOccurrences frame (bundleCopies a b)

set_option backward.isDefEq.respectTransparency false in
/-- Both left vertices of the bundle plane have degree `2 * period`. -/
theorem bundle_left_degree (a b : Fin period) (v : Fin 2) :
    (bundlePlane a b).val.leftDegree v = 2 * period := by
  change (code.replicateEdgeOccurrences (bundleCopies a b)).leftDegree v = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_filter]
  have ha := a.isLt
  have hb := b.isLt
  fin_cases v <;> simp [code, bundleCopies, Fin.sum_univ_succ] <;> omega

/-- The field sits at the sum of its two incident arm lengths. -/
def fieldDegree (a b : Fin period) : ℕ := (period + a.val) + (period - b.val)

/-- The exposed right site balances the field degree. -/
def controlDegree (a b : Fin period) : ℕ := (period + b.val) + (period - a.val)

set_option backward.isDefEq.respectTransparency false in
/-- The field vertex `0` of the bundle plane has right degree `fieldDegree a b`. -/
theorem bundleRightDegree_field (a b : Fin period) :
    (bundlePlane a b).val.rightDegree (0 : Fin 2) = fieldDegree a b := by
  change (code.replicateEdgeOccurrences (bundleCopies a b)).rightDegree (0 : Fin 2) = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_filter]
  simp [code,bundleCopies,Fin.sum_univ_succ,fieldDegree]

set_option backward.isDefEq.respectTransparency false in
/-- The control vertex `1` of the bundle plane has right degree `controlDegree a b`. -/
theorem bundleRightDegree_control (a b : Fin period) :
    (bundlePlane a b).val.rightDegree (1 : Fin 2) = controlDegree a b := by
  change (code.replicateEdgeOccurrences (bundleCopies a b)).rightDegree (1 : Fin 2) = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_filter]
  simp [code,bundleCopies,Fin.sum_univ_succ,controlDegree,add_comm]

/-- The field and control degrees of a reader cycle sum to `4` times the period. -/
theorem fieldDegree_add_controlDegree (a b : Fin period) :
    fieldDegree a b + controlDegree a b = 4 * period := by
  unfold fieldDegree controlDegree
  have ha := a.isLt
  have hb := b.isLt
  omega

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

def markRow (a b : Fin period) (positive : 0 < period)
    (mark : Fin P.rightFields.length) (v : Fin 2) :
    List (Fin P.rightFields.length × Fin period) :=
  if v = 0 then [(mark,⟨fieldDegree a b % period, Nat.mod_lt _ positive⟩)] else []

/-- Form the actual marked cycle with the ordered three-port cut.
The field index and its lifted grade are read at the private right site. -/
def taggedGadget (a b : Fin period) (positive : 0 < period)
    (mark : Fin P.rightFields.length)
    (grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder]) :
    CyclicBoundaryGadget R period word where
  graph := bundlePlane a b
  ports := ports
  typed i := by fin_cases i <;> rfl
  ordered := bundle_ordered a b
  left _ := []
  right := markRow a b positive mark
  leftLift _ _ h := (List.not_mem_nil h).elim
  rightLift v entry inside := by
    change Fin 2 at v
    change entry ∈ markRow a b positive mark v at inside
    by_cases same : v = 0
    · simp [markRow,same] at inside
      subst entry
      exact grade
    · simp [markRow,same] at inside
  leftClosed v off := by
    change Fin 2 at v
    fin_cases v
    · exact (off ⟨0,rfl⟩).elim
    · exact (off ⟨2,rfl⟩).elim
  rightClosed v off := by
    change Fin 2 at v
    fin_cases v
    · change fieldDegree a b % period ≡ (bundlePlane a b).val.rightDegree (0 : Fin 2) [MOD period]
      rw [bundleRightDegree_field]
      exact Nat.mod_mod _ _
    · exact (off ⟨1,rfl⟩).elim

/-- When the field degree is congruent to the right grade of `mark`, the tagged gadget carries the
    single right mark `mark` at the field vertex `0` and no right marks at vertex `1`. -/
theorem taggedGadget_rightMarks (a b : Fin period) (positive : 0 < period)
    (mark : Fin P.rightFields.length)
    (grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder])
    (v : Fin 2) :
    ((taggedGadget R a b positive mark grade).right v).map Prod.fst =
      if v = 0 then [mark] else [] := by
  change (markRow a b positive mark v).map Prod.fst = _
  by_cases h : v = 0 <;> simp [markRow,h]

end SymPlGH.TwoSorted.FieldReaderCycle
