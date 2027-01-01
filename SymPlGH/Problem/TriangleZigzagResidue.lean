module

public import SymPlGH.Problem.TriangleZigzagPlane

/-!
# The ordered residue gadget of a triangle zigzag

Each edge bundle uses the canonical nonnegative representative of its
signed exponent. The sum of the incidences is a multiple of the period
at each vertex, including the two exposed rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators

/-- The cyclic order of the column tables. -/
def phase {j : ℕ} (i : Site j) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The phase of the next column is one more. -/
theorem phase_succ {j : ℕ} (i : Site j) : phase (i + 1) = phase i + 1 := by
  have next := trianglePrism_next_val (m := 6 * j + 4) i
  apply Fin.ext
  change (i + 1).val % 3 = (i.val % 3 + 1) % 3
  split at next <;> rw [next] <;> omega

/-- The phase of the previous column is two more. -/
theorem phase_pred {j : ℕ} (i : Site j) : phase (i - 1) = phase i + 2 := by
  have next := phase_succ (i - 1)
  rw [sub_add_cancel] at next
  rw [next, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]

/-- The number of occurrences in each of the original frame's bundles. -/
def copies (j period : ℕ) (e : Fin (frameCode j).edges.length) : ℕ :=
  let p := (edgeNumber j).symm e
  triangleZigzagCopies period (phase p.1) p.2

/-- The sorted plane graph with its specified arm exposures. -/
def plane (j period : ℕ) : PlaneInput :=
  (framePlane j).replicateEdgeOccurrences (copies j period)

private theorem arm_sum {j : ℕ} (v w : Site j) (a : Fin 3)
    (hit : ∀ c, armRow c a = v ↔ c = w) (f : Site j → ℕ) :
    (∑ c : Site j, if (armRow c a).val = v.val then f c else 0) = f w := by
  simp [Fin.val_inj, hit]

/-- The left degree of a site of the triangle zigzag plane is the sum of its zigzag copy counts at
    the three shifted phases. -/
theorem leftDegree (j period : ℕ) (v : Site j) :
    (plane j period).val.leftDegree v =
      triangleZigzagCopies period (phase v + 1) 0 + triangleZigzagCopies period (phase v) 1 +
        triangleZigzagCopies period (phase v + 2) 2 := by
  refine ((frameCode j).leftDegree_replicateEdgeOccurrences (copies j period) v).trans ?_
  rw [Finset.sum_filter, ← (edgeNumber j).sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Fin.sum_univ_three]
  rw [arm_sum v (v + 1) 0 (fun c => by rw [armRow_zero, sub_eq_iff_eq_add]),
    arm_sum v v 1 (fun c => by rw [armRow_one]),
    arm_sum v (v - 1) 2 (fun c => by rw [armRow_two, eq_sub_iff_add_eq]),
    phase_succ, phase_pred]

/-- The right degree of a site of the triangle zigzag plane is the sum over `a` of its zigzag copy
    counts at its phase. -/
theorem rightDegree (j period : ℕ) (v : Site j) :
    (plane j period).val.rightDegree v = ∑ a, triangleZigzagCopies period (phase v) a := by
  refine ((frameCode j).rightDegree_replicateEdgeOccurrences (copies j period) v).trans ?_
  rw [Finset.sum_filter, ← (edgeNumber j).sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Fin.val_inj]

/-- The zigzag itself is a legal ordered gadget on two left ports. -/
def residueGadget {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (j period : ℕ)
    (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) : ResidueBoundaryGadget R (fun _ : Fin 2 => false) where
  input := noFieldsInput P (plane j period)
  ports := ports j
  typed := fun _ => rfl
  ordered := (framePlane_ordered j).replicateEdgeOccurrences (framePlane j) (copies j period)
  legal := by
    constructor
    · intro v _
      have degree := congrArg (· % R.leftOrder) (leftDegree j period v)
      have neutral := Nat.mod_eq_zero_of_dvd
        (leftPeriod.trans (triangleZigzagCopies_rowDegree period positive (phase v)))
      exact (Nat.zero_mod R.leftOrder).trans (degree.trans neutral).symm
    · intro v _
      have degree := congrArg (· % R.rightOrder) (rightDegree j period v)
      have neutral := Nat.mod_eq_zero_of_dvd
        (rightPeriod.trans (triangleZigzagCopies_columnDegree period positive (phase v)))
      exact (Nat.zero_mod R.rightOrder).trans (degree.trans neutral).symm

end SymPlGH.TwoSorted.TriangleZigzag
