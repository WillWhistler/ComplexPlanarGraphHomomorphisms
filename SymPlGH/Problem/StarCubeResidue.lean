module

public import SymPlGH.Problem.StarCubeFrame
public import Mathlib.Algebra.BigOperators.ModEq

/-!
# Degree charges of the star cube

The arms at an even corner have coefficients `(-1, 2, -1)`.
An odd corner reverses all three signs. The signed degree is zero
at every corner and face, so reduction modulo the period yields a
legal ordered residue gadget at both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators

/-- Whether a corner has even coordinate sum. -/
def evenCorner (c : Corner) : Bool :=
  !(Bool.xor (Bool.xor (cornerBit c 0) (cornerBit c 1)) (cornerBit c 2))

/-- The three signed multiplicities on the faces through a corner. -/
def signedArms (c : Corner) (a : Axis) : ℤ :=
  if evenCorner c then (![-1, 2, -1] : Axis → ℤ) a else -((![-1, 2, -1] : Axis → ℤ) a)

private theorem signed_sum_corner (c : Corner) : (∑ a, signedArms c a) = 0 := by
  change (∑ a : Fin 3, signedArms c a) = 0
  by_cases h : evenCorner c = true <;> simp [signedArms, h, Fin.sum_univ_three]

private theorem signed_sum_face (v : Face) :
    (∑ e : Arm, if armFace e.1 e.2 = v then signedArms e.1 e.2 else 0) = 0 := by
  fin_cases v <;> decide

/-- One canonical nonnegative multiplicity per signed incidence. -/
def armCopies (period : ℕ) (c : Corner) (a : Axis) : ℕ :=
  (signedArms c a % (period : ℤ)).toNat

/-- The number of arm copies is congruent to the signed arm count modulo the period. -/
theorem armCopies_modEq (period : ℕ) (positive : 0 < period) (c : Corner) (a : Axis) :
    (armCopies period c a : ℤ) ≡ signedArms c a [ZMOD (period : ℤ)] := by
  unfold armCopies
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))]
  exact Int.mod_modEq _ _

/-- The number of copies of a numbered edge of the frame. -/
def copies (period : ℕ) (e : Fin frameCode.edges.length) : ℕ :=
  let p := edgeNumber.symm e
  armCopies period p.1 p.2

/-- The actual sorted planar input with the physical parallel arms. -/
def plane (period : ℕ) : PlaneInput := framePlane.replicateEdgeOccurrences (copies period)

/-- The degree of a face is the number of arm copies at it. -/
theorem leftDegree (period : ℕ) (v : Face) :
    (plane period).val.leftDegree v = ∑ e : Arm,
      if armFace e.1 e.2 = v then armCopies period e.1 e.2 else 0 := by
  refine (frameCode.leftDegree_replicateEdgeOccurrences (copies period) v).trans ?_
  rw [Finset.sum_filter, ← edgeNumber.sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fin.val_inj]

/-- The degree of a corner is the number of arm copies at it. -/
theorem rightDegree (period : ℕ) (c : Corner) :
    (plane period).val.rightDegree c = ∑ a : Axis, armCopies period c a := by
  refine (frameCode.rightDegree_replicateEdgeOccurrences (copies period) c).trans ?_
  rw [Finset.sum_filter, ← edgeNumber.sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fin.val_inj, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- The period divides every left degree. -/
theorem period_dvd_leftDegree (period : ℕ) (positive : 0 < period) (v : Face) :
    period ∣ (plane period).val.leftDegree v := by
  rw [leftDegree]
  have term (e : Arm) : ((if armFace e.1 e.2 = v then armCopies period e.1 e.2 else 0 : ℕ) : ℤ) ≡
      (if armFace e.1 e.2 = v then signedArms e.1 e.2 else 0) [ZMOD (period : ℤ)] := by
    by_cases h : armFace e.1 e.2 = v
    · simpa only [ite_eq_left h] using armCopies_modEq period positive e.1 e.2
    · simp [h]
  have total := Int.ModEq.sum (s := Finset.univ) (fun e _ => term e)
  rw [signed_sum_face, Int.modEq_zero_iff_dvd, ← Nat.cast_sum] at total
  exact_mod_cast total

/-- The period divides every right degree. -/
theorem period_dvd_rightDegree (period : ℕ) (positive : 0 < period) (c : Corner) :
    period ∣ (plane period).val.rightDegree c := by
  rw [rightDegree]
  have total := Int.ModEq.sum (s := Finset.univ) (fun a _ => armCopies_modEq period positive c a)
  rw [signed_sum_corner, Int.modEq_zero_iff_dvd, ← Nat.cast_sum] at total
  exact_mod_cast total

/-- The two left ports expose the fixed faces of the signed radial cube. -/
def residueGadget {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) : ResidueBoundaryGadget R (fun _ : Fin 2 => false) where
  input := noFieldsInput P (plane period)
  ports := ports
  typed := fun _ => rfl
  ordered := framePlane_ordered.replicateEdgeOccurrences framePlane (copies period)
  legal := by
    constructor
    · intro v _
      change 0 % R.leftOrder = (plane period).val.leftDegree v % R.leftOrder
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (leftPeriod.trans (period_dvd_leftDegree period positive v))]
    · intro v _
      change 0 % R.rightOrder = (plane period).val.rightDegree v % R.rightOrder
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (rightPeriod.trans (period_dvd_rightDegree period positive v))]

end SymPlGH.TwoSorted.StarCube
