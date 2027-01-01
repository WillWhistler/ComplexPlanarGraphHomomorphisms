module

public import SymPlGH.Problem.Odd.OddDerivativeCubeFrame

/-!
# Marked residue placements in the derivative cube

An even corner uses the three supplied positive bundle lengths. An
odd corner uses their period complements. Each face has total degree
twice the period and the two exposed corner words are empty.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace frameCode framePlane edgeNumber frameCode_get evenCorner)
open scoped Classical BigOperators

variable (period : ℕ) (mark : Axis → ℕ)

/-- One bundle between a corner and an incident face. -/
def copiesAt (c : Corner) (a : Axis) : ℕ :=
  if evenCorner c then mark a else period - mark a

/-- The number of copies placed on an edge of the frame, given by the marked residue placement. -/
def copies (e : Fin frameCode.edges.length) : ℕ :=
  copiesAt period mark (edgeNumber.symm e).1 (edgeNumber.symm e).2

/-- The ordered radial drawing, with one bundle at each incidence. -/
def plane : PlaneInput := framePlane.replicateEdgeOccurrences (copies period mark)

private def faceAxis (v : Face) : Axis := ⟨v.val / 2,by omega⟩

private theorem armAxis_of_face : ∀ (e : Arm) (v : Face), armFace e.1 e.2 = v → e.2 = faceAxis v := by
  decide

private theorem faceArm_count (v : Face) (parity : Bool) :
    (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v ∧ evenCorner e.1 = parity).card = 2 := by
  fin_cases v <;> cases parity <;> decide

/-- When all marks are at most the period, every face vertex of the derivative cube plane has left
    degree twice the period. -/
theorem face_degree (v : Face) (bounds : ∀ a, mark a ≤ period) :
    (plane period mark).val.leftDegree v = 2 * period := by
  calc
    _ = ∑ e : Arm, if armFace e.1 e.2 = v then copiesAt period mark e.1 e.2 else 0 := by
      refine (frameCode.leftDegree_replicateEdgeOccurrences (copies period mark) v).trans ?_
      rw [Finset.sum_filter, ← edgeNumber.sum_comp]
      simp only [frameCode_get,copies,Equiv.symm_apply_apply,Fin.val_inj]
    _ = ∑ e : Arm,
        ((if armFace e.1 e.2 = v ∧ evenCorner e.1 = true then mark (faceAxis v) else 0) +
          (if armFace e.1 e.2 = v ∧ evenCorner e.1 = false then period - mark (faceAxis v) else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases incident : armFace e.1 e.2 = v
      · have axis := armAxis_of_face e v incident
        cases parity : evenCorner e.1 <;> simp [copiesAt,axis,parity]
      · simp [incident]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
        Finset.sum_const,faceArm_count,faceArm_count]
      have bound := bounds (faceAxis v)
      simp only [nsmul_eq_mul]
      omega

/-- The right degree of a corner is the sum of the marks at an even corner and the sum of their
    complements to the period at an odd corner. -/
theorem cornerDegree (c : Corner) : (plane period mark).val.rightDegree c =
    if evenCorner c then ∑ a : Axis, mark a else ∑ a : Axis, (period - mark a) := by
  calc
    _ = ∑ a : Axis, copiesAt period mark c a := by
      refine (frameCode.rightDegree_replicateEdgeOccurrences (copies period mark) c).trans ?_
      rw [Finset.sum_filter, ← edgeNumber.sum_comp]
      simp only [frameCode_get,copies,Equiv.symm_apply_apply,Fin.val_inj,Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp
    _ = _ := by by_cases parity : evenCorner c = true <;> simp [copiesAt,parity]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- Every interior corner retains its entire prescribed word. -/
def cornerMarks (positive negative : List (Fin P.rightFields.length)) (c : Corner) :
    List (Fin P.rightFields.length) :=
  if Sum.inr c ∈ Set.range ports then [] else if evenCorner c then positive else negative

/-- The radial cube with legal positive and negative words at its
six private corners and two unmarked ordered terminals. -/
def residueGadget
    (bounds : ∀ a, mark a ≤ period) (leftPeriod : R.leftOrder ∣ period)
    (positive negative : List (Fin P.rightFields.length))
    (positiveLaw : (positive.map R.right_grade).sum ≡ ∑ a : Axis, mark a [MOD R.rightOrder])
    (negativeLaw : (negative.map R.right_grade).sum ≡ ∑ a : Axis, (period - mark a) [MOD R.rightOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin 2 => true) where
  input := ⟨plane period mark,fun _ => [],cornerMarks positive negative⟩
  ports := ports
  typed := fun _ => rfl
  ordered := frame_ordered.replicateEdgeOccurrences framePlane (copies period mark)
  legal := by
    constructor
    · intro v _
      change 0 % R.leftOrder = (plane period mark).val.leftDegree v % R.leftOrder
      have divides := leftPeriod.trans (dvd_mul_left period 2)
      rw [face_degree period mark v bounds, Nat.zero_mod, Nat.mod_eq_zero_of_dvd divides]
    · intro c privateCorner
      change Corner at c
      change Sum.inr c ∉ Set.range ports at privateCorner
      change ((cornerMarks positive negative c).map R.right_grade).sum % R.rightOrder =
        (plane period mark).val.rightDegree c % R.rightOrder
      rw [cornerDegree period mark c,cornerMarks,ite_eq_right privateCorner]
      by_cases parity : evenCorner c = true
      · simpa only [parity, ↓reduceIte, Nat.ModEq] using positiveLaw
      · simpa only [ite_eq_right parity, Nat.ModEq] using negativeLaw

end SymPlGH.TwoSorted.DerivativeCube
