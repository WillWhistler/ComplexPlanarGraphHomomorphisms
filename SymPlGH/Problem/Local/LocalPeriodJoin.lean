module

public import SymPlGH.Problem.Local.LocalPeriodTotals
public import SymPlGH.Problem.NeutralJoinFielded

/-!
# Joining local residue graphs

Disjoint union adds the balance classes and multiplies the values.
Neutral bundles through two unmarked centres connect every component
and retain the class. The added colour sums give the exact scalar
for reduction back to the stronger residue language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r}

/-- The residue law is preserved by disjoint union. -/
theorem ResiduePalette.law_disjointUnion (R : ResiduePalette P) (first second : FieldedInput P)
    (firstLaw : R.Law first) (secondLaw : R.Law second) :
    R.Law (first.disjointUnion second) := by
  let g := first.graph.val
  let h := second.graph.val
  let valid := Classical.choose first.graph.property
  constructor
  · apply Fin.addCases <;> intro v
    · change ((Fin.addCases (motive := fun _ => List (Fin P.leftFields.length)) first.leftMarks second.leftMarks (v.castAdd _)).map R.left_grade).sum %
        R.leftOrder = (g.disjointUnion h).leftDegree (v.castAdd _) % R.leftOrder
      rw [Fin.addCases_left, g.disjointUnion_leftDegree_inl h v]
      exact firstLaw.1 v
    · change ((Fin.addCases (motive := fun _ => List (Fin P.leftFields.length)) first.leftMarks second.leftMarks (v.natAdd _)).map R.left_grade).sum %
        R.leftOrder = (g.disjointUnion h).leftDegree (v.natAdd _) % R.leftOrder
      rw [Fin.addCases_right, g.disjointUnion_leftDegree_inr h valid v]
      exact secondLaw.1 v
  · apply Fin.addCases <;> intro v
    · change ((Fin.addCases (motive := fun _ => List (Fin P.rightFields.length)) first.rightMarks second.rightMarks (v.castAdd _)).map R.right_grade).sum %
        R.rightOrder = (g.disjointUnion h).rightDegree (v.castAdd _) % R.rightOrder
      rw [Fin.addCases_left, g.disjointUnion_rightDegree_inl h v]
      exact firstLaw.2 v
    · change ((Fin.addCases (motive := fun _ => List (Fin P.rightFields.length)) first.rightMarks second.rightMarks (v.natAdd _)).map R.right_grade).sum %
        R.rightOrder = (g.disjointUnion h).rightDegree (v.natAdd _) % R.rightOrder
      rw [Fin.addCases_right, g.disjointUnion_rightDegree_inr h valid v]
      exact secondLaw.2 v

/-- The period balance class of a disjoint union is the sum. -/
theorem FieldedInput.periodBalanceClass_disjointUnion (first second : FieldedInput P)
    (R : ResiduePalette P) (period : ℕ)
    (firstLaw : (R.phaseLoosened period).Law first) (secondLaw : (R.phaseLoosened period).Law second) :
    (first.disjointUnion second).periodBalanceClass R period =
      first.periodBalanceClass R period + second.periodBalanceClass R period := by
  rw [(first.disjointUnion second).periodBalanceClass_eq_totals R period
    ((R.phaseLoosened period).law_disjointUnion first second firstLaw secondLaw),
    first.periodBalanceClass_eq_totals R period firstLaw,
    second.periodBalanceClass_eq_totals R period secondLaw]
  have leftTotal : (first.disjointUnion second).leftGradeTotal R =
      first.leftGradeTotal R + second.leftGradeTotal R := by
    unfold FieldedInput.leftGradeTotal
    change (∑ v : Fin (first.graph.val.leftVertices + second.graph.val.leftVertices),
      ((FieldedInput.disjointUnion first second).leftMarks v |>.map R.left_grade).sum) = _
    rw [Fin.sum_univ_add]
    simp only [FieldedInput.disjointUnion, Fin.addCases_left, Fin.addCases_right]
  have rightTotal : (first.disjointUnion second).rightGradeTotal R =
      first.rightGradeTotal R + second.rightGradeTotal R := by
    unfold FieldedInput.rightGradeTotal
    change (∑ v : Fin (first.graph.val.rightVertices + second.graph.val.rightVertices),
      ((FieldedInput.disjointUnion first second).rightMarks v |>.map R.right_grade).sum) = _
    rw [Fin.sum_univ_add]
    simp only [FieldedInput.disjointUnion, Fin.addCases_left, Fin.addCases_right]
  have edgeCount : (first.disjointUnion second).graph.val.edges.length =
      first.graph.val.edges.length + second.graph.val.edges.length := by
    simp [FieldedInput.disjointUnion, PlaneInput.disjointUnion, GraphCode.disjointUnion]
  rw [leftTotal, rightTotal, edgeCount]
  push_cast
  rw [show (first.leftGradeTotal R : ℤ) + (second.leftGradeTotal R : ℤ) -
      ((first.graph.val.edges.length : ℤ) + (second.graph.val.edges.length : ℤ)) =
        (first.leftGradeTotal R - (first.graph.val.edges.length : ℤ)) +
          (second.leftGradeTotal R - (second.graph.val.edges.length : ℤ)) by ring,
    show (first.rightGradeTotal R : ℤ) + (second.rightGradeTotal R : ℤ) -
      ((first.graph.val.edges.length : ℤ) + (second.graph.val.edges.length : ℤ)) =
        (first.rightGradeTotal R - (first.graph.val.edges.length : ℤ)) +
          (second.rightGradeTotal R - (second.graph.val.edges.length : ℤ)) by ring]
  rw [periodBundleDemand_add _ _ (first.leftTotalDifference_dvd R period firstLaw),
    periodBundleDemand_add _ _ (first.rightTotalDifference_dvd R period firstLaw)]
  push_cast
  ring

/-- The loosened residue law is preserved by neutral joins. -/
theorem ResiduePalette.phaseLoosened_law_neutralJoin (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) (law : (R.phaseLoosened period).Law input) :
    (R.phaseLoosened period).Law (input.neutralJoin period) := by
  let Q := R.phaseLoosened period
  have leftDvd : Q.leftOrder ∣ period := Nat.gcd_dvd_right _ _
  have rightDvd : Q.rightOrder ∣ period := Nat.gcd_dvd_right _ _
  constructor
  · apply Fin.lastCases
    · have h := leftDvd.trans (Nat.dvd_of_mod_eq_zero
        (input.graph.neutralJoin_leftCenterDegree_mod period))
      change ((Fin.snoc (α := fun _ => List (Fin P.leftFields.length)) input.leftMarks []
        (Fin.last input.graph.val.leftVertices)).map Q.left_grade).sum % Q.leftOrder = _
      rw [Fin.snoc_last, List.map_nil, List.sum_nil, Nat.zero_mod]
      exact (Nat.mod_eq_zero_of_dvd h).symm
    · intro v
      have h := Nat.ModEq.of_dvd leftDvd (input.graph.neutralJoin_oldLeftDegree_mod period v)
      change ((Fin.snoc (α := fun _ => List (Fin P.leftFields.length)) input.leftMarks [] v.castSucc).map
        Q.left_grade).sum % Q.leftOrder =
          (input.graph.neutralJoin period).val.leftDegree v.castSucc % Q.leftOrder
      rw [Fin.snoc_castSucc]
      exact (law.1 v).trans h.symm
  · apply Fin.lastCases
    · have h := rightDvd.trans (Nat.dvd_of_mod_eq_zero
        (input.graph.neutralJoin_rightCenterDegree_mod period))
      change ((Fin.snoc (α := fun _ => List (Fin P.rightFields.length)) input.rightMarks []
        (Fin.last input.graph.val.rightVertices)).map Q.right_grade).sum % Q.rightOrder = _
      rw [Fin.snoc_last, List.map_nil, List.sum_nil, Nat.zero_mod]
      exact (Nat.mod_eq_zero_of_dvd h).symm
    · intro v
      have h := Nat.ModEq.of_dvd rightDvd (input.graph.neutralJoin_oldRightDegree_mod period v)
      change ((Fin.snoc (α := fun _ => List (Fin P.rightFields.length)) input.rightMarks [] v.castSucc).map
        Q.right_grade).sum % Q.rightOrder =
          (input.graph.neutralJoin period).val.rightDegree v.castSucc % Q.rightOrder
      rw [Fin.snoc_castSucc]
      exact (law.2 v).trans h.symm

/-- Neutral joining preserves the class for every legal input, even
when the original graph has only isolated vertices or is empty. -/
theorem FieldedInput.periodBalanceClass_neutralJoin (input : FieldedInput P)
    (R : ResiduePalette P) (period : ℕ) (law : (R.phaseLoosened period).Law input) :
    (input.neutralJoin period).periodBalanceClass R period = input.periodBalanceClass R period := by
  let M := R.periodBalanceModulus period
  let added := input.graph.completionAnchorNumbers.length + 1
  let dL : ℤ := (input.leftGradeTotal R : ℤ) - input.graph.val.edges.length
  let dR : ℤ := (input.rightGradeTotal R : ℤ) - input.graph.val.edges.length
  have leftTotal : (input.neutralJoin period).leftGradeTotal R = input.leftGradeTotal R := by
    unfold FieldedInput.leftGradeTotal
    change (∑ v : Fin (input.graph.val.leftVertices + 1),
      ((Fin.snoc (α := fun _ => List (Fin P.leftFields.length)) input.leftMarks [] v).map R.left_grade).sum) = _
    rw [Fin.sum_univ_castSucc]
    simp
  have rightTotal : (input.neutralJoin period).rightGradeTotal R = input.rightGradeTotal R := by
    unfold FieldedInput.rightGradeTotal
    change (∑ v : Fin (input.graph.val.rightVertices + 1),
      ((Fin.snoc (α := fun _ => List (Fin P.rightFields.length)) input.rightMarks [] v).map R.right_grade).sum) = _
    rw [Fin.sum_univ_castSucc]
    simp
  have leftDifference : ((input.neutralJoin period).leftGradeTotal R : ℤ) -
      (input.neutralJoin period).graph.val.edges.length = dL + (period : ℤ) * -(added : ℤ) := by
    rw [leftTotal, show (input.neutralJoin period).graph = input.graph.neutralJoin period by rfl,
      input.graph.neutralJoin_edgeCount]
    push_cast
    dsimp [dL, added]
    ring
  have rightDifference : ((input.neutralJoin period).rightGradeTotal R : ℤ) -
      (input.neutralJoin period).graph.val.edges.length = dR + (period : ℤ) * -(added : ℤ) := by
    rw [rightTotal, show (input.neutralJoin period).graph = input.graph.neutralJoin period by rfl,
      input.graph.neutralJoin_edgeCount]
    push_cast
    dsimp [dR, added]
    ring
  have left := periodBundleDemand_shift_reduce R.leftOrder period M R.leftPositive
    (Nat.gcd_dvd_left _ _) dL (-(added : ℤ)) (input.leftTotalDifference_dvd R period law)
  have right := periodBundleDemand_shift_reduce R.rightOrder period M R.rightPositive
    (Nat.gcd_dvd_right _ _) dR (-(added : ℤ)) (input.rightTotalDifference_dvd R period law)
  rw [(input.neutralJoin period).periodBalanceClass_eq_totals R period
    (R.phaseLoosened_law_neutralJoin period input law), input.periodBalanceClass_eq_totals R period law,
    leftDifference, rightDifference]
  change (_ : ZMod M) = _
  simp only [Int.cast_sub, left, right, Int.cast_add]
  ring

end SymPlGH.TwoSorted
