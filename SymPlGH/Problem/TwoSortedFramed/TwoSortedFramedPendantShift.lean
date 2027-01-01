module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts

/-!
# Actual unary resources for a framed shift

One shift can include a field word and an actual rooted graph.
Its root degree contributes to the host degree, in addition to the
shift of the table grade. Each use contributes one nonzero scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

private theorem exists_bounded_periodic_shift (period sigma : ℕ) (positive : 0 < period)
    (divides : sigma ∣ period) (representative : Fin period) (degree : ℕ)
    (grade : representative.val % sigma = degree % sigma) :
    ∃ copies : Fin period,
      (representative.val + sigma * copies.val) % period = degree % period := by
  obtain ⟨copies,same⟩ :=
    exists_periodic_positive_shift period sigma divides representative degree grade
  have reduce : copies % period ≡ copies [MOD period] := Nat.mod_mod _ _
  have both := (Nat.ModEq.refl representative.val).add (reduce.mul_left sigma)
  exact ⟨⟨copies % period,Nat.mod_lt _ positive⟩,both.trans same⟩

private theorem framedProductFieldLabel_hasPendantShiftAtDegree
    {A K : Type} [Finite A] [Field K]
    (fields : List (A → K)) (order : ℕ) (positive : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (rootPositive : 0 < rootOrder)
    (roots : ∀ mark : Fin fields.length, ∀ x : A,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : A → K) (period sigma : ℕ) (periodPositive : 0 < period)
    (sigmaDvd : sigma ∣ period) (orderDvd : order ∣ period)
    (gaugeOrder : ∀ x, gauge x ^ period = 1)
    (shiftWord : List (Fin fields.length))
    (pendant : A → K) (rootDegree : ℕ) (scalar : K)
    (shiftGrade : gradedProductResidue fields order positive grade shiftWord =
      ⟨(sigma + rootDegree) % order,Nat.mod_lt _ positive⟩)
    (shiftRead : ∀ x, gradedProductTable fields shiftWord x * pendant x = scalar * gauge x ^ sigma)
    (label : Fin (framedTableFieldList (framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma)).length)
    (degree : ℕ)
    (legal : (framedTableFieldGrade (framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma) label).val = degree % sigma) :
    ∃ marks : List (Fin fields.length), ∃ copies : Fin period,
      gradedProductResidue fields order positive grade marks =
        ⟨(degree + copies.val * rootDegree) % order,Nat.mod_lt _ positive⟩ ∧
      ∀ x, gradedProductTable fields marks x * (pendant x) ^ copies.val =
        scalar ^ copies.val *
          ((framedTableFieldList (framedProductTableFinset fields order positive grade
            rootOrder rootPositive roots gauge period sigma)).get label x * gauge x ^ degree) := by
  let families := framedProductTableFinset fields order positive grade
    rootOrder rootPositive roots gauge period sigma
  obtain ⟨representative,base,repGrade,baseGrade,table⟩ :=
    framedProductFieldLabel_hasWordWitness fields order positive grade rootOrder
      rootPositive roots gauge period sigma label
  obtain ⟨copies,matchDegree⟩ := exists_bounded_periodic_shift period sigma periodPositive sigmaDvd
    representative degree (repGrade.trans legal)
  refine ⟨base ++ repeatMarkWord shiftWord copies.val,copies,?_,?_⟩
  · rw [gradedProductResidue_append,gradedProductResidue_repeatMarkWord,baseGrade,shiftGrade]
    apply Fin.ext
    have degreeMod : representative.val + sigma * copies.val ≡ degree [MOD order] := by
      change (representative.val + sigma * copies.val) % order = degree % order
      rw [← Nat.mod_mod_of_dvd (representative.val + sigma * copies.val) orderDvd,
        matchDegree,Nat.mod_mod_of_dvd degree orderDvd]
    have withPendant :=
      degreeMod.add_right (copies.val * rootDegree)
    change (representative.val + sigma * copies.val + copies.val * rootDegree) % order =
      (degree + copies.val * rootDegree) % order at withPendant
    rw [Nat.mul_comm sigma copies.val,Nat.add_assoc,← Nat.mul_add] at withPendant
    simpa [Nat.add_mod,Nat.mul_mod,Nat.mul_comm] using withPendant
  intro x
  have baseRead :
      (framedTableFieldList families).get label x * gauge x ^ representative.val =
        gradedProductTable fields base x := by
    change (framedTableFieldList (framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma)).get label x * gauge x ^ representative.val = _
    rw [table]
    exact framedNormalizedTable_mul_gauge gauge (gradedProductTable fields base) period
      representative.val periodPositive gaugeOrder x
  have powRead : gauge x ^ (representative.val + sigma * copies.val) = gauge x ^ degree :=
    pow_eq_pow_of_mod_eq (gauge x) period _ _ (gaugeOrder x) matchDegree
  calc
    _ = gradedProductTable fields base x *
        ((gradedProductTable fields shiftWord x) ^ copies.val * (pendant x) ^ copies.val) := by
      rw [gradedProductTable_append,gradedProductTable_repeatMarkWord]
      simp [Pi.mul_apply,Pi.pow_apply,mul_assoc]
    _ = gradedProductTable fields base x * (scalar * gauge x ^ sigma) ^ copies.val := by
      rw [← mul_pow,shiftRead]
    _ = _ := by
      rw [← baseRead,mul_pow,← pow_mul]
      calc
        _ = scalar ^ copies.val *
            ((framedTableFieldList families).get label x *
              (gauge x ^ representative.val * gauge x ^ (sigma * copies.val))) := by ring
        _ = _ := by rw [← pow_add,powRead]

/-- A left shift is witnessed by its original mark word and actual
unmarked unary graph. The grade includes the degree added by the
attachment, and the value has one fixed nonzero scalar. -/
structure LeftFramedPendantShift {l r : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} (D : FramedProductData P R) where
  pendant : ResidueBoundaryGadget R (fun _ : Fin 1 => false)
  unmarked : pendant.UnmarkedTerminals
  marks : List (Fin P.leftFields.length)
  grade : (marks.map R.left_grade).sum % R.leftOrder =
    (D.leftFramedOrder + TwinPhaseCompletionData.boundaryVertexDegree pendant.input.graph.val
      (pendant.ports 0)) % R.leftOrder
  scalar : P.field.K
  scalar_ne_zero : scalar ≠ 0
  read : ∀ x, gradedProductTable P.leftFields marks x * pendant.tensor (fun _ => Sum.inl x) =
    scalar * D.leftGauge x ^ D.leftFramedOrder

/-- The corresponding actual right-shore shift. -/
structure RightFramedPendantShift {l r : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} (D : FramedProductData P R) where
  pendant : ResidueBoundaryGadget R (fun _ : Fin 1 => true)
  unmarked : pendant.UnmarkedTerminals
  marks : List (Fin P.rightFields.length)
  grade : (marks.map R.right_grade).sum % R.rightOrder =
    (D.rightFramedOrder + TwinPhaseCompletionData.boundaryVertexDegree pendant.input.graph.val
      (pendant.ports 0)) % R.rightOrder
  scalar : P.field.K
  scalar_ne_zero : scalar ≠ 0
  read : ∀ y, gradedProductTable P.rightFields marks y * pendant.tensor (fun _ => Sum.inr y) =
    scalar * D.rightGauge y ^ D.rightFramedOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

set_option backward.isDefEq.respectTransparency false in
/-- Read any legal framed product using original fields and a
bounded number of actual left-hand pendant copies. -/
theorem LeftFramedPendantShift.exists_for_framedWord (S : LeftFramedPendantShift D)
    (marks : List (Fin D.presentation.leftFields.length)) (degree : ℕ)
    (legal : (marks.map D.residuePalette.left_grade).sum % D.leftFramedOrder =
      degree % D.leftFramedOrder) :
    let rootDegree := TwinPhaseCompletionData.boundaryVertexDegree S.pendant.input.graph.val
      (S.pendant.ports 0)
    ∃ original : List (Fin P.leftFields.length), ∃ copies : Fin D.leftPeriod,
      (original.map R.left_grade).sum % R.leftOrder = (degree + copies.val * rootDegree) % R.leftOrder ∧
      ∀ x, gradedProductTable P.leftFields original x * S.pendant.tensor (fun _ => Sum.inl x) ^ copies.val =
        S.scalar ^ copies.val * Mul.mul (α := P.field.K)
          (gradedProductTable D.presentation.leftFields marks x) (D.leftGauge x ^ degree) := by
  obtain ⟨label,gradeRead,table⟩ := D.exists_leftLabel_of_framedWord marks
  obtain ⟨original,copies,g,h⟩ := framedProductFieldLabel_hasPendantShiftAtDegree
    P.leftFields R.leftOrder R.leftPositive (fun mark => ⟨R.left_grade mark,R.leftGrade_lt mark⟩)
    D.leftRootOrder D.leftRootPositive D.leftRootOrZero D.leftGauge D.leftPeriod D.leftFramedOrder
    D.leftPeriodPositive (D.leftFramedDivides.trans D.leftOriginalPeriod) D.leftOriginalPeriod
    D.leftGaugeOrder S.marks (fun x => S.pendant.tensor (fun _ => Sum.inl x)) _
    S.scalar (Fin.ext S.grade) S.read label degree (gradeRead.trans legal)
  refine ⟨original,copies,congrArg Fin.val g,?_⟩
  intro x
  rw [← table]
  exact h x

set_option backward.isDefEq.respectTransparency false in
/-- The right-hand placement uses the same degree and scalar conventions. -/
theorem RightFramedPendantShift.exists_for_framedWord (S : RightFramedPendantShift D)
    (marks : List (Fin D.presentation.rightFields.length)) (degree : ℕ)
    (legal : (marks.map D.residuePalette.right_grade).sum % D.rightFramedOrder =
      degree % D.rightFramedOrder) :
    let rootDegree := TwinPhaseCompletionData.boundaryVertexDegree S.pendant.input.graph.val
      (S.pendant.ports 0)
    ∃ original : List (Fin P.rightFields.length), ∃ copies : Fin D.rightPeriod,
      (original.map R.right_grade).sum % R.rightOrder = (degree + copies.val * rootDegree) % R.rightOrder ∧
      ∀ y, gradedProductTable P.rightFields original y * S.pendant.tensor (fun _ => Sum.inr y) ^ copies.val =
        S.scalar ^ copies.val * Mul.mul (α := P.field.K)
          (gradedProductTable D.presentation.rightFields marks y) (D.rightGauge y ^ degree) := by
  obtain ⟨label,gradeRead,table⟩ := D.exists_rightLabel_of_framedWord marks
  obtain ⟨original,copies,g,h⟩ := framedProductFieldLabel_hasPendantShiftAtDegree
    P.rightFields R.rightOrder R.rightPositive (fun mark => ⟨R.right_grade mark,R.rightGrade_lt mark⟩)
    D.rightRootOrder D.rightRootPositive D.rightRootOrZero D.rightGauge D.rightPeriod D.rightFramedOrder
    D.rightPeriodPositive (D.rightFramedDivides.trans D.rightOriginalPeriod) D.rightOriginalPeriod
    D.rightGaugeOrder S.marks (fun y => S.pendant.tensor (fun _ => Sum.inr y)) _
    S.scalar (Fin.ext S.grade) S.read label degree (gradeRead.trans legal)
  refine ⟨original,copies,congrArg Fin.val g,?_⟩
  intro y
  rw [← table]
  exact h y

end SymPlGH.TwoSorted
