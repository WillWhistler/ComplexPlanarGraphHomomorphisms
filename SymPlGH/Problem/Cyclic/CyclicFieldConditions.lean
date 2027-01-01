module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Graded fields of a cyclic datum

Conjugation carries a normalized moment to the opposite residue.
Framed labels have one common root-or-zero bound. Their grade-zero
units, products, and negative-grade conjugates are actual labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical

private theorem natCast_period_sub_one {sigma period : ℕ}
    (positive : 0 < period) (divides : sigma ∣ period) :
    ((period - 1 : ℕ) : ZMod sigma) = -1 := by
  have zero : (period : ZMod sigma) = 0 := (ZMod.natCast_eq_zero_iff period sigma).mpr divides
  rw [Nat.cast_sub (by omega),zero,Nat.cast_one,zero_sub]

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ}
  (D : TwinPhaseCompletionData F l r c d)

end TwinPhaseCompletionData

private theorem pow_eq_one_of_period_dvd {K : Type} [Field K]
    {a : K} {m n : ℕ} (h : a ^ m = 1) (dvd : m ∣ n) : a ^ n = 1 := by
  obtain ⟨t,rfl⟩ := dvd
  rw [pow_mul,h,one_pow]

private theorem framedProductLabel_rootOrZero
    {A K : Type} [Finite A] [Field K]
    (fields : List (A → K)) (order : ℕ) (positive : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (rootPositive : 0 < rootOrder)
    (roots : ∀ mark : Fin fields.length, ∀ x, fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : A → K) (period sigma : ℕ) (gaugePeriod : ∀ x, gauge x ^ period = 1)
    (label : Fin (framedTableFieldList (framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma)).length) (x : A) :
    let table := (framedTableFieldList (framedProductTableFinset fields order positive grade
      rootOrder rootPositive roots gauge period sigma)).get label
    table x = 0 ∨ table x ^ (rootOrder * period) = 1 := by
  obtain ⟨degree,word,_,_,read⟩ := framedProductFieldLabel_hasWordWitness fields order positive grade
    rootOrder rootPositive roots gauge period sigma label
  dsimp only
  rw [read]
  have gaugeRoot : gauge x ^ (rootOrder * period) = 1 :=
    pow_eq_one_of_period_dvd (gaugePeriod x) (dvd_mul_left _ _)
  have inverseRoot : ((gauge x)⁻¹ ^ degree.val) ^ (rootOrder * period) = 1 := by
    rw [← pow_mul,Nat.mul_comm degree.val, pow_mul, inv_pow,gaugeRoot,inv_one,one_pow]
  have wordRoot : gradedProductTable fields word x = 0 ∨
      gradedProductTable fields word x ^ (rootOrder * period) = 1 :=
    (gradedProductTable_rootOrZero fields rootOrder roots word x).imp_right
      (fun h => pow_eq_one_of_period_dvd h (dvd_mul_right _ _))
  exact rootOrZeroValues_mul _ (Or.inr inverseRoot) wordRoot

private theorem exists_gradeUnit_of_word
    {A K : Type} [Field K] {fields : List (A → K)}
    {sigma : ℕ} {grade : Fin fields.length → ℕ}
    (closed : ∀ word : List (Fin fields.length), ∃ target : Fin fields.length,
      grade target = (word.map grade).sum % sigma ∧ fields.get target = gradedProductTable fields word) :
    ∃ label : Fin fields.length, grade label = 0 ∧ fields.get label = 1 := by
  simpa [gradedProductTable] using closed []

/-- A finite graded product palette contains the literal conjugate of
a root-or-zero field at the opposite grade. -/
theorem exists_gradeConjugate_of_word
    {A K : Type} [Field K] {fields : List (A → K)}
    {sigma period : ℕ} {grade : Fin fields.length → ℕ}
    (closed : ∀ word : List (Fin fields.length), ∃ target : Fin fields.length,
      grade target = (word.map grade).sum % sigma ∧ fields.get target = gradedProductTable fields word)
    (embed : K →+* ℂ) (wide : 2 ≤ period) (divides : sigma ∣ period) (mark : Fin fields.length)
    (roots : ∀ x, fields.get mark x = 0 ∨ fields.get mark x ^ period = 1) :
    ∃ target : Fin fields.length, (grade target : ZMod sigma) = -(grade mark : ZMod sigma) ∧
      ∀ x, embed (fields.get target x) = star (embed (fields.get mark x)) := by
  obtain ⟨target,residue,table⟩ := closed (List.replicate (period - 1) mark)
  refine ⟨target,?_,?_⟩
  · rw [residue,ZMod.natCast_mod]
    simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_mul]
    change ((period - 1 : ℕ) : ZMod sigma) * (grade mark : ZMod sigma) = _
    rw [natCast_period_sub_one (by omega : 0 < period) divides,neg_one_mul]
  · intro x
    rw [table,gradedProductTable_apply,List.map_replicate,List.prod_replicate,map_pow]
    rcases roots x with zero | power
    · rw [zero,map_zero,zero_pow (by omega),star_zero]
    · symm
      apply finiteOrderPhase_conjugate_eq_power _ period (by omega)
      rw [← map_pow,power,map_one]

namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)

/-- A common even period of the actual framed field entries, also a
multiple of both framed grade orders. -/
theorem exists_commonFramedFieldPeriod :
    ∃ period : ℕ, 2 ≤ period ∧ Even period ∧ D.leftFramedOrder ∣ period ∧ D.rightFramedOrder ∣ period ∧
      (∀ mark : Fin D.presentation.leftFields.length, ∀ x,
        D.presentation.leftFields.get mark x = 0 ∨ D.presentation.leftFields.get mark x ^ period = 1) ∧
      (∀ mark : Fin D.presentation.rightFields.length, ∀ y,
        D.presentation.rightFields.get mark y = 0 ∨ D.presentation.rightFields.get mark y ^ period = 1) := by
  let left := D.leftRootOrder * D.leftPeriod
  let right := D.rightRootOrder * D.rightPeriod
  let period := 2 * (left * right)
  have live := Nat.mul_pos (Nat.mul_pos D.leftRootPositive D.leftPeriodPositive)
    (Nat.mul_pos D.rightRootPositive D.rightPeriodPositive)
  have wide : 2 ≤ period := by
    change 0 < left * right at live
    dsimp only [period]
    omega
  have leftDivides : left ∣ period := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have rightDivides : right ∣ period := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨period,wide,⟨left * right,by dsimp only [period]; omega⟩,?_,?_,?_,?_⟩
  · exact D.leftFramedDivides.trans (D.leftOriginalPeriod.trans ((dvd_mul_left _ _).trans leftDivides))
  · exact D.rightFramedDivides.trans (D.rightOriginalPeriod.trans ((dvd_mul_left _ _).trans rightDivides))
  · intro mark x
    have base := framedProductLabel_rootOrZero P.leftFields R.leftOrder R.leftPositive
      (fun m => ⟨R.left_grade m,R.leftGrade_lt m⟩) D.leftRootOrder D.leftRootPositive D.leftRootOrZero
      D.leftGauge D.leftPeriod D.leftFramedOrder D.leftGaugeOrder mark x
    exact base.imp_right (fun h => pow_eq_one_of_period_dvd h leftDivides)
  · intro mark y
    have base := framedProductLabel_rootOrZero P.rightFields R.rightOrder R.rightPositive
      (fun m => ⟨R.right_grade m,R.rightGrade_lt m⟩) D.rightRootOrder D.rightRootPositive D.rightRootOrZero
      D.rightGauge D.rightPeriod D.rightFramedOrder D.rightGaugeOrder mark y
    exact base.imp_right (fun h => pow_eq_one_of_period_dvd h rightDivides)

/-- Retain the original binary period, both grade orders and all
nonzero field periods in one even cyclic tagging period. -/
theorem exists_cyclicTagPeriod (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) :
    ∃ period : ℕ, 2 ≤ period ∧ Even period ∧ entryPeriod ∣ period ∧
      D.leftFramedOrder ∣ period ∧ D.rightFramedOrder ∣ period ∧
      (∀ x y, D.presentation.block x y ^ period = 1) ∧
      (∀ mark : Fin D.presentation.leftFields.length, ∀ x,
        D.presentation.leftFields.get mark x = 0 ∨ D.presentation.leftFields.get mark x ^ period = 1) ∧
      (∀ mark : Fin D.presentation.rightFields.length, ∀ y,
        D.presentation.rightFields.get mark y = 0 ∨ D.presentation.rightFields.get mark y ^ period = 1) := by
  obtain ⟨fields,wide,even,left,right,leftRoots,rightRoots⟩ := D.exists_commonFramedFieldPeriod
  have fieldDivides : fields ∣ fields * entryPeriod := dvd_mul_right _ _
  have entryDivides : entryPeriod ∣ fields * entryPeriod := dvd_mul_left _ _
  refine ⟨fields * entryPeriod,wide.trans (Nat.le_mul_of_pos_right _ positive),even.mul_right _,
    entryDivides,left.trans fieldDivides,right.trans fieldDivides,?_,?_,?_⟩
  · exact fun x y => pow_eq_one_of_period_dvd (periodic x y) entryDivides
  · exact fun mark x => (leftRoots mark x).imp_right (fun h => pow_eq_one_of_period_dvd h fieldDivides)
  · exact fun mark y => (rightRoots mark y).imp_right (fun h => pow_eq_one_of_period_dvd h fieldDivides)

/-- The left grade-zero unit comes from the empty word. -/
theorem exists_leftFramedUnit :
    ∃ label : Fin D.presentation.leftFields.length, D.residuePalette.left_grade label = 0 ∧
      D.presentation.leftFields.get label = 1 :=
  exists_gradeUnit_of_word D.exists_leftLabel_of_framedWord

/-- The right grade-zero unit comes from the empty word. -/
theorem exists_rightFramedUnit :
    ∃ label : Fin D.presentation.rightFields.length, D.residuePalette.right_grade label = 0 ∧
      D.presentation.rightFields.get label = 1 :=
  exists_gradeUnit_of_word D.exists_rightLabel_of_framedWord

/-- An actual left label reads the pointwise complex conjugate at the
negative framed grade. -/
theorem exists_leftFramedConjugate (mark : Fin D.presentation.leftFields.length) :
    ∃ label : Fin D.presentation.leftFields.length,
      (D.residuePalette.left_grade label : ZMod D.leftFramedOrder) =
        -(D.residuePalette.left_grade mark : ZMod D.leftFramedOrder) ∧
      ∀ x, P.field.complexEmbedding (D.presentation.leftFields.get label x) =
        star (P.field.complexEmbedding (D.presentation.leftFields.get mark x)) := by
  obtain ⟨_,wide,_,divides,_,roots,_⟩ := D.exists_commonFramedFieldPeriod
  exact exists_gradeConjugate_of_word D.exists_leftLabel_of_framedWord P.field.complexEmbedding
    wide divides mark (roots mark)

/-- An actual right label reads the pointwise complex conjugate at
the negative framed grade. -/
theorem exists_rightFramedConjugate (mark : Fin D.presentation.rightFields.length) :
    ∃ label : Fin D.presentation.rightFields.length,
      (D.residuePalette.right_grade label : ZMod D.rightFramedOrder) =
        -(D.residuePalette.right_grade mark : ZMod D.rightFramedOrder) ∧
      ∀ y, P.field.complexEmbedding (D.presentation.rightFields.get label y) =
        star (P.field.complexEmbedding (D.presentation.rightFields.get mark y)) := by
  obtain ⟨_,wide,_,_,divides,_,roots⟩ := D.exists_commonFramedFieldPeriod
  exact exists_gradeConjugate_of_word D.exists_rightLabel_of_framedWord P.field.complexEmbedding
    wide divides mark (roots mark)

end FramedProductData

end SymPlGH.TwoSorted
