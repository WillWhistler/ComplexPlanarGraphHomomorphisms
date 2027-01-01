module

public import SymPlGH.Statement.CoordinateHeight
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# Fixed-field response size for finite weighted CSP languages

Every local value belongs to a fixed finite alphabet. Coordinate-height
bounds for products and sums therefore give a source-only linear bound
on each exact CSP answer word, including isolated variables and zero
entries. The bound is independent of any particular value change.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge

variable {d : ℕ}


/-- The finite table-value alphabet of a fixed CSP language. -/
noncomputable def WeightedLanguage.fieldValues
    {K : Type*} (L : WeightedLanguage K d) : Finset K := by
  classical
  exact Finset.univ.image
    (fun row : Σ label : Fin L.signatureCount,
      Fin (L.arity label) → Fin d =>
        L.signature row.1 row.2)

/-- The local value seen at any checked occurrence belongs to the
fixed table-value alphabet. -/
theorem CSP.RawInstance.localValue_mem_fieldValues
    {K : Type*} (L : WeightedLanguage K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d)
    (c : Fin code.constraints.length) :
    (code.denoteWeighted L hwell).signature c
      ((code.denoteWeighted L hwell).localAssignment assignment c) ∈
        L.fieldValues := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨⟨code.labelAt hwell c,
    (code.denoteWeighted L hwell).localAssignment assignment c⟩,
    Finset.mem_univ _, rfl⟩

/-- The ordered factor list for one checked assignment. -/
def CSP.RawInstance.assignmentWeights
    {K : Type*} (L : WeightedLanguage K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) : List K :=
  List.ofFn fun c : Fin code.constraints.length =>
    (code.denoteWeighted L hwell).signature c
      ((code.denoteWeighted L hwell).localAssignment assignment c)

/-- The assignment weights have one entry per constraint. -/
theorem CSP.RawInstance.assignmentWeights_length
    {K : Type*} (L : WeightedLanguage K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) :
    (code.assignmentWeights L hwell assignment).length =
      code.constraints.length := by
  simp [CSP.RawInstance.assignmentWeights]

/-- Every assignment weight is a table entry. -/
theorem CSP.RawInstance.assignmentWeights_mem
    {K : Type*} (L : WeightedLanguage K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d)
    {value : K}
    (hvalue : value ∈ code.assignmentWeights L hwell assignment) :
    value ∈ L.fieldValues := by
  obtain ⟨c, _, rfl⟩ := List.mem_ofFn.mp hvalue
  exact code.localValue_mem_fieldValues L hwell assignment c

/-- The assignment weight is the product of the assignment weights. -/
theorem CSP.RawInstance.assignmentWeight_eq_assignmentWeights_prod
    {K : Type*} [CommMonoid K]
    (L : WeightedLanguage K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) :
    (code.denoteWeighted L hwell).assignmentWeight assignment =
      (code.assignmentWeights L hwell assignment).prod := by
  simp [CSP.WeightedInstance.assignmentWeight,
    CSP.RawInstance.assignmentWeights, List.prod_ofFn]
  rfl

/-- Every coordinate of a checked finite-language CSP value has one
shared denominator and a fixed-base numerator bound. -/
theorem CSP.RawInstance.coordinateBound_partitionFunction
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues L.fieldValues)) ^
        (code.constraints.length + 1))
      (d ^ code.variableCount *
        (commonNumeratorBound (P.heightValues L.fieldValues) *
          (P.dimension * commonNumeratorBound
            (P.heightValues L.fieldValues)) ^
              code.constraints.length))
      (code.denoteWeighted L hwell).partitionFunction := by
  classical
  let weights := L.fieldValues
  let values := P.heightValues weights
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let m := code.constraints.length
  have hproduct (assignment : Fin code.variableCount → Fin d) :
      P.CoordinateBound (D ^ (m + 1))
        (B * (P.dimension * B) ^ m)
        ((code.denoteWeighted L hwell).assignmentWeight assignment) := by
    have h := P.coordinateBound_listProd weights
      (code.assignmentWeights L hwell assignment)
      (fun value hvalue =>
        code.assignmentWeights_mem L hwell assignment hvalue)
    rw [code.assignmentWeight_eq_assignmentWeights_prod
      L hwell assignment]
    simpa only [code.assignmentWeights_length] using h
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin code.variableCount → Fin d))
    (fun assignment =>
      (code.denoteWeighted L hwell).assignmentWeight assignment)
    (D ^ (m + 1)) (B * (P.dimension * B) ^ m)
    (pow_pos (commonDenominator_pos values) _)
    (by intro assignment _; exact hproduct assignment)
  have hpartition :
      (code.denoteWeighted L hwell).partitionFunction =
        ∑ assignment : Fin code.variableCount → Fin d,
          (code.denoteWeighted L hwell).assignmentWeight assignment := by
    unfold CSP.WeightedInstance.partitionFunction
    rfl
  rw [hpartition]
  simpa [weights, values, D, B, m, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] using hsum

/-- A fixed base dominating every coordinate-height step for one
finite CSP language over the presentation. -/
noncomputable def WeightedLanguage.heightBase
    (P : Presentation d)
    (L : WeightedLanguage P.K d) : ℕ :=
  let values := P.heightValues L.fieldValues
  let B := commonNumeratorBound values
  max 1 (max (commonDenominator values) (max B (P.dimension * B)))

/-- The common denominator of the language's field values is at most the height base. -/
theorem WeightedLanguage.heightBase_denominator_le
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    commonDenominator (P.heightValues L.fieldValues) ≤
      L.heightBase P := by
  unfold WeightedLanguage.heightBase
  exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

/-- The common numerator bound of the language's field values is at most the height base. -/
theorem WeightedLanguage.heightBase_numerator_le
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    commonNumeratorBound (P.heightValues L.fieldValues) ≤
      L.heightBase P := by
  unfold WeightedLanguage.heightBase
  exact (Nat.le_max_left _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- The dimension times the common numerator bound is at most the height base. -/
theorem WeightedLanguage.heightBase_step_le
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    P.dimension * commonNumeratorBound
      (P.heightValues L.fieldValues) ≤
      L.heightBase P := by
  unfold WeightedLanguage.heightBase
  exact (Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- Coordinate height of a checked CSP answer is bounded by a fixed
base raised to the constraint count, times the number of assignments. -/
theorem CSP.RawInstance.partition_coordinate_height_le
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (i : Fin P.dimension) :
    ratHeight
      (P.coordinates
        (code.denoteWeighted L hwell).partitionFunction i) ≤
      (d ^ code.variableCount + 1) *
        (L.heightBase P) ^ (code.constraints.length + 1) := by
  let values := P.heightValues L.fieldValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := L.heightBase P
  let m := code.constraints.length
  have hb := code.coordinateBound_partitionFunction P L hwell
  obtain ⟨numerator, hcoord, hnum⟩ := hb.coordinates i
  have hB : B ≤ C := L.heightBase_numerator_le P
  have hstep : P.dimension * B ≤ C := L.heightBase_step_le P
  have hD : D ≤ C := L.heightBase_denominator_le P
  have hprod : B * (P.dimension * B) ^ m ≤ C ^ (m + 1) := by
    calc
      B * (P.dimension * B) ^ m ≤ C * C ^ m :=
        Nat.mul_le_mul hB (Nat.pow_le_pow_left hstep _)
      _ = C ^ (m + 1) := by rw [pow_succ]; ring
  have hfirst :
      d ^ code.variableCount * (B * (P.dimension * B) ^ m) ≤
        (d ^ code.variableCount + 1) * C ^ (m + 1) := by
    calc
      d ^ code.variableCount * (B * (P.dimension * B) ^ m) ≤
          d ^ code.variableCount * C ^ (m + 1) :=
        Nat.mul_le_mul_left _ hprod
      _ ≤ (d ^ code.variableCount + 1) * C ^ (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hsecond : D ^ (m + 1) ≤
      (d ^ code.variableCount + 1) * C ^ (m + 1) := by
    calc
      D ^ (m + 1) ≤ C ^ (m + 1) := Nat.pow_le_pow_left hD _
      _ ≤ (d ^ code.variableCount + 1) * C ^ (m + 1) :=
        le_mul_of_one_le_left' (Nat.succ_le_succ (Nat.zero_le _))
  rw [hcoord]
  exact (ratHeight_divInt_le numerator (D ^ (m + 1))
    hb.denominator_pos).trans
    (max_le (hnum.trans hfirst) hsecond)

/-- The exact output word grows linearly with the variable count and
constraint count for a fixed finite weighted language. -/
theorem CSP.RawInstance.encodeValue_partition_length_le_counts
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (encodeValue P
      (code.denoteWeighted L hwell).partitionFunction).length ≤
      2 + P.dimension *
        (5 + 2 * (code.variableCount * Nat.size d +
          (code.constraints.length + 1) *
            Nat.size (L.heightBase P) + 3)) := by
  let C := L.heightBase P
  let m := code.constraints.length
  let H := (d ^ code.variableCount + 1) * C ^ (m + 1)
  have hcoordinates : ∀ i : Fin P.dimension,
      ratHeight
        (P.coordinates
          (code.denoteWeighted L hwell).partitionFunction i) ≤ H :=
    fun i => code.partition_coordinate_height_le P L hwell i
  have hvalue := P.encodeValue_length_le_of_coordinateHeight
    (code.denoteWeighted L hwell).partitionFunction H hcoordinates
  have hmul := natBitEncoding_size_mul_le
    (d ^ code.variableCount + 1) (C ^ (m + 1))
  have hsucc := natBitEncoding_size_succ_le (d ^ code.variableCount)
  simp only [natBitEncoding_size_eq_natSize] at hmul hsucc
  have hpowD := natSize_pow_le d code.variableCount
  have hpowC := natSize_pow_le C (m + 1)
  have hsize : Nat.size H ≤
      code.variableCount * Nat.size d +
        (m + 1) * Nat.size C + 3 := by
    dsimp only [H]
    omega
  have hfactor :
      5 + 2 * Nat.size H ≤
        5 + 2 * (code.variableCount * Nat.size d +
          (m + 1) * Nat.size C + 3) := by omega
  exact hvalue.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension hfactor) 2)

/-- Fixed overhead and slope for the public exact-value answer word. -/
noncomputable def WeightedLanguage.answerLengthConstant
    (P : Presentation d) (L : WeightedLanguage P.K d) : ℕ :=
  3 * (2 + P.dimension *
    (5 + 2 * (Nat.size (L.heightBase P) + 3)))

/-- The slope of the answer length bound of a weighted language. -/
noncomputable def WeightedLanguage.answerLengthSlope
    (P : Presentation d) (L : WeightedLanguage P.K d) : ℕ :=
  6 * P.dimension * (Nat.size d + Nat.size (L.heightBase P))

/-- The public field-value response is affine in the checked input
bit length, including any isolated variables. -/
theorem CSP.RawInstance.valueBitEncoding_partition_size_le
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (valueBitEncoding P).size
        (code.denoteWeighted L hwell).partitionFunction ≤
      L.answerLengthConstant P +
        L.answerLengthSlope P *
          CSP.RawInstance.complexityBitEncoding.size code := by
  let n := CSP.RawInstance.complexityBitEncoding.size code
  let C := L.heightBase P
  have hv := code.variableCount_le_complexityBitEncoding_size
  have hm := code.constraints_length_le_complexityBitEncoding_size
  have hword := code.encodeValue_partition_length_le_counts P L hwell
  have hinside :
      code.variableCount * Nat.size d +
        (code.constraints.length + 1) * Nat.size C + 3 ≤
      n * (Nat.size d + Nat.size C) + Nat.size C + 3 := by
    have hvD := Nat.mul_le_mul_right (Nat.size d) hv
    have hmC := Nat.mul_le_mul_right (Nat.size C)
      (Nat.add_le_add_right hm 1)
    calc
      code.variableCount * Nat.size d +
          (code.constraints.length + 1) * Nat.size C + 3 ≤
        n * Nat.size d + (n + 1) * Nat.size C + 3 := by
          dsimp only [n]
          omega
      _ = n * (Nat.size d + Nat.size C) + Nat.size C + 3 := by
        ring
  have hlength :
      (encodeValue P
        (code.denoteWeighted L hwell).partitionFunction).length ≤
      2 + P.dimension *
        (5 + 2 *
          (n * (Nat.size d + Nat.size C) + Nat.size C + 3)) := by
    exact hword.trans
      (Nat.add_le_add_left
        (Nat.mul_le_mul_left P.dimension
          (Nat.add_le_add_left
            (Nat.mul_le_mul_left 2 hinside) 5)) 2)
  rw [valueBitEncoding, bitizedEncoding_size]
  calc
    3 * (encodeValue P
        (code.denoteWeighted L hwell).partitionFunction).length ≤
      3 * (2 + P.dimension *
        (5 + 2 *
          (n * (Nat.size d + Nat.size C) + Nat.size C + 3))) :=
      Nat.mul_le_mul_left 3 hlength
    _ = L.answerLengthConstant P +
        L.answerLengthSlope P * n := by
      unfold WeightedLanguage.answerLengthConstant
        WeightedLanguage.answerLengthSlope
      ring

/-- One constant absorbs the per-query framing and the affine slope
of the exact CSP answer encoding. -/
noncomputable def WeightedLanguage.responseFactor
    (P : Presentation d) (L : WeightedLanguage P.K d) : ℕ :=
  L.answerLengthConstant P + L.answerLengthSlope P + 1

end SymPlGH.Problem
