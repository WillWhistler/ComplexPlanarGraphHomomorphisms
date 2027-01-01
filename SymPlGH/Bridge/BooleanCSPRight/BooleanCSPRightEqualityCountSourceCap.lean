module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCountStructuralCap
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# A polynomial source cap for every counted equality prefix

Well-formed rows retain their fixed-language labels and in-range
variable IDs. The scanner keeps the variable dimension and reduces
both right-row and total port counts. These facts bound every complete
state encoding by a fixed cubic polynomial of the original numeric
source bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev BooleanCSPRightEqualityCountSourceCap.R := RawInstance.complexityBitEncoding
open BooleanCSPRightEqualityCountSourceCap
abbrev N_booleanCSPRightEqualityCountSourceCap := natBitEncoding
abbrev BooleanCSPRightEqualityCountSourceCap.S := prodBitEncoding R N_booleanCSPRightEqualityCountSourceCap

private theorem row_scope_length_le_total
    (rows : List RawConstraint) (row : RawConstraint)
    (hrow : row ∈ rows) :
    row.scope.length ≤
      (rows.map fun item => item.scope.length).sum := by
  induction rows with
  | nil => simp at hrow
  | cons head tail ih =>
      simp only [List.mem_cons] at hrow
      simp only [List.map_cons, List.sum_cons]
      rcases hrow with rfl | htail
      · omega
      · have := ih htail
        omega

/-- The complete raw-state encoding is cubic in any common bound on
its variable, row, port and correction counts. The constant depends
only on the fixed finite right language. -/
theorem rightEqualityWellFormed_stateSize_le
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (count n : ℕ)
    (hvar : code.variableCount ≤ n)
    (hrows : code.constraints.length ≤ n)
    (hports : code.scopeEntryCount ≤ n)
    (hcount : count ≤ n) :
    S.size (code, count) ≤
      1000 * (L.signatureCount + 1) * (n + 1) ^ 3 := by
  let C := L.signatureCount + 1
  let B := 2 * C + 1 + 2 * (n * (n + 1) + 1)
  have hentry (row : RawConstraint) (hrow : row ∈ code.constraints) :
      RawConstraint.bitEncoding.size row ≤ B := by
    have hlocal := hwell.constraintWellFormed row hrow
    have hlabel : natBitEncoding.size row.label ≤ C := by
      have hsize := natSize_le_self row.label
      have hlt := hlocal.label_lt
      rw [natBitEncoding_size_eq_natSize]
      dsimp [C]
      omega
    have hscopeLength : row.scope.length ≤ n := by
      have hpart := row_scope_length_le_total
        code.constraints row hrow
      unfold RawInstance.scopeEntryCount at hports
      omega
    have hcell : ∀ value ∈ row.scope,
        natBitEncoding.size value ≤ n := by
      intro value hvalue
      have hlt := hlocal.variables_lt value hvalue
      have hsize := natSize_le_self value
      rw [natBitEncoding_size_eq_natSize]
      omega
    have hword := listBitEncoding_size_le natBitEncoding
      row.scope n hcell
    have hword' : (listBitEncoding natBitEncoding).size
        row.scope ≤ 2 * (n * (n + 1) + 1) := by
      calc
        _ ≤ 2 * (row.scope.length * (n + 1) + 1) := hword
        _ ≤ 2 * (n * (n + 1) + 1) := by gcongr
    rw [RawConstraint.bitEncoding_size]
    dsimp [B]
    change (Computability.encodeNat row.label).length ≤ C at hlabel
    omega
  have hlist := listBitEncoding_size_le
    RawConstraint.bitEncoding code.constraints B hentry
  have hcountSize : natBitEncoding.size count ≤ n := by
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self count
    omega
  have hraw : R.size code ≤
      2 * (2 * (n + 1)) + 1 +
        2 * (n * (B + 1) + 1) := by
    rw [RawInstance.complexityBitEncoding_size,
      unaryNatBitEncoding_size]
    nlinarith
  simp only [S, prodBitEncoding_size]
  let t := n + 1
  have hC : 1 ≤ C := by dsimp [C]; omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hnt : n ≤ t := by dsimp [t]; omega
  have hnt3 : n * (n * t) ≤ t ^ 3 := by
    calc
      _ ≤ t * (t * t) := by gcongr
      _ = t ^ 3 := by ring
  have hraw' : R.size code ≤
      4 * t ^ 3 + 4 * C * t + 12 * t + 3 := by
    dsimp [B, t] at hraw hnt3 ⊢
    nlinarith [hnt3, Nat.mul_le_mul_right C hnt]
  have ht3 : t ≤ t ^ 3 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right ht (show 1 ≤ 3 by omega))
  have hCpow : t ^ 3 ≤ C * t ^ 3 := by
    nlinarith [hC]
  have hCt : C * t ≤ C * t ^ 3 :=
    Nat.mul_le_mul_left C ht3
  have hone : 1 ≤ C * t ^ 3 := by
    nlinarith [hCpow, Nat.one_le_pow 3 t ht]
  change 2 * R.size code + 1 + natBitEncoding.size count ≤
    1000 * C * t ^ 3
  nlinarith [hraw', hcountSize, hnt, ht3, hCpow, hCt, hone]

/-- The source's own complete byte length supplies a cubic unary cap.
The coefficient depends only on the fixed finite right language. -/
def rightEqualitySourceCap
    {K : Type} (L : WeightedLanguage K 2)
    (code : RawInstance) : ℕ :=
  1000 * (L.signatureCount + 1) *
    (R.size code + 1) ^ 3

/-- Every actual prefix of the source-length equality clock fits the
source-paid cubic cap. No cap hypothesis remains at this interface. -/
theorem rightEqualitySourceCap_fits
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    RightEqualityCountPrefixFits data.label.val
      (rightEqualitySourceCap L code) code := by
  intro consumed remaining hsplit
  let final := rightEqualityCountTrace data.label.val (code, 0)
    consumed
  obtain ⟨hvar, hrows, hports, hcount⟩ :=
    rightEqualityCountTrace_structural data.label.val (code, 0)
      consumed
  obtain ⟨hfinal, _⟩ := rightEqualityCountTrace_value L data
    code hwell consumed
  have hmarkers : consumed.length ≤ code.constraints.length := by
    have hlength := congrArg List.length hsplit
    simp only [List.length_replicate,
      List.length_append] at hlength
    omega
  have hsourceVar := code.variableCount_le_complexityBitEncoding_size
  have hsourceRows := code.constraints_length_le_complexityBitEncoding_size
  have hsourcePorts :=
    code.scopeEntryCount_le_complexityBitEncoding_size
  change code.variableCount ≤ R.size code at hsourceVar
  change code.constraints.length ≤ R.size code at hsourceRows
  change code.scopeEntryCount ≤ R.size code at hsourcePorts
  change final.1.variableCount = code.variableCount at hvar
  change final.1.constraints.length ≤ code.constraints.length at hrows
  change final.1.scopeEntryCount ≤ code.scopeEntryCount at hports
  have hcount' : final.2 ≤ consumed.length := by
    simpa [final] using hcount
  apply rightEqualityWellFormed_stateSize_le L final.1 hfinal final.2
    (R.size code)
  · rw [hvar]
    exact hsourceVar
  · exact hrows.trans hsourceRows
  · exact hports.trans hsourcePorts
  · omega

/-- Print the source's complete cubic prefix cap in unary, using
physical multiplication of input-paid unary words. -/
noncomputable def rightEqualitySourceCapProgram
    {K : Type} (L : WeightedLanguage K 2) :
    Program RawInstance ℕ R unaryNatBitEncoding := by
  let size := physicalEncodingSizeUnary R
  let one := constant R unaryNatBitEncoding 1
  let sizeOne := addUnary.comp (size.fanout one)
  let squared := mulUnary.comp (sizeOne.fanout sizeOne)
  let cubed := mulUnary.comp (squared.fanout sizeOne)
  let coefficient := constant R unaryNatBitEncoding
    (1000 * (L.signatureCount + 1))
  exact (mulUnary.comp (coefficient.fanout cubed)).transport
    (rightEqualitySourceCap L) (by
      intro code
      simp [rightEqualitySourceCap, size, one, sizeOne,
        squared, cubed, coefficient]
      ring)

/-- The source cap program computes the source cap. -/
@[simp] theorem rightEqualitySourceCapProgram_run
    {K : Type} (L : WeightedLanguage K 2)
    (code : RawInstance) :
    (rightEqualitySourceCapProgram L).run code =
      rightEqualitySourceCap L code := rfl

/-- The complete numeric equality deletion is one source-paid
standard-TM2 program, with no external cap word. -/
noncomputable def rightEqualitySourceCountProgram
    {K : Type} [CommSemiring K] (L : WeightedLanguage K 2)
    (data : RightEqualityLiteralData L) :
    Program RawInstance (RawInstance × ℕ) R
      (prodBitEncoding R natBitEncoding) := by
  let countZero := constant R natBitEncoding 0
  let initial := (Program.identity R).fanout countZero
  let cappedInitial := (rightEqualitySourceCapProgram L).fanout initial
  let markers := rightEqualityRawMarkersProgram
  exact (rightEqualityCappedCountFoldProgram data.label.val).comp
    (cappedInitial.fanout markers)

/-- On a checked source, the paid program is literally the complete
ordinary counted scan. -/
theorem rightEqualitySourceCountProgram_exact
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (rightEqualitySourceCountProgram L data).run code =
      rightEqualityCountTrace data.label.val (code, 0)
        (List.replicate code.constraints.length ()) := by
  change (rightEqualityCappedCountFoldProgram data.label.val).run
    (((rightEqualitySourceCapProgram L).run code, (code, 0)),
      rightEqualityRawMarkersProgram.run code) = _
  rw [rightEqualitySourceCapProgram_run,
    rightEqualityRawMarkersProgram_run]
  exact rightEqualityCappedCountFoldProgram_exact
    data.label.val (rightEqualitySourceCap L code) code
      (rightEqualitySourceCap_fits L data code hwell)

/-- The paid final code contains no temporary equality row. -/
theorem rightEqualitySourceCountProgram_complete
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    let final := (rightEqualitySourceCountProgram L data).run code
    rightEqualityFirstRawIndex data.label.val final.1 =
      final.1.constraints.length := by
  rw [rightEqualitySourceCountProgram_exact L data code hwell]
  exact rightEqualityCountTrace_sourceComplete data.label.val code

/-- Its partition value differs from the original by the exact
power of two printed in the second output field. -/
theorem rightEqualitySourceCountProgram_value
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    let final := (rightEqualitySourceCountProgram L data).run code
    ∃ hfinal : final.1.WellFormed L.toIndexedArityFamily,
      (final.1.denoteWeighted L hfinal).partitionFunction =
        (2 : K) ^ final.2 *
          (code.denoteWeighted L hwell).partitionFunction := by
  rw [rightEqualitySourceCountProgram_exact L data code hwell]
  exact rightEqualityCountTrace_value L data code hwell
    (List.replicate code.constraints.length ())

end SymPlGH.Bridge
