module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSourceTrace
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedStructuralSize
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# The source-paid cap for the complete physical equality scan

The state retains the original scope encoding, a complete numbered
rotation code, and the number of distinct fusions. Each genuine prefix
has the same variable count, at most the original rows and edges, and
one occurrence per edge on each shore. These bounds control the full
state word before the generic capped fold is applied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev R_booleanCSPRightEqualityPhysicalSourceCap := RawInstance.complexityBitEncoding
abbrev N_booleanCSPRightEqualityPhysicalSourceCap := natBitEncoding
abbrev C_booleanCSPRightEqualityPhysicalSourceCap := numericCodeBitEncoding
abbrev I_booleanCSPRightEqualityPhysicalSourceCap := prodBitEncoding R_booleanCSPRightEqualityPhysicalSourceCap C_booleanCSPRightEqualityPhysicalSourceCap

/-- The exact encoding of a physical equality-fold state. -/
abbrev rightEqualityPhysicalFoldStateBitEncoding : BitEncoding ((RawInstance × NumericCode) × ℕ) :=
  prodBitEncoding I_booleanCSPRightEqualityPhysicalSourceCap N_booleanCSPRightEqualityPhysicalSourceCap

/-- The cubic unary cap is paid by the complete input word, with a
constant depending only on the fixed signature count. -/
def rightEqualityPhysicalSourceCap {K : Type} (L : WeightedLanguage K 2)
    (source : RawInstance × NumericCode) : ℕ :=
  10000 * (L.signatureCount + 1) * (I_booleanCSPRightEqualityPhysicalSourceCap.size source + 1) ^ 3

/-- Print the cap using two unary multiplications and the fixed
coefficient. The machine works for every numeric input. -/
noncomputable def rightEqualityPhysicalSourceCapProgram {K : Type} (L : WeightedLanguage K 2) :
    Program (RawInstance × NumericCode) ℕ I_booleanCSPRightEqualityPhysicalSourceCap unaryNatBitEncoding := by
  let size := physicalEncodingSizeUnary I_booleanCSPRightEqualityPhysicalSourceCap
  let one := constant I_booleanCSPRightEqualityPhysicalSourceCap unaryNatBitEncoding 1
  let sizeOne := addUnary.comp (size.fanout one)
  let squared := mulUnary.comp (sizeOne.fanout sizeOne)
  let cubed := mulUnary.comp (squared.fanout sizeOne)
  let coefficient := constant I_booleanCSPRightEqualityPhysicalSourceCap unaryNatBitEncoding (10000 * (L.signatureCount + 1))
  exact (mulUnary.comp (coefficient.fanout cubed)).transport
    (rightEqualityPhysicalSourceCap L) (by
      intro source
      simp [rightEqualityPhysicalSourceCap, size, one, sizeOne, squared, cubed, coefficient]
      ring)

/-- The source cap program computes the capped source. -/
@[simp] theorem rightEqualityPhysicalSourceCapProgram_run {K : Type} (L : WeightedLanguage K 2)
    (source : RawInstance × NumericCode) :
    (rightEqualityPhysicalSourceCapProgram L).run source = rightEqualityPhysicalSourceCap L source := rfl

/-- Every genuine prefix fits the cap on the exact folded state,
including both its full physical code and its numeric CSP. -/
theorem rightEqualityPhysicalSourceCap_fits
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L) (plane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L)
    (consumed remaining : List Unit)
    (split : List.replicate input.val.1.constraints.length () = consumed ++ remaining) :
    let final := rightEqualityPhysicalTrace P L data plane (input, 0) consumed
    rightEqualityPhysicalFoldStateBitEncoding.size ((final.1.val.1, final.1.val.2.toNumeric), final.2) ≤
      rightEqualityPhysicalSourceCap L (input.val.1, input.val.2.toNumeric) := by
  let final := rightEqualityPhysicalTrace P L data plane (input, 0) consumed
  let n := I_booleanCSPRightEqualityPhysicalSourceCap.size (input.val.1, input.val.2.toNumeric)
  have initialSize : R_booleanCSPRightEqualityPhysicalSourceCap.size input.val.1 ≤ n := by
    simp only [n, prodBitEncoding_size]
    omega
  have initialVariables : input.val.1.variableCount ≤ n :=
    input.val.1.variableCount_le_complexityBitEncoding_size.trans initialSize
  have initialRows : input.val.1.constraints.length ≤ n :=
    input.val.1.constraints_length_le_complexityBitEncoding_size.trans initialSize
  have initialPorts : input.val.1.scopeEntryCount ≤ n :=
    input.val.1.scopeEntryCount_le_complexityBitEncoding_size.trans initialSize
  have prefixLength : consumed.length ≤ input.val.1.constraints.length := by
    have length := congrArg List.length split
    simp only [List.length_replicate, List.length_append] at length
    omega
  have trace : (final.1.val.1, final.2) = rightEqualityCountTrace data.label.val (input.val.1, 0) consumed :=
    rightEqualityPhysicalTrace_numeric P L data plane (input, 0) consumed
  have structural := rightEqualityCountTrace_structural data.label.val (input.val.1, 0) consumed
  change (rightEqualityCountTrace data.label.val (input.val.1, 0) consumed).1.variableCount = _ ∧ _ at structural
  rw [← trace] at structural
  have variableBound : final.1.val.1.variableCount ≤ n := structural.1.trans_le initialVariables
  have rows : final.1.val.1.constraints.length ≤ n := structural.2.1.trans initialRows
  have ports : final.1.val.1.scopeEntryCount ≤ n := structural.2.2.1.trans initialPorts
  have count : final.2 ≤ n := by
    have this := structural.2.2.2
    change final.2 ≤ 0 + consumed.length at this
    omega
  have rawSize := rightEqualityWellFormed_stateSize_le L final.1.val.1
    final.1.property.wellFormed final.2 n variableBound rows ports count
  have incidence := final.1.incidence_counts P L
  have rowCounts := final.1.rowCounts P L
  have edges : final.1.val.2.edgeCount ≤ 2 * n := by
    rw [← final.1.scopeEntryCount_eq_edgeCount P L]
    omega
  have rowTotal : final.1.val.2.left.length + final.1.val.2.right.length ≤ 2 * n := by
    rw [rowCounts.1, rowCounts.2]
    omega
  have leftLabels (row : Row final.1.val.2.edgeCount) (member : row ∈ final.1.val.2.left) :
      row.label ≤ 2 * n := by simp [final.1.leftLabels_zero P L row member]
  have rightLabels (row : Row final.1.val.2.edgeCount) (member : row ∈ final.1.val.2.right) :
      row.label ≤ 2 * n := by simp [final.1.rightLabels_zero P L row member]
  have physicalSize := caiFuNumericCode_size_le_structuralCube final.1.val.2 (2 * n)
    incidence.1 incidence.2 edges rowTotal leftLabels rightLabels
  have physicalBound : C_booleanCSPRightEqualityPhysicalSourceCap.size final.1.val.2.toNumeric ≤ 2048 * (n + 1) ^ 3 := by
    calc
      _ ≤ 256 * (2 * n + 1) ^ 3 := physicalSize
      _ ≤ 256 * (2 * (n + 1)) ^ 3 := by gcongr; omega
      _ = _ := by ring
  have fullSize : rightEqualityPhysicalFoldStateBitEncoding.size ((final.1.val.1, final.1.val.2.toNumeric), final.2) ≤
      2 * (prodBitEncoding R_booleanCSPRightEqualityPhysicalSourceCap N_booleanCSPRightEqualityPhysicalSourceCap).size (final.1.val.1, final.2) + 2 * C_booleanCSPRightEqualityPhysicalSourceCap.size final.1.val.2.toNumeric + 1 := by
    simp only [rightEqualityPhysicalFoldStateBitEncoding, I_booleanCSPRightEqualityPhysicalSourceCap, prodBitEncoding_size]
    omega
  change _ ≤ 10000 * (L.signatureCount + 1) * (n + 1) ^ 3
  refine fullSize.trans ?_
  have coefficient : (n + 1) ^ 3 ≤ (L.signatureCount + 1) * (n + 1) ^ 3 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((n + 1) ^ 3) (show 1 ≤ L.signatureCount + 1 by omega)
  have positive : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [rawSize, physicalBound, coefficient, positive]

end SymPlGH.Bridge
