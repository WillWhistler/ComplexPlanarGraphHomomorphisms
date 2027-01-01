module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedWholeBudget
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound

/-!
# Unary source-paid cap for the unrestricted repeated-scope word

The complete public CSP encoding pays for every prefix of the actual
physical word. The fixed coefficient depends on palette resources and
the signature encoding, while the exponent is a universal constant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The degree-72 cap coefficient. Degree 72 is the proved degree-18
word cap composed with the degree-four repeated generator bound. -/
noncomputable def FixedActualCSPRoutingResources.repeatedSourceCapCoefficient
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2 * (2001 *
      (((2 * paletteSignatureEncodedBound palette
          signatureEncoding + 5) * 1001 + 1) ^ 3)) + 3) *
    (R.repeatedGeneratorCoefficient + 7) ^ 18

/-- The word prefix cap, with a canonical identity and the common
quartic generator bound, is bounded by a fixed source-size monomial. -/
theorem FixedActualCSPRoutingResources.repeatedPrefixCap_le_sourceMonomial
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PublicRepeatedInstanceInput L) :
    actualPaletteWordPrefixCap palette signatureEncoding
        source.val.variableCount (4 * source.val.variableCount)
        (R.repeatedGeneratorCoefficient *
          ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4)
        source.val.constraints.length ≤
      R.repeatedSourceCapCoefficient signatureEncoding *
        ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 72 := by
  let s := (publicRepeatedInstanceInputBitEncoding L).size source
  let fourth := (s + 1) ^ 4
  let C := R.repeatedGeneratorCoefficient
  let A := 2 * (2001 *
      (((2 * paletteSignatureEncodedBound palette
          signatureEncoding + 5) * 1001 + 1) ^ 3)) + 3
  have hs : s = RawInstance.complexityBitEncoding.size source.val := rfl
  have hn : source.val.variableCount ≤ s := by
    exact publicRepeated_global_width_le_source_size source
  have hm : source.val.constraints.length ≤ s := by
    rw [hs]
    exact source.val.constraints_length_le_complexityBitEncoding_size
  have hfourthOne : 1 ≤ fourth := by
    dsimp [fourth]
    exact Nat.one_le_pow 4 _ (by omega)
  have hsizeFourth : s ≤ fourth := by
    have hlinear : s + 1 ≤ fourth := by
      dsimp [fourth]
      simpa only [pow_one] using Nat.pow_le_pow_right
        (by omega : 1 ≤ s + 1) (by omega : 1 ≤ 4)
    omega
  have hnFourth : source.val.variableCount ≤ fourth :=
    hn.trans hsizeFourth
  have hmFourth : source.val.constraints.length ≤ fourth :=
    hm.trans hsizeFourth
  have hsmall : source.val.variableCount +
      4 * source.val.variableCount +
      source.val.constraints.length + 1 ≤ 7 * fourth := by omega
  have hbase : source.val.variableCount +
      4 * source.val.variableCount +
      C * fourth +
      source.val.constraints.length + 1 ≤
        (C + 7) * fourth := by
    calc
      _ = (source.val.variableCount +
          4 * source.val.variableCount +
          source.val.constraints.length + 1) +
          C * fourth := by omega
      _ ≤ 7 * fourth + C * fourth :=
        Nat.add_le_add_right hsmall _
      _ = (C + 7) * fourth := by ring
  have hcap := actualPaletteWordPrefixCap_le_monomial
    palette signatureEncoding source.val.variableCount
    (4 * source.val.variableCount)
    (C * fourth) source.val.constraints.length
  change actualPaletteWordPrefixCap palette signatureEncoding
      source.val.variableCount (4 * source.val.variableCount)
      (C * fourth) source.val.constraints.length ≤
    A * (source.val.variableCount +
      4 * source.val.variableCount + C * fourth +
      source.val.constraints.length + 1) ^ 18 at hcap
  change _ ≤ A * (C + 7) ^ 18 * (s + 1) ^ 72
  calc
    _ ≤ A * (source.val.variableCount +
        4 * source.val.variableCount + C * fourth +
        source.val.constraints.length + 1) ^ 18 := hcap
    _ ≤ A * ((C + 7) * fourth) ^ 18 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase 18)
    _ = A * (C + 7) ^ 18 * (s + 1) ^ 72 := by
      dsimp [fourth]
      rw [mul_pow, ← pow_mul]
      ring

/-- A standard TM2 computes the unary cap from the public instance
encoding alone. -/
noncomputable def FixedActualCSPRoutingResources.repeatedSourceCapProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PublicRepeatedInstanceInput L) ℕ
      (publicRepeatedInstanceInputBitEncoding L)
      unaryNatBitEncoding :=
  physicalMonomialBudget (publicRepeatedInstanceInputBitEncoding L)
    (R.repeatedSourceCapCoefficient signatureEncoding) 72

/-- The source cap program computes the repeated source cap. -/
@[simp] theorem FixedActualCSPRoutingResources.repeatedSourceCapProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.repeatedSourceCapProgram signatureEncoding).run source =
      R.repeatedSourceCapCoefficient signatureEncoding *
        ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 72 := by
  simp [FixedActualCSPRoutingResources.repeatedSourceCapProgram]

/-- The repeated prefix cap is at most the program bound. -/
theorem FixedActualCSPRoutingResources.repeatedPrefixCap_le_program
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PublicRepeatedInstanceInput L) :
    actualPaletteWordPrefixCap palette signatureEncoding
        source.val.variableCount (4 * source.val.variableCount)
        (R.repeatedGeneratorCoefficient *
          ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4)
        source.val.constraints.length ≤
      (R.repeatedSourceCapProgram signatureEncoding).run source := by
  rw [R.repeatedSourceCapProgram_run]
  exact R.repeatedPrefixCap_le_sourceMonomial signatureEncoding source

end SymPlGH.Bridge
