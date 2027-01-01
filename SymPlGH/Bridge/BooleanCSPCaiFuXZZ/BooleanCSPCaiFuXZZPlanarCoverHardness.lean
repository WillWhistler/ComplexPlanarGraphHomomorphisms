module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandFiniteQuery
public import SymPlGH.Problem.Counting.CountingPositiveOneInThreeSignedNandBridge
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Unconditional planar public vertex-cover hard source

The checked accepting-path source goes through its paid positive-one-in-three
formula compiler, then the paid signed-NAND leaf interpolation. The output
queries are literal public planar graph words and their answers count vertex
covers, with isolated vertices retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.PositiveOneInThreeSignedNandBridge

noncomputable abbrev SignedBits :=
  MixedCode.encoding.restrict (MixedCode.PlanarValid 1 1)

theorem xzz_signed_nand_compiled_natural_value
    (formula : SymPlGH.Problem.PositiveOneInThreeCNF) :
    xzzSignedNandNaturalValue (queryProgram.run formula) =
      formula.count := by
  have hsource : queryProgram.run formula =
      xzzSignedNandFormulaSource formula.toNumericFormula
        formula.toNumericFormula_valid := by
    apply Subtype.ext
    rfl
  rw [hsource]
  change (xzzSignedMarkedValue
      (xzzSignedNandPlainInput
        (xzzSignedNandFormulaSource formula.toNumericFormula
          formula.toNumericFormula_valid))
      (xzzSignedNandMarks
        (xzzSignedNandFormulaSource formula.toNumericFormula
          formula.toNumericFormula_valid))).num.toNat = formula.count
  rw [xzzSignedNandFormula_signedValue]
  simp [formula.count_eq_numeric]

/-- One paid identity-byte query from a public positive-one-in-three
formula to its actual planar signed-NAND source, with natural answer. -/
noncomputable def xzzPositiveOneInThreeToSignedNandFiniteQuery :
    StructuredFiniteQuery
      SymPlGH.Problem.PositiveOneInThreeHardness.targetEncoding
      SignedBits.toFinEncoding natBitEncoding natBitEncoding
      SymPlGH.Problem.PositiveOneInThreeCNF.count
      xzzSignedNandNaturalValue :=
  ({ transformProgram := queryProgram
     recoverProgram :=
       projectSecond
         SymPlGH.Problem.PositiveOneInThreeHardness.targetEncoding
         natBitEncoding
     correct := xzz_signed_nand_compiled_natural_value } :
    ProgramRecovery
      SymPlGH.Problem.PositiveOneInThreeHardness.targetEncoding
      SignedBits.toFinEncoding natBitEncoding natBitEncoding
      SymPlGH.Problem.PositiveOneInThreeCNF.count
      xzzSignedNandNaturalValue).toStructuredFiniteQuery 0

/-- A fully standard-TM2 finite-query reduction from each repository
counting problem to natural vertex-cover counts on public plane graph
words. No external cover-hardness premise is used. -/
theorem xzzPublicPlaneCoverNat_encodedHard
    (problem : SymPlGH.Statement.CountingProblem) :
    Nonempty (StructuredFiniteQuery
      SymPlGH.bitstringEncoding publicInputBits.toFinEncoding
      SymPlGH.natBitEncoding SymPlGH.natBitEncoding
      problem.count xzzPublicPlaneCoverNat) := by
  obtain ⟨first⟩ :=
    SymPlGH.Problem.PositiveOneInThreeHardness.positive_one_in_three_sharp_p_complete
      problem
  let initial :=
    (ProgramRecovery.ofParsimonious natBitEncoding first).toStructuredFiniteQuery 0
  exact ⟨xzzSignedNandToPublicCoverFiniteQuery.comp
    (xzzPositiveOneInThreeToSignedNandFiniteQuery.comp initial)⟩

end SymPlGH.Bridge
