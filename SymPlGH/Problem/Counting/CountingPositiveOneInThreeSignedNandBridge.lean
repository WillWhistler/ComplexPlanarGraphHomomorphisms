module

public import SymPlGH.Problem.Counting.CountingPositiveOneInThreeSourceWriter
public import PlanarHom.SignedNandPlanarHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Encoding.Subtype

/-!
# Public one-in-three formulas as signed-NAND instances

The source compiler is reached from the actual challenge source word by
the checked formula writer. The compiled mixed incidence graph is planar
and its exact rational value is the source's complete assignment count.
-/

@[expose] public section

namespace SymPlGH.Problem.PositiveOneInThreeSignedNandBridge

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Compile a typed public positive-one-in-three formula through the
numerical source view into the signed-NAND mixed incidence language. -/
def compile (formula : PositiveOneInThreeCNF) : MixedCode :=
  PlanarHom.SignedNandPlanarHardness.compile formula.toNumericFormula

/-- The complete public input-to-signed-NAND compilation is a standard
polynomial-time TM2 on the literal encodings. -/
theorem fp_compile :
    FP (BitEncoding.ofLocal PositiveOneInThreeHardness.targetEncoding)
      MixedCode.encoding compile := by
  have h := PositiveOneInThreeSourceWriter.typed_to_numeric.comp
    PlanarHom.SignedNandPlanarHardness.fp_compile
  exact h.congr (by intro formula; rfl)

/-- The signed-NAND instance compiled from a positive one-in-three formula is planar and valid. -/
theorem compile_planar (formula : PositiveOneInThreeCNF) :
    (compile formula).PlanarValid 1 1 :=
  PlanarHom.SignedNandPlanarHardness.compile_planar
    formula.toNumericFormula formula.toNumericFormula_valid

/-- Each repeated clause coordinate remains a separate occurrence, so
the signed-NAND value is exactly the public source count. -/
theorem compile_value (formula : PositiveOneInThreeCNF) :
    totalEvaluation PlanarHom.SignedNandNumeric.matrices
      PlanarHom.SignedNandNumeric.unaries (fun _ => 1)
      (compile formula) = (formula.count : ℚ) := by
  unfold compile
  rw [PlanarHom.SignedNandPlanarHardness.compile_value
    formula.toNumericFormula formula.toNumericFormula_valid]
  rw [formula.count_eq_numeric]

noncomputable abbrev SourceAnswer :=
  (numberFieldEncoding
    PlanarHom.ProperColoringPottsReduction.rationalBasis).toFinEncoding

noncomputable abbrev PlanarCode :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (PlanarValid 1 1)

/-- The typed compiler is a checked source-paid planar query. Its subtype
certificate changes no codeword emitted by the physical TM2. -/
noncomputable def queryProgram :
    Program PositiveOneInThreeCNF {g : MixedCode // g.PlanarValid 1 1}
      PositiveOneInThreeHardness.targetEncoding PlanarCode := by
  let raw : Program PositiveOneInThreeCNF MixedCode
      PositiveOneInThreeHardness.targetEncoding
      MixedCode.encoding.toFinEncoding :=
    fp_compile.toLocalProgram MixedCode.encoding.toFinEncoding
      (by intro _; rfl)
  let output (formula : PositiveOneInThreeCNF) :
      {g : MixedCode // g.PlanarValid 1 1} :=
    ⟨compile formula, compile_planar formula⟩
  have hpoly : PolytimeComputable
      PositiveOneInThreeHardness.targetEncoding PlanarCode output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := output) (raw := raw.polytime)
    · intro _
      rfl
    · intro formula
      change MixedCode.encoding.toFinEncoding.encode
        (raw.run formula) =
          MixedCode.encoding.toFinEncoding.encode (compile formula)
      congr 1
  exact Program.ofPolytime _ _ output hpoly

/-- The query program returns the compiled signed-NAND instance. -/
@[simp] theorem queryProgram_run (formula : PositiveOneInThreeCNF) :
    (queryProgram.run formula).val = compile formula := rfl

/-- Recover the public natural count from one exact source-field answer.
The source rational basis and the local answer encoding have identical bits. -/
noncomputable def recoveryProgram :
    Program (PositiveOneInThreeCNF × ℚ) ℕ
      (prodBitEncoding PositiveOneInThreeHardness.targetEncoding
        SourceAnswer) natBitEncoding :=
  (PlanarHom.ProperColoringPottsReduction.fp_extractNatural.toLocalProgram
    natBitEncoding (by intro _; rfl)).comp
    (projectSecond PositiveOneInThreeHardness.targetEncoding
      SourceAnswer)

/-- One costed query to the planar signed-NAND language returns the exact
number of satisfying assignments of the public one-in-three formula. -/
noncomputable def finiteQuery :
    StructuredFiniteQuery
      PositiveOneInThreeHardness.targetEncoding PlanarCode
      natBitEncoding SourceAnswer
      PositiveOneInThreeCNF.count
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation PlanarHom.SignedNandNumeric.matrices
          PlanarHom.SignedNandNumeric.unaries (fun _ => 1) g.val) := by
  let r : ProgramRecovery
      PositiveOneInThreeHardness.targetEncoding PlanarCode
      natBitEncoding SourceAnswer
      PositiveOneInThreeCNF.count
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation PlanarHom.SignedNandNumeric.matrices
          PlanarHom.SignedNandNumeric.unaries (fun _ => 1) g.val) := {
    transformProgram := queryProgram
    recoverProgram := recoveryProgram
    correct := by
      intro formula
      change (totalEvaluation PlanarHom.SignedNandNumeric.matrices
        PlanarHom.SignedNandNumeric.unaries (fun _ => 1)
        (compile formula)).num.natAbs = formula.count
      rw [compile_value]
      exact PlanarHom.ProperColoringPottsReduction.extractNatural_natCast
        formula.count }
  exact r.toStructuredFiniteQuery 0

/-- The challenge's accepting-path source reduces to exact evaluation of
the planar signed-NAND language under fully charged finite queries. -/
theorem countingProblem_to_signedNandFiniteQuery
    (problem : SymPlGH.Statement.CountingProblem) :
    Nonempty (StructuredFiniteQuery
      bitstringEncoding PlanarCode natBitEncoding SourceAnswer
      problem.count
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation PlanarHom.SignedNandNumeric.matrices
          PlanarHom.SignedNandNumeric.unaries (fun _ => 1) g.val)) := by
  obtain ⟨first⟩ :=
    PositiveOneInThreeHardness.positive_one_in_three_sharp_p_complete problem
  let initial :=
    (ProgramRecovery.ofParsimonious natBitEncoding first).toStructuredFiniteQuery 0
  exact ⟨finiteQuery.comp initial⟩

end SymPlGH.Problem.PositiveOneInThreeSignedNandBridge
