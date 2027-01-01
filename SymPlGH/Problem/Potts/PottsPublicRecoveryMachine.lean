module

public import SymPlGH.Problem.Potts.PottsPublicRecoveryInput
public import SymPlGH.Problem.Potts.PottsCanvasHardnessQueries
public import SymPlGH.Problem.Potts.PottsCanvasRecoveryProgram
public import PlanarHom.CountingNorProgramHardness
public import PlanarHom.CountingPositiveOneInThreeHardness

/-!
# Public recovery for the positive Potts GH oracle

For any polynomial-time accepting-path source, the recovery machine
compiles its input to a positive one-in-three formula and performs both
checked Potts interpolations on the flat oracle answer list. Its input
and output use exactly the public GH challenge words.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

abbrev PottsPublicRecoveryMachine.formulaCode :=
  PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
open PottsPublicRecoveryMachine
abbrev PottsPublicRecoveryMachine.formulaBits := formulaCode.toFinEncoding
abbrev PottsPublicRecoveryMachine.fieldBits :=
  PlanarHom.PottsCoefficientPrograms.fieldCode.toFinEncoding
abbrev PottsPublicRecoveryMachine.fieldRows := listBitEncoding fieldBits

/-- The two parsimonious source compilers as one total transformation. -/
def pottsSourceFormula
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine)
    (bits : List Bool) :
    PlanarHom.ParsimoniousNorOneInThree.NumericFormula :=
  PlanarHom.NorExactOne.compile
    (PlanarHom.CountingNorProgram.compile M bits)

/-- The Potts source formula is numerically valid. -/
theorem pottsSourceFormula_valid
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine)
    (bits : List Bool) :
    PlanarHom.ParsimoniousNorOneInThree.NumericValid
      (pottsSourceFormula M bits) :=
  PlanarHom.NorExactOne.compile_valid _

/-- The positive one-in-three count of the source formula is the count of the machine on the input. -/
theorem pottsSourceFormula_count
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine)
    (bits : List Bool) :
    PlanarHom.CountingPositiveOneInThree.count
      (pottsSourceFormula M bits) = M.count bits := by
  rw [pottsSourceFormula,
    PlanarHom.CountingPositiveOneInThree.count_compile,
    PlanarHom.CountingNorProgram.count_compile]

noncomputable def pottsSourceFormulaProgram
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    Program (List Bool)
      PlanarHom.ParsimoniousNorOneInThree.NumericFormula
      bitstringEncoding formulaBits := by
  have hfp : FP BitEncoding.bits formulaCode
      (pottsSourceFormula M) := by
    exact (PlanarHom.CountingNorProgram.fp_compile M).comp
      PlanarHom.NorExactOne.fp_compile
  have hlocal : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode formulaBits.encode
      (pottsSourceFormula M)) := by
    have hcode : bitstringEncoding.encode =
        (id : List Bool → List Bool) :=
      funext bitstringEncoding_encode
    rw [hcode]
    simpa [FP, BitEncoding.toFinEncoding,
      BitEncoding.bits] using hfp
  exact Program.ofPolytime _ _ (pottsSourceFormula M) hlocal

/-- The typed machine after the public input has been parsed. -/
noncomputable def pottsSourceRecoveryCore
    (q : ℕ)
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    Program (List Bool × List ℚ) ℕ
      (prodBitEncoding bitstringEncoding fieldRows)
      natBitEncoding :=
  (canvasFlatRecoveryProgram q).comp
    ((pottsSourceFormulaProgram M).mapFirst fieldRows)

/-- For `q ≥ 3`, the recovery core applied to the input bits and the Potts values of the counting
    queries returns the number of accepting paths of the machine. -/
theorem pottsSourceRecoveryCore_correct
    (q : ℕ) (hq : 3 ≤ q)
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine)
    (bits : List Bool) :
    (pottsSourceRecoveryCore q M).run
      (bits, (pottsCountingSourceQueries M bits).map
        (value (rationalPositivePottsPresentation q))) =
      M.count bits := by
  have hf := pottsSourceFormula_valid M bits
  have hqueries : pottsCountingSourceQueries M bits =
      publicCanvasQueries (pottsSourceFormula M bits) hf := rfl
  rw [hqueries]
  change (canvasFlatRecoveryProgram q).run
      (pottsSourceFormula M bits,
        (publicCanvasQueries (pottsSourceFormula M bits) hf).map
          (value (rationalPositivePottsPresentation q))) = M.count bits
  rw [canvasFlatRecoveryProgram_correct q hq _ hf,
    pottsSourceFormula_count]

/-- The public challenge recovery word is read and the source count is
written by a standard polynomial-time TM2. -/
theorem pottsSourcePublicRecovery_polytime
    (q : ℕ)
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput (encodeValue rationalExactField))
      encodeNat (pottsSourceRecoveryCore q M).run) := by
  have hparsed := TM2OutputSize.comp_polytime_witnesses
    pottsPublicRecoveryInput_polytime
    (pottsSourceRecoveryCore q M).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hparsed ⟨naturalToStatementPolytimeWitness⟩
  have hcode : SymPlGH.Statement.encodeNat = encodeNat := rfl
  rw [hcode] at hpublic
  simpa [Function.comp_def, id] using hpublic

end SymPlGH.GHStatement
