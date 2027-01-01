module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicConstraintParser
public import SymPlGH.Problem.Planar.PlanarBinaryCSPSelectiveNormalizationMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.TM2.OutputSize
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Uniform dimension-free public constraint-list decoder

The same selective normalizer handles the natural-index grammar. Its
balanced output is read by the generic list scanner and mapped to the
numeric CSP record encoding, with one machine for every variable count.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarBinaryCSPNumericPublicConstraintListParser.C := SymPlGH.Problem.CSP.RawConstraint.bitEncoding
open PlanarBinaryCSPNumericPublicConstraintListParser

/-- Normalizing the public constraint-list word is computable in polynomial time. -/
noncomputable def normalizeNumericConstraintListWordWitness :
    Turing.TM2ComputableInPolyTime
      (encodeList encodeNumericConstraint)
      (encodeList encodeNormalizedNumericConstraint)
      (id : List SymPlGH.Problem.CSP.RawConstraint →
        List SymPlGH.Problem.CSP.RawConstraint) where
  tm := SelectiveNormalizationMachine.selectiveNormalizePolytimeWitness.tm
  inputAlphabet :=
    SelectiveNormalizationMachine.selectiveNormalizePolytimeWitness.inputAlphabet
  outputAlphabet :=
    SelectiveNormalizationMachine.selectiveNormalizePolytimeWitness.outputAlphabet
  time := SelectiveNormalizationMachine.selectiveNormalizePolytimeWitness.time
  outputsFun records := by
    simpa [selectiveNormalize_numericConstraintList] using
      SelectiveNormalizationMachine.selectiveNormalizePolytimeWitness.outputsFun
        (encodeList encodeNumericConstraint records)

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def normalizeNumericConstraintListProgram :
    Program (List SymPlGH.Problem.CSP.RawConstraint)
      (List SymPlGH.Problem.CSP.RawConstraint)
      (bitizedEncoding (encodeList encodeNumericConstraint)
        encodeNumericConstraintList_injective)
      (bitizedEncoding
        (encodeList encodeNormalizedNumericConstraint)
        encodeNormalizedNumericConstraintList_injective) := by
  let source := bitizedEncoding
    (encodeList encodeNumericConstraint)
      encodeNumericConstraintList_injective
  let target := bitizedEncoding
    (encodeList encodeNormalizedNumericConstraint)
      encodeNormalizedNumericConstraintList_injective
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode (encodeList encodeNormalizedNumericConstraint)
      (id : List SymPlGH.Problem.CSP.RawConstraint →
        List SymPlGH.Problem.CSP.RawConstraint)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        (encodeList encodeNumericConstraint)
        encodeNumericConstraintList_injective⟩
      ⟨normalizeNumericConstraintListWordWitness⟩
    simpa [source, Function.comp_def] using h
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode target.encode
      (id : List SymPlGH.Problem.CSP.RawConstraint →
        List SymPlGH.Problem.CSP.RawConstraint)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hraw
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodeList encodeNormalizedNumericConstraint)
        encodeNormalizedNumericConstraintList_injective⟩
    simpa [target, Function.comp_def] using h
  exact Program.ofPolytime source target id hmachine

/-- Running `normalizeNumericConstraintListProgram` on `records` returns `records`. -/
@[simp] theorem normalizeNumericConstraintListProgram_run
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    normalizeNumericConstraintListProgram.run records = records := rfl

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def numericPublicConstraintListToFramed :
    Program (List SymPlGH.Problem.CSP.RawConstraint)
      (List SymPlGH.Problem.CSP.RawConstraint)
      (bitizedEncoding (encodeList encodeNumericConstraint)
        encodeNumericConstraintList_injective)
      (listBitEncoding C) :=
  normalizedNumericConstraintListToFramed.comp
    normalizeNumericConstraintListProgram

/-- The public constraint list reader returns its input records unchanged. -/
@[simp] theorem numericPublicConstraintListToFramed_run
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    numericPublicConstraintListToFramed.run records = records := by
  simp [numericPublicConstraintListToFramed]

end BinaryPlanarCSP.Statement
