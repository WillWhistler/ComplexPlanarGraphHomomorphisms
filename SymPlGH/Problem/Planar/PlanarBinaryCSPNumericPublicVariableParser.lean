module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicGrammar
public import SymPlGH.Problem.Planar.PlanarBinaryCSPWrappedVariableNatural
public import SymPlGH.Problem.Counting.CountingOneInThreePublicListParser
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Uniform natural-index parser for the public CSP scope grammar

This parser has no variable-count parameter. It reads a wrapped public
index word to its canonical framed natural and maps that conversion over
a balanced list of scope entries.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Inserting a comma after the opening bracket of a wrapped numeric variable gives the encoded
    singleton list of its value. -/
theorem insertCommaAfterBra_encodeWrappedNumericVariable
    (value : ℕ) :
    SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBra
      (encodeWrappedNumericVariable value) =
      encodeList encodeNat [value] := by
  let bounded : Fin (value + 1) := ⟨value, Nat.lt_succ_self value⟩
  simpa [bounded, encodeWrappedNumericVariable,
    encodeNumericVariable, encodeWrappedVariable,
    encodeVariable] using
    insertCommaAfterBra_encodeWrappedVariable bounded

/-- Parsing a bracketed variable to a natural number is computable in polynomial time. -/
noncomputable def wrappedNumericToNaturalListWordWitness :
    Turing.TM2ComputableInPolyTime
      encodeWrappedNumericVariable
      (encodeList encodeNat)
      (fun value : ℕ => [value]) where
  tm :=
    SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBraPolytimeWitness.tm
  inputAlphabet :=
    SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBraPolytimeWitness.inputAlphabet
  outputAlphabet :=
    SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBraPolytimeWitness.outputAlphabet
  time :=
    SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBraPolytimeWitness.time
  outputsFun value := by
    simpa [insertCommaAfterBra_encodeWrappedNumericVariable] using
      SymPlGH.Complexity.TM2InsertCommaAfterBra.insertCommaAfterBraPolytimeWitness.outputsFun
        (encodeWrappedNumericVariable value)

/-- The polynomial-time program sending `value` to `[value]`. -/
noncomputable def wrappedNumericToSingletonFramed :
    Program ℕ (List ℕ)
      (bitizedEncoding encodeWrappedNumericVariable
        encodeWrappedNumericVariable_injective)
      (listBitEncoding natBitEncoding) := by
  let source := bitizedEncoding encodeWrappedNumericVariable
    encodeWrappedNumericVariable_injective
  have hword : Nonempty (Turing.TM2ComputableInPolyTime
      encodeWrappedNumericVariable
      (listBitEncoding natBitEncoding).encode
      (fun value : ℕ => [value])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨wrappedNumericToNaturalListWordWitness⟩
      ⟨SymPlGH.Problem.Potts.NaturalListParser.naturalListPolytimeWitness⟩
    simpa [Function.comp_def] using h
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode (listBitEncoding natBitEncoding).encode
      (fun value : ℕ => [value])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeWrappedNumericVariable
        encodeWrappedNumericVariable_injective⟩
      hword
    simpa [source, Function.comp_def] using h
  exact Program.ofPolytime source
    (listBitEncoding natBitEncoding) (fun value => [value]) hmachine

/-- The wrapped numeric variable reader returns the singleton list of its value. -/
@[simp] theorem wrappedNumericToSingletonFramed_run (value : ℕ) :
    wrappedNumericToSingletonFramed.run value = [value] := rfl

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def wrappedNumericToNumeric :
    Program ℕ ℕ
      (bitizedEncoding encodeWrappedNumericVariable
        encodeWrappedNumericVariable_injective)
      natBitEncoding :=
  (((selectFramedListGetD natBitEncoding 0).comp
      ((constant (listBitEncoding natBitEncoding)
          natBitEncoding 0).fanout
        (Program.identity (listBitEncoding natBitEncoding)))).comp
    wrappedNumericToSingletonFramed).transport
      id (fun _ => by simp)

/-- The wrapped numeric variable converter returns its value. -/
@[simp] theorem wrappedNumericToNumeric_run (value : ℕ) :
    wrappedNumericToNumeric.run value = value := rfl

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def normalizedNumericVariableListToFramed :
    Program (List ℕ) (List ℕ)
      (bitizedEncoding (encodeList encodeWrappedNumericVariable)
        encodeWrappedNumericVariableList_injective)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList wrappedNumericToNumeric).comp
    (SymPlGH.Problem.OneInThreePublicListParser.wrappedList
      encodeWrappedNumericVariable
      encodeWrappedNumericVariable_injective
      encodeWrappedNumericVariableList_injective
      wrapped_encodeWrappedNumericVariable)

/-- The normalized variable list reader returns its input values unchanged. -/
@[simp] theorem normalizedNumericVariableListToFramed_run
    (values : List ℕ) :
    normalizedNumericVariableListToFramed.run values = values := by
  change values.map wrappedNumericToNumeric.run = values
  have hrun : wrappedNumericToNumeric.run = id := by
    funext value
    exact wrappedNumericToNumeric_run value
  simp [hrun]

end BinaryPlanarCSP.Statement
