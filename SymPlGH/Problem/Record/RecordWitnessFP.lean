module

public import SymPlGH.Problem.CaiChen.CaiChenRecordWitnessEvaluator
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedRecordMarginalHeight
public import SymPlGH.Problem.Public.PublicBitPromise

/-!
# Public exact evaluation by a paid record and witness

A public input is compiled to one exact record with a paid
entry reader and full support witness. The assignment sum must
have the advertised public value in the same fixed field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open PlanarCounting.Statement
open scoped BigOperators

/-- Return a bit-encoded coordinate evaluator to the public input and
answer alphabets through the certified codecs. -/
theorem hasPolynomialTimeAlgorithm_of_valueCodecFP {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (algorithm : Nonempty (Turing.TM2ComputableInPolyTime publicInputBits.toFinEncoding.encode
      P.field.toValueCodecPresentation.bitEncoding.encode (value P))) :
    HasPolynomialTimeAlgorithm P := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime encodePlaneGraphInput publicInputBits.toFinEncoding.encode
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst := TM2OutputSize.comp_polytime_witnesses hinput algorithm
  have houtput := SymPlGH.Bridge.coordinates_to_statement_value_polytime P.field.toValueCodecPresentation
  have checked := TM2OutputSize.comp_polytime_witnesses hfirst houtput
  change Nonempty (Turing.TM2ComputableInPolyTime encodePlaneGraphInput
    (SymPlGH.Statement.encodeValue P.field.toValueCodecPresentation) (value P)) at checked
  have codec : SymPlGH.Statement.encodeValue P.field.toValueCodecPresentation = encodeValue P.field :=
    funext P.field.toValueCodecPresentation_encodeValue
  rw [codec] at checked
  exact checked

end SymPlGH.GHStatement
