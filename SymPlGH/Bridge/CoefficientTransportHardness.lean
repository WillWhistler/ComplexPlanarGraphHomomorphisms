module

public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Statement.ResponseSize
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductMap

/-!
# Generic sharp-hardness transport between coefficient presentations

Two presentations need only have the same encoded planar instances and a
certified polynomial-time converter from new oracle answers to old ones.
The converter runs on the complete answer list before public recovery.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d e : ℕ}

/-- Compile a fixed rational-linear map under the challenge's exact
three-bit value encoding. -/
noncomputable def bitizedRationalLinearProgram
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K) :
    Program P.K Q.K
      (valueBitEncoding P) (valueBitEncoding Q) :=
  (((presentation_value_encoding_adapters Q).toStatementProgram).comp
    ((rationalLinearProgram P Q f).comp
      ((presentation_value_encoding_adapters P).toCoordinatesProgram))).transport
        f (by intro value; rfl)

/-- The program applies a rational linear map between presented fields. -/
@[simp] theorem bitizedRationalLinearProgram_run
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (value : P.K) :
    (bitizedRationalLinearProgram P Q f).run value = f value :=
  rfl

/-- The polynomial-time program sending `pair` to `reduction.recover (pair.1, pair.2.map
    converter.run)`. -/
noncomputable def coefficientTransportRecoveryProgram
    (P : Presentation d) (Q : Presentation e)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    Program (List Bool × List Q.K) ℕ
      (prodBitEncoding statementBitsBitEncoding
        (listBitEncoding (valueBitEncoding Q)))
      (bitizedEncoding encodeNat encodeNat_injective) := by
  let convertAnswers := mapFramedList converter
  let convertPair := convertAnswers.mapSecond statementBitsBitEncoding
  let recover := publicRecoveryProgram
    encodeBits (encodeValue P) encodeNat
    encodeBits_injective (encodeValue_injective P)
    (encodeValueList_injective P) encodeNat_injective
    reduction.recover reduction.recoveryPolynomialTime
  exact (recover.comp convertPair).transport
    (fun pair =>
      reduction.recover
        (pair.1, pair.2.map converter.run))
    (by rintro ⟨word, answers⟩; rfl)

/-- The recovery program applies the reduction's recovery after converting the answers. -/
@[simp] theorem coefficientTransportRecoveryProgram_run
    (P : Presentation d) (Q : Presentation e)
    (converter : Program Q.K P.K
      (valueBitEncoding Q) (valueBitEncoding P))
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (pair : List Bool × List Q.K) :
    (coefficientTransportRecoveryProgram
      P Q converter reduction).run pair =
      reduction.recover
        (pair.1, pair.2.map converter.run) :=
  rfl

end SymPlGH.Bridge
