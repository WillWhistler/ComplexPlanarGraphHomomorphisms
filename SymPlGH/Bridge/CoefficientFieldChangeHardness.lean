module

public import SymPlGH.Statement.CoefficientFieldChange
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductMap

/-!
# Sharp-hardness transport between coefficient presentations

The same planar query code can be sent to either palette. Oracle answers
are translated back through the fixed algebra equivalence before the
original recovery machine runs. The complete answer-list conversion and
both public word adapters have explicit standard TM2 certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Compile the coordinate-change circuit under the challenge's
three-bit exact-value encodings. -/
noncomputable def bitizedCoefficientChangeProgram
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K) :
    Program P.K Q.K
      (valueBitEncoding P) (valueBitEncoding Q) :=
  (((presentation_value_encoding_adapters Q).toStatementProgram).comp
    ((coefficientChangeProgram P Q equiv).comp
      ((presentation_value_encoding_adapters P).toCoordinatesProgram))).transport
        equiv (by intro value; rfl)

/-- The coefficient change program applies the field isomorphism. -/
@[simp] theorem bitizedCoefficientChangeProgram_run
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    (value : P.K) :
    (bitizedCoefficientChangeProgram P Q equiv).run value =
      equiv value :=
  rfl

/-- The original recovery machine, preceded by conversion of every
exact target answer from `Q.K` back to `P.K`. -/
noncomputable def coefficientFieldRecoveryProgram
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    Program (List Bool × List Q.K) ℕ
      (prodBitEncoding statementBitsBitEncoding
        (listBitEncoding (valueBitEncoding Q)))
      (bitizedEncoding encodeNat encodeNat_injective) := by
  let convertAnswers :=
    mapFramedList
      (bitizedCoefficientChangeProgram Q P equiv.symm)
  let convertPair :=
    convertAnswers.mapSecond statementBitsBitEncoding
  let recover := publicRecoveryProgram
    encodeBits (encodeValue P) encodeNat
    encodeBits_injective (encodeValue_injective P)
    (encodeValueList_injective P) encodeNat_injective
    reduction.recover reduction.recoveryPolynomialTime
  exact (recover.comp convertPair).transport
    (fun pair =>
      reduction.recover
        (pair.1, pair.2.map equiv.symm))
    (by rintro ⟨word, answers⟩; rfl)

/-- The recovery program applies the reduction's recovery after converting the answers. -/
@[simp] theorem coefficientFieldRecoveryProgram_run
    (P Q : Presentation d)
    (equiv : P.K ≃ₐ[ℚ] Q.K)
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source)
    (pair : List Bool × List Q.K) :
    (coefficientFieldRecoveryProgram P Q equiv reduction).run pair =
      reduction.recover
        (pair.1, pair.2.map equiv.symm) :=
  rfl

end SymPlGH.Bridge
