module

public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionTarget
public import SymPlGH.Bridge.EncodedStructuredComposition
public import SymPlGH.Bridge.EncodedReduction
public import SymPlGH.Bridge.WrappedPairUnpacker
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Complexity.Structured.RationalNaturalCast

/-!
# Public recovery for the direct fixed-palette Potts expansion

The direct expansion asks one Holant query whose rational value is a natural
count. The total recovery function reads the first answer, defaults to zero
on an empty list, and extracts its nonnegative numerator. This file supplies
a standard polynomial-time TM2 for that function on the public statement
words, including the nested bracketed pair and answer list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev directPresentation :=
  Potts.rationalPottsPresentation

/-- The polynomial-time program sending `answers` to `(answers[0]?.getD (0 : ℚ)).num.toNat`. -/
noncomputable def pottsDirectFirstAnswerProgram :
    Program (List ℚ) ℕ
      (bitizedEncoding
        (encodeList (encodeValue directPresentation))
        (encodeValueList_injective directPresentation))
      natBitEncoding := by
  let P := directPresentation
  let valueBits := valueBitEncoding P
  let listBits := bitizedEncoding
    (encodeList (encodeValue P)) (encodeValueList_injective P)
  let parse : Program (List ℚ) (List ℚ)
      listBits (listBitEncoding valueBits) :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let first : Program (List ℚ) ℚ
      (listBitEncoding valueBits) valueBits :=
    (selectFramedListGetD valueBits (0 : ℚ)).comp
      ((constant (listBitEncoding valueBits) natBitEncoding 0).fanout
        (Program.identity (listBitEncoding valueBits)))
  let convert : Program ℚ ℕ valueBits natBitEncoding :=
    rationalNumeratorToNatural.comp
      ((P.coordinateReadProgram (0 : Fin 1)).comp
        ((presentation_value_encoding_adapters P).toCoordinatesProgram))
  exact ((convert.comp first).comp parse).transport
    (fun answers => (answers[0]?.getD (0 : ℚ)).num.toNat)
    (by intro answers; rfl)

/-- The recovery program reads the numerator of the first answer as a natural number. -/
@[simp] theorem pottsDirectFirstAnswerProgram_run
    (answers : List ℚ) :
    pottsDirectFirstAnswerProgram.run answers =
      (answers[0]?.getD (0 : ℚ)).num.toNat :=
  rfl

end SymPlGH.Bridge
