module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseEQcValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardScalarProgram
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Costed one-query reverse Cai–Fu reduction

The reverse incidence adapter prints a certified planar `#CSP(F)`
source from an unrestricted parity `EQᶜ(F̂)` raw code. The
source-paid Hadamard scalar program recovers the parity value from
one exact CSP answer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable def CaiFuRightHat (P : Presentation 2) :=
  P.palette.right.map
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := P.K)))

/-- The explicit one-query list printer over the certified reverse
incidence TM2. -/
noncomputable def caiFuReverseEQcQueryListProgram
    (P : Presentation 2) :
    Program (CaiFuEQcRawSource (CaiFuRightHat P))
      (List (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right)))
      (caiFuEQcRawSourceBitEncoding (CaiFuRightHat P))
      (listBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList P.palette.right))) :=
  (singletonFramedList
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList P.palette.right))).comp
    (caiFuEQcRawReverseSourceForProgram P (CaiFuRightHat P)
      (caiFuHadamardRightValid_base P))

/-- The reverse query list program returns the single reversed source. -/
@[simp] theorem caiFuReverseEQcQueryListProgram_run
    (P : Presentation 2)
    (input : CaiFuEQcRawSource (CaiFuRightHat P)) :
    (caiFuReverseEQcQueryListProgram P).run input =
      [caiFuEQcRawReverseSourceFor P (CaiFuRightHat P)
        (caiFuHadamardRightValid_base P) input] := rfl

/-- Read the single exact CSP answer and multiply by the inverse
of the source-paid `2^number-of-left-rows` scalar. -/
noncomputable def caiFuReverseEQcAnswerProgram
    (P : Presentation 2) :
    Program (CaiFuEQcRawSource (CaiFuRightHat P) × List P.K) P.K
      (prodBitEncoding
        (caiFuEQcRawSourceBitEncoding (CaiFuRightHat P))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let source := caiFuEQcRawSourceBitEncoding (CaiFuRightHat P)
  let values := listBitEncoding (valueBitEncoding P)
  let first := projectFirst source values
  let answers := projectSecond source values
  let index := constant (prodBitEncoding source values)
    natBitEncoding 0
  let answer := (selectFramedListGetD (valueBitEncoding P) 0).comp
    (index.fanout answers)
  exact ((caiFuRawParityRecoveryProgram P).restrictFirstInput
    (predicate := CaiFuEQcRawCodeValid (CaiFuRightHat P))).comp
      (first.fanout answer)

/-- The reverse answer program divides the answer by `2` to the number of left rows. -/
@[simp] theorem caiFuReverseEQcAnswerProgram_run
    (P : Presentation 2)
    (input : CaiFuEQcRawSource (CaiFuRightHat P))
    (answers : List P.K) :
    (caiFuReverseEQcAnswerProgram P).run (input, answers) =
      ((2 : P.K) ^ input.val.left.length)⁻¹ *
        answers[0]?.getD 0 := by
  change (caiFuRawParityRecoveryProgram P).run
    (input.val, answers[0]?.getD 0) = _
  exact caiFuRawParityRecoveryProgram_run P input.val
    (answers[0]?.getD 0)

/-- The unrestricted parity source reduces by one exact, costed
query to the structural planar CSP source with original right tables.
The reduction does not require any fixed public copy palette. -/
noncomputable def caiFuEQcToRawPlanarIncidenceFiniteQuery
    (P : Presentation 2) :
    StructuredFiniteQuery
      (caiFuEQcRawSourceBitEncoding (CaiFuRightHat P))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (valueBitEncoding P) (valueBitEncoding P)
      (caiFuEQcRawValue (CaiFuRightHat P))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) where
  toFiniteQuery := {
    queries := fun input =>
      [caiFuEQcRawReverseSourceFor P (CaiFuRightHat P)
        (caiFuHadamardRightValid_base P) input]
    recover := fun input answers =>
      (caiFuReverseEQcAnswerProgram P).run (input, answers)
    correct := by
      intro input
      simp only [List.map_cons, List.map_nil,
        caiFuReverseEQcAnswerProgram_run]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      have hvalue :
          (2 : P.K) ^ input.val.left.length *
            caiFuEQcRawValue (CaiFuRightHat P) input =
          fixedLanguageRawPlanarIncidenceCSPValue P
            (languageOfList P.palette.right)
            (caiFuEQcRawReverseSourceFor P (CaiFuRightHat P)
              (caiFuHadamardRightValid_base P) input) := by
        exact caiFuEQcRawReverseSource_exactValue P input
      rw [← hvalue]
      have hnonzero :
          (2 : P.K) ^ input.val.left.length ≠ 0 := by
        letI : CharZero P.K := algebraRat.charZero P.K
        exact pow_ne_zero _ (by norm_num)
      field_simp }
  queryProgram := caiFuReverseEQcQueryListProgram P
  recoveryProgram := caiFuReverseEQcAnswerProgram P
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
