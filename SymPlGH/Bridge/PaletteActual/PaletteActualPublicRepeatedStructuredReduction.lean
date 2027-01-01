module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedOfficialRecovery
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One-query costed reduction for unrestricted repeated-scope CSP of positive global width

This is a `StructuredFiniteQuery` because the source is a typed valid
public weighted-CSP instance and the exact answer is in the fixed
field. It carries standard TM2 query and recovery programs and exact
correctness for all valid repeated-scope source words, including nullary constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The official single-query transcript is printed from the bare
public source by the checked query writer. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedQueryListProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L) (List (PlaneInput P))
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding (planeInputBitEncoding P)) :=
  (singletonFramedList (planeInputBitEncoding P)).comp
    (R.publicRepeatedOfficialQueryProgram P signatureEncoding)

/-- The query list program writes the queries of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedQueryListProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedQueryListProgram P signatureEncoding).run source =
      [(R.publicRepeatedOfficialQueryProgram P signatureEncoding).run source] := rfl

/-- A total recovery machine reads the first oracle answer; on an
empty or malformed transcript it uses zero. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedAnswerListRecoveryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L × List P.K) P.K
      (prodBitEncoding (publicRepeatedInstanceInputBitEncoding L)
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let I := publicRepeatedInstanceInputBitEncoding L
  let V := valueBitEncoding P
  let A := listBitEncoding V
  let Pair := prodBitEncoding I A
  let source := projectFirst I A
  let answers := projectSecond I A
  let first := (selectFramedListGetD V 0).comp
    ((constant Pair natBitEncoding 0).fanout answers)
  exact (R.publicRepeatedOfficialRecoveryProgram P signatureEncoding).comp
    (source.fanout first)

/-- The recovery program recovers the value from the answers. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedAnswerListRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L)
    (answers : List P.K) :
    (R.publicRepeatedAnswerListRecoveryProgram P signatureEncoding).run
      (source, answers) =
    (R.publicRepeatedOfficialRecoveryProgram P signatureEncoding).run
      (source, answers[0]?.getD 0) := rfl

end SymPlGH.Bridge
