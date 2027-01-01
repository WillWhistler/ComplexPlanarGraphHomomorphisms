module

public import SymPlGH.Core.Boolean.BooleanQuadraticFiniteTable
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import Mathlib.Tactic

/-!
# A standard-TM2 evaluator for a physical Boolean phase table

The variable-length input is a pair of *framed lists*. A unary row
contains one assignment bit and a coefficient in `Fin 4`, encoded by
Mathlib's binary natural encoding. A pair row contains the two assignment
bits and one pairing bit. Products use the project's self-delimiting
product encoding. Thus every row processed by the machine is physically
present in the input word. The fixed finite row maps and the four-state
fold are standard TM2 programs, and the fold state has bounded size.

This does not assert that a compact quadratic form can be expanded into
these rows in polynomial bit time.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The two-bit phase tag is encoded as a binary natural below four. -/
abbrev phase4BitEncoding : BitEncoding (Fin 4) :=
  finBitEncoding 4

/-- A unary phase row has a one-bit assignment and a phase tag. -/
abbrev unaryPhaseRowEncoding : BitEncoding BooleanUnaryPhaseRow :=
  prodBitEncoding boolBitEncoding phase4BitEncoding

/-- A pair phase row has three individual bits. -/
abbrev pairPhaseRowEncoding : BitEncoding BooleanPairPhaseRow :=
  prodBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding

/-- The public encoding physically frames both row lists. -/
abbrev booleanPhaseTableInputEncoding :
    BitEncoding
      (List BooleanUnaryPhaseRow ×
        List BooleanPairPhaseRow) :=
  prodBitEncoding
    (listBitEncoding unaryPhaseRowEncoding)
    (listBitEncoding pairPhaseRowEncoding)

/-- One fixed finite lookup contributes a unary phase term. -/
noncomputable def unaryPhaseEntryProgram :
    Program BooleanUnaryPhaseRow (Fin 4)
      unaryPhaseRowEncoding phase4BitEncoding :=
  ofFiniteDomain unaryPhaseRowEncoding phase4BitEncoding
    unaryPhaseContribution

/-- One fixed finite lookup contributes a pair phase term. -/
noncomputable def pairPhaseEntryProgram :
    Program BooleanPairPhaseRow (Fin 4)
      pairPhaseRowEncoding phase4BitEncoding :=
  ofFiniteDomain pairPhaseRowEncoding phase4BitEncoding
    pairPhaseContribution

/-- Physically produce all unary and pair phase terms in input order. -/
noncomputable def booleanPhaseTermProgram :
    Program
      (List BooleanUnaryPhaseRow ×
        List BooleanPairPhaseRow)
      (List (Fin 4))
      booleanPhaseTableInputEncoding
      (listBitEncoding phase4BitEncoding) :=
  (appendFramedList phase4BitEncoding).comp
    ((mapFramedList unaryPhaseEntryProgram).parallel
      (mapFramedList pairPhaseEntryProgram))

/-- The program computes the phase terms of the unary and pair rows. -/
@[simp] theorem booleanPhaseTermProgram_run
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) :
    booleanPhaseTermProgram.run (unary, pairs) =
      booleanPhaseTerms unary pairs := by
  rfl

/-- One fixed finite lookup adds two four-state phase tags. -/
noncomputable def addPhase4Program :
    Program ((Fin 4) × (Fin 4)) (Fin 4)
      (prodBitEncoding phase4BitEncoding phase4BitEncoding)
      phase4BitEncoding :=
  ofFiniteDomain
    (prodBitEncoding phase4BitEncoding phase4BitEncoding)
    phase4BitEncoding
    (fun input => addPhase4 input.1 input.2)

private theorem phase4_size_le (phase : Fin 4) :
    phase4BitEncoding.size phase ≤ 2 := by
  fin_cases phase <;> decide

/-- Every prefix state of the phase fold has a fixed two-bit payload.
The polynomial bound is stated against the complete physical input word. -/
theorem addPhase4_prefixBound :
    IntermediateStateSizeBound
      phase4BitEncoding phase4BitEncoding
      addPhase4Program.run
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  have hsize := phase4_size_le
    (stateAfter addPhase4Program.run initial consumed)
  simp only [monomialMajorant_eval, pow_one]
  omega

/-- Standard TM2 fold over all physically supplied phase terms. -/
noncomputable def sumPhase4Program :
    Program (List (Fin 4)) (Fin 4)
      (listBitEncoding phase4BitEncoding)
      phase4BitEncoding := by
  let E := listBitEncoding phase4BitEncoding
  let start : Program (List (Fin 4)) ((Fin 4) × List (Fin 4))
      E (prodBitEncoding phase4BitEncoding E) :=
    (constant E phase4BitEncoding 0).fanout
      (Program.identity E)
  exact
    ((threadedListFold phase4BitEncoding phase4BitEncoding
      addPhase4Program 2 1 addPhase4_prefixBound).comp start).transport
        sumPhase4
        (fun terms => rfl)

/-- The program sums a list of `Fin 4` phase tags. -/
@[simp] theorem sumPhase4Program_run
    (terms : List (Fin 4)) :
    sumPhase4Program.run terms = sumPhase4 terms := rfl

/-- Polynomial-time standard-TM2 evaluation of the mod-four phase of
the physically supplied table. -/
noncomputable def booleanPhaseTableProgram :
    Program
      (List BooleanUnaryPhaseRow ×
        List BooleanPairPhaseRow)
      (Fin 4)
      booleanPhaseTableInputEncoding
      phase4BitEncoding :=
  sumPhase4Program.comp booleanPhaseTermProgram

/-- The program computes the total phase of the table. -/
@[simp] theorem booleanPhaseTableProgram_run
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) :
    booleanPhaseTableProgram.run (unary, pairs) =
      booleanPhaseTable unary pairs := rfl

end SymPlGH.Complexity.Structured
