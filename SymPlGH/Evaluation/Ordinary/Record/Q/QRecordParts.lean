module

public import SymPlGH.Evaluation.Ordinary.Record.AssemblyParts
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CapWitnessData

/-!
# The record evaluation of a type Q record from its parts

See Lemma 17.27.

A Q template is a list of template entries, each with a flag marking the entry that carries the code of its occurrence
and the index of that occurrence, together with printed bit data (`QTemplate`). At two tuples the bit program `qBit`
returns the phase sum of the bit system and one code in `Fin 4` per occurrence; the coded entries take the coded
variant of their letter (`codeLetter`, the tables four times the M tables). The value of a Q template at two tuples is
the phase sum times the strand value of the coded template (`qValue`, computed by `qValueProgram`). It is nonzero
exactly when both factors are (`qValue_ne_zero_iff`).

With labelled atoms (Lemma 17.27) the entries are labelled template entries, read at
the table of an exterior label (`qInstantiateL`), and the bit program reads the label too; the value at a label is
`qValueL`, and its sum over the labels `qValueSumL`. A cap step carries the raw positions of its key
(Lemma 17.26), the Q template of the
comparison and that of the next norm (`QCapStepL`); its comparison is the equality of the keys and the nonzero test of
the summed comparison (`qStepSameL`), its test the nonzero test of the summed next norm (`qStepKeepL`).

`TypedRecordPartsQ` collects the record data of Theorem 17.23 and Lemma 17.24, the factor of Lemma 17.28, the
complete-entry program of Lemma 17.27 with its identity, and the data of the cap rule (`CapWitnessData`) for
Lemma 17.26; `TypedRecordPartsQ.evaluation` builds the `TypedRecordEvaluation` with the witness of the cap rule
(`capWitness_isSupportWitness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Record

namespace Strand

variable {m R D : ℕ} [NeZero R] [NeZero D]

/-- A Q template entry: a template entry, whether it carries the code of its occurrence, and the occurrence. -/
abbrev QEntry (m R : ℕ) := TemplateEntry m R × (Bool × ℕ)

/-- Bits of a Q template entry. -/
abbrev qEntryBits (m R : ℕ) : BitEncoding (QEntry m R) :=
  prodBitEncoding (templateBits m R) (prodBitEncoding boolBitEncoding natBitEncoding)

/-- A Q template: its entries and its printed bit data. -/
abbrev QTemplate (m R : ℕ) (Bq : Type) := List (QEntry m R) × Bq

/-- Bits of a Q template. -/
abbrev qTemplateBits (m R : ℕ) {Bq : Type} (bq : BitEncoding Bq) : BitEncoding (QTemplate m R Bq) :=
  prodBitEncoding (listBitEncoding (qEntryBits m R)) bq

/-- Bits of the codes. -/
abbrev qCodesBits : BitEncoding (List (Fin 4)) := listBitEncoding (finBitEncoding 4)

variable (tagLetter : Fin R → Fin D → Fin m) (codeLetter : Fin m → Fin 4 → Fin m)

/-- **The move code of a Q template entry at two tuples and the codes of the occurrences**: the move code of its
template entry, its letter replaced by the coded variant when it carries a code. -/
def qInstantiate (z : List (Fin D) × List (Fin D)) (cs : List (Fin 4)) (e : QEntry m R) : MoveCode m :=
  let c := instantiate tagLetter z e.1
  if e.2.1 then (c.1, c.2.1, codeLetter c.2.2.1 (cs.getD e.2.2 0), c.2.2.2) else c

/-- The client of the coded instantiation. -/
def qInstantiateClient :
    Program (((List (Fin D) × List (Fin D)) × List (Fin 4)) × QEntry m R) (MoveCode m)
      (prodBitEncoding (prodBitEncoding (tuplesBits D) qCodesBits) (qEntryBits m R)) (moveCodeBits m) := by
  let I := prodBitEncoding (prodBitEncoding (tuplesBits D) qCodesBits) (qEntryBits m R)
  let zc := projectFirst (prodBitEncoding (tuplesBits D) qCodesBits) (qEntryBits m R)
  let e := projectSecond (prodBitEncoding (tuplesBits D) qCodesBits) (qEntryBits m R)
  let z := (projectFirst (tuplesBits D) qCodesBits).comp zc
  let cs := (projectSecond (tuplesBits D) qCodesBits).comp zc
  let base : Program _ (MoveCode m) I (moveCodeBits m) :=
    (instantiateClient tagLetter).comp (z.fanout ((projectFirst _ _).comp e))
  let coded := (projectFirst _ _).comp ((projectSecond _ _).comp e)
  let idx := (projectSecond _ _).comp ((projectSecond _ _).comp e)
  let code := (selectFramedListGetD (finBitEncoding 4) 0).comp (idx.fanout cs)
  let kindC := (projectFirst _ _).comp base
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp base)
  let letC := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp base))
  let shiftC := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp base))
  let letter := (ofFiniteDomain (prodBitEncoding (finBitEncoding m) (finBitEncoding 4)) (finBitEncoding m)
    fun p : Fin m × Fin 4 => codeLetter p.1 p.2).comp (letC.fanout code)
  let recoded : Program _ (MoveCode m) I (moveCodeBits m) := kindC.fanout (slotC.fanout (letter.fanout shiftC))
  exact (selectByBool (moveCodeBits m)).comp (coded.fanout (recoded.fanout base))

/-- **The move codes of the entries of a Q template at two tuples and the codes.** -/
def qInstantiateProgram :
    Program (((List (Fin D) × List (Fin D)) × List (Fin 4)) × List (QEntry m R)) (List (MoveCode m))
      (prodBitEncoding (prodBitEncoding (tuplesBits D) qCodesBits) (listBitEncoding (qEntryBits m R)))
      (listBitEncoding (moveCodeBits m)) :=
  retainedWordRow (qInstantiateClient tagLetter codeLetter)

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) {Bq : Type} (bq : BitEncoding Bq)
  (qBit : Program ((List (Fin D) × List (Fin D)) × Bq) (L.K × List (Fin 4)) (prodBitEncoding (tuplesBits D) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

/-- **The value of a Q template at two tuples, costed.** -/
def qValueProgram :
    Program ((List (Fin D) × List (Fin D)) × QTemplate m R Bq) L.K
      (prodBitEncoding (tuplesBits D) (qTemplateBits m R bq)) L.toValueCodecPresentation.bitEncoding := by
  let z := projectFirst (tuplesBits D) (qTemplateBits m R bq)
  let t := projectSecond (tuplesBits D) (qTemplateBits m R bq)
  let es := (projectFirst _ _).comp t
  let bit := qBit.comp (z.fanout ((projectSecond _ _).comp t))
  let ph := (projectFirst _ _).comp bit
  let cs := (projectSecond _ _).comp bit
  let w := (strandValueProgram L par T).comp ((qInstantiateProgram tagLetter codeLetter).comp ((z.fanout cs).fanout es))
  exact L.toValueCodecPresentation.multiplicationProgram.comp (ph.fanout w)

open Classical in
/-- **The nonzero test of the value of a Q template at two tuples.** -/
def qNonzeroProgram :
    Program ((List (Fin D) × List (Fin D)) × QTemplate m R Bq) Bool
      (prodBitEncoding (tuplesBits D) (qTemplateBits m R bq)) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (qValueProgram tagLetter codeLetter L par T bq qBit)))

/-! ## Q templates of labelled atoms -/

section Labelled

variable {nA nC nJ : ℕ}
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))

/-- A Q template entry of a labelled atom: a template entry of a labelled atom, whether it carries the code of its
occurrence, and the occurrence. -/
abbrev QEntryL (m R nA nC : ℕ) := RefEntryL m R nA nC × (Bool × ℕ)

/-- Bits of a Q template entry of a labelled atom. -/
abbrev qEntryLBits (m R nA nC : ℕ) : BitEncoding (QEntryL m R nA nC) :=
  prodBitEncoding (refEntryLBits m R nA nC) (prodBitEncoding boolBitEncoding natBitEncoding)

/-- A Q template of labelled atoms: its entries and its printed bit data. -/
abbrev QTemplateL (m R nA nC : ℕ) (Bq : Type) := List (QEntryL m R nA nC) × Bq

/-- Bits of a Q template of labelled atoms. -/
abbrev qTemplateLBits (m R nA nC : ℕ) {Bq : Type} (bq : BitEncoding Bq) : BitEncoding (QTemplateL m R nA nC Bq) :=
  prodBitEncoding (listBitEncoding (qEntryLBits m R nA nC)) bq

/-- **The move code of a Q template entry of a labelled atom** at a table, two tuples and the codes of the
occurrences: the move code of its labelled entry, its letter replaced by the coded variant when it carries a code. -/
def qInstantiateL (tab : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (z : List (Fin D) × List (Fin D))
    (cs : List (Fin 4)) (e : QEntryL m R nA nC) : MoveCode m :=
  let c := instantiateRefL tab z e.1
  if e.2.1 then (c.1, c.2.1, codeLetter c.2.2.1 (cs.getD e.2.2 0), c.2.2.2) else c

/-- The client of the coded instantiation of labelled entries at an exterior label. -/
def qInstantiateLClient :
    Program (((Fin nJ × (List (Fin D) × List (Fin D))) × List (Fin 4)) × QEntryL m R nA nC) (MoveCode m)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) qCodesBits)
        (qEntryLBits m R nA nC)) (moveCodeBits m) := by
  let JZ := prodBitEncoding (finBitEncoding nJ) (tuplesBits D)
  let jzc := projectFirst (prodBitEncoding JZ qCodesBits) (qEntryLBits m R nA nC)
  let e := projectSecond (prodBitEncoding JZ qCodesBits) (qEntryLBits m R nA nC)
  let jz := (projectFirst JZ qCodesBits).comp jzc
  let cs := (projectSecond JZ qCodesBits).comp jzc
  let base : Program _ (MoveCode m) _ (moveCodeBits m) :=
    (instantiateRefClientLAt tabP).comp (jz.fanout ((projectFirst _ _).comp e))
  let coded := (projectFirst _ _).comp ((projectSecond _ _).comp e)
  let idx := (projectSecond _ _).comp ((projectSecond _ _).comp e)
  let code := (selectFramedListGetD (finBitEncoding 4) 0).comp (idx.fanout cs)
  let kindC := (projectFirst _ _).comp base
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp base)
  let letC := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp base))
  let shiftC := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp base))
  let letter := (ofFiniteDomain (prodBitEncoding (finBitEncoding m) (finBitEncoding 4)) (finBitEncoding m)
    fun p : Fin m × Fin 4 => codeLetter p.1 p.2).comp (letC.fanout code)
  let recoded : Program _ (MoveCode m) _ (moveCodeBits m) := kindC.fanout (slotC.fanout (letter.fanout shiftC))
  exact (selectByBool (moveCodeBits m)).comp (coded.fanout (recoded.fanout base))

/-- The labelled instantiation client instantiates a Q entry at a label. -/
theorem qInstantiateLClient_run (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (cs : List (Fin 4))
    (e : QEntryL m R nA nC) :
    (qInstantiateLClient codeLetter tabP).run (((j, z), cs), e) =
      qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs e := by
  obtain ⟨t, b, o⟩ := e
  cases b <;>
    simp [qInstantiateLClient, qInstantiateL, instantiateRefClientLAt_run, List.getD_eq_getElem?_getD]

/-- **The value of a Q template of labelled atoms at an exterior label and two tuples**: the phase sum of its bit
data at the label times the strand value of its entries at the table of the label with the codes of its bit data. -/
def qValueL (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) : L.K :=
  (qBitL.run ((j, z), t.2)).1 *
    (strandValueProgram L par T).run
      (t.1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z (qBitL.run ((j, z), t.2)).2))

/-- **The value of a Q template of labelled atoms at an exterior label, costed.** -/
def qValueLProgram :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QTemplateL m R nA nC Bq) L.K
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qTemplateLBits m R nA nC bq))
      L.toValueCodecPresentation.bitEncoding := by
  let JZ := prodBitEncoding (finBitEncoding nJ) (tuplesBits D)
  let jz := projectFirst JZ (qTemplateLBits m R nA nC bq)
  let t := projectSecond JZ (qTemplateLBits m R nA nC bq)
  let es := (projectFirst _ _).comp t
  let bit := qBitL.comp (jz.fanout ((projectSecond _ _).comp t))
  let ph := (projectFirst _ _).comp bit
  let cs := (projectSecond _ _).comp bit
  let w := (strandValueProgram L par T).comp
    ((retainedWordRow (qInstantiateLClient codeLetter tabP)).comp ((jz.fanout cs).fanout es))
  exact L.toValueCodecPresentation.multiplicationProgram.comp (ph.fanout w)

set_option backward.isDefEq.respectTransparency false in
/-- The labelled value program computes the value of a labelled Q template at a label. -/
theorem qValueLProgram_run (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) :
    (qValueLProgram codeLetter L par T bq tabP qBitL).run ((j, z), t) =
      qValueL codeLetter L par T bq tabP qBitL j z t := by
  simp only [qValueLProgram, qValueL, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    retainedWordRow_run, qInstantiateLClient_run]
  rfl

/-- **The value of a Q template of labelled atoms summed over the exterior labels.** -/
def qValueSumL (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) : L.K :=
  ∑ j : Fin nJ, qValueL codeLetter L par T bq tabP qBitL j z t

/-- **The value summed over the exterior labels, costed.** -/
def qValueSumLProgram :
    Program ((List (Fin D) × List (Fin D)) × QTemplateL m R nA nC Bq) L.K
      (prodBitEncoding (tuplesBits D) (qTemplateLBits m R nA nC bq)) L.toValueCodecPresentation.bitEncoding := by
  let I := prodBitEncoding (tuplesBits D) (qTemplateLBits m R nA nC bq)
  let labels := constant I (listBitEncoding (finBitEncoding nJ)) (List.finRange nJ)
  let ctx := projectFirst I (finBitEncoding nJ)
  let client : Program (((List (Fin D) × List (Fin D)) × QTemplateL m R nA nC Bq) × Fin nJ) L.K
      (prodBitEncoding I (finBitEncoding nJ)) L.toValueCodecPresentation.bitEncoding :=
    (qValueLProgram codeLetter L par T bq tabP qBitL).comp
      (((projectSecond I (finBitEncoding nJ)).fanout ((projectFirst _ _).comp ctx)).fanout
        ((projectSecond _ _).comp ctx))
  exact L.toValueCodecPresentation.fieldListSum.comp ((retainedWordRow client).comp
    ((Program.identity I).fanout labels))

set_option backward.isDefEq.respectTransparency false in
/-- The value sum program computes the value sum of a template. -/
theorem qValueSumLProgram_run (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) :
    (qValueSumLProgram codeLetter L par T bq tabP qBitL).run (z, t) =
      qValueSumL codeLetter L par T bq tabP qBitL z t := by
  rw [qValueSumL, Fin.sum_univ_def]
  simp [qValueSumLProgram, qValueLProgram_run]

open Classical in
/-- **The nonzero test of the value summed over the exterior labels.** -/
def qNonzeroSumLProgram :
    Program ((List (Fin D) × List (Fin D)) × QTemplateL m R nA nC Bq) Bool
      (prodBitEncoding (tuplesBits D) (qTemplateLBits m R nA nC bq)) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (qValueSumLProgram codeLetter L par T bq tabP qBitL)))

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero program decides whether the labelled value sum is nonzero. -/
theorem qNonzeroSumLProgram_run (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq) :
    (qNonzeroSumLProgram codeLetter L par T bq tabP qBitL).run (z, t) = true ↔
      qValueSumL codeLetter L par T bq tabP qBitL z t ≠ 0 := by
  classical
  unfold qNonzeroSumLProgram
  simp only [Program.comp_run, Program.fanout_run, constant_run, lessThan_run, qValueSumLProgram_run,
    SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

/-- A cap step of a Q record: the raw positions of its key, the Q template of labelled atoms of the comparison and that
of the next norm. -/
abbrev QCapStepL (m R nA nC : ℕ) (Bq : Type) := List ℕ × (QTemplateL m R nA nC Bq × QTemplateL m R nA nC Bq)

/-- Bits of a Q cap step. -/
abbrev qCapStepLBits (m R nA nC : ℕ) {Bq : Type} (bq : BitEncoding Bq) : BitEncoding (QCapStepL m R nA nC Bq) :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (prodBitEncoding (qTemplateLBits m R nA nC bq) (qTemplateLBits m R nA nC bq))

/-- **The comparison of a Q cap step**: the two tuples agree at the raw positions of the key, and the comparison
template, summed over the exterior labels, is nonzero. -/
def qStepSameL : Program (QCapStepL m R nA nC Bq × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding (qCapStepLBits m R nA nC bq) (prodBitEncoding (Summation.wordBits D) (Summation.wordBits D)))
    boolBitEncoding := by
  let e := projectFirst (qCapStepLBits m R nA nC bq) (tuplesBits D)
  let z := projectSecond (qCapStepLBits m R nA nC bq) (tuplesBits D)
  let ps := (projectFirst (listBitEncoding natBitEncoding) _).comp e
  let cmp := (projectFirst (qTemplateLBits m R nA nC bq) _).comp
    ((projectSecond (listBitEncoding natBitEncoding) _).comp e)
  exact andBoolProgram.comp ((agreeAllProgram.comp (ps.fanout z)).fanout
    ((qNonzeroSumLProgram codeLetter L par T bq tabP qBitL).comp (z.fanout cmp)))

/-- **The test of a Q cap step**: the template of the next norm, read at the tuple twice and summed over the exterior
labels, is nonzero. -/
def qStepKeepL : Program (QCapStepL m R nA nC Bq × List (Fin D)) Bool
    (prodBitEncoding (qCapStepLBits m R nA nC bq) (Summation.wordBits D)) boolBitEncoding := by
  let e := projectFirst (qCapStepLBits m R nA nC bq) (Summation.wordBits D)
  let a := projectSecond (qCapStepLBits m R nA nC bq) (Summation.wordBits D)
  let nrm := (projectSecond (qTemplateLBits m R nA nC bq) _).comp
    ((projectSecond (listBitEncoding natBitEncoding) _).comp e)
  exact (qNonzeroSumLProgram codeLetter L par T bq tabP qBitL).comp ((a.fanout a).fanout nrm)

set_option backward.isDefEq.respectTransparency false in
/-- The same-step test returns `true` iff the configurations `a` and `b` agree at the positions of
    the step and the value sum of the step's template at `(a, b)` is nonzero. -/
theorem qStepSameL_run (e : QCapStepL m R nA nC Bq) (a b : List (Fin D)) :
    (qStepSameL codeLetter L par T bq tabP qBitL).run (e, (a, b)) = true ↔
      (∀ p ∈ e.1, a.getD p 0 = b.getD p 0) ∧ qValueSumL codeLetter L par T bq tabP qBitL (a, b) e.2.1 ≠ 0 := by
  have h1 := agreeAllProgram_run e.1 (a, b)
  have h2 := qNonzeroSumLProgram_run codeLetter L par T bq tabP qBitL (a, b) e.2.1
  simp only [qStepSameL, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andBoolProgram_run, Bool.and_eq_true]
  rw [h1, h2]

set_option backward.isDefEq.respectTransparency false in
/-- The keep-step test returns `true` iff the value sum of the step's template at the diagonal
    configuration `(a, a)` is nonzero. -/
theorem qStepKeepL_run (e : QCapStepL m R nA nC Bq) (a : List (Fin D)) :
    (qStepKeepL codeLetter L par T bq tabP qBitL).run (e, a) = true ↔
      qValueSumL codeLetter L par T bq tabP qBitL (a, a) e.2.2 ≠ 0 := by
  rw [← qNonzeroSumLProgram_run codeLetter L par T bq tabP qBitL (a, a) e.2.2]
  simp [qStepKeepL]

end Labelled

end Strand

open Strand

/-- **The parts of the record evaluation of a type Q record** at a presentation `P`: the record data of Theorem 17.23
and Lemma 17.24 and the factor of Lemma 17.28, the complete-entry program of Lemma 17.27 with its identity, and
for Lemma 17.26 the data of the cap rule (`CapWitnessData`). -/
structure TypedRecordPartsQ {q : ℕ} (P : Presentation q) where
  L : ExactFieldPresentation
  ι : P.field.K →ₐ[ℚ] L.K
  tables : TypedRecordTables L
  expr : NonemptyConnectedPublicGraphInput → Expr tables.signature [] []
  scalar : NonemptyConnectedPublicGraphInput → L.K
  value_eq : ∀ G, ι (value P G.val.val) = scalar G * tables.value (expr G)
  d : ℕ
  [neZero_d : NeZero d]
  hr : ∀ a, tables.readers a ≤ d
  family : ClosedRecordFamily (L.toMatrixValuePresentation d)
  finite : (projectiveRay (L.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite
  member : ∀ G, tables.tupleRecord (d := d) (expr G) = 0 ∨
    tables.tupleRecord (d := d) (expr G) ∈ family.scaled.functions (tagCount (expr G))
  factor : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding
  factor_eq : ∀ G, factor.run G = scalar G
  /-- (iv) The complete-entry program and its identity. -/
  entry : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput d) L.K
    (recordEntryQueryBits nonemptyConnectedPublicGraphBits) L.toValueCodecPresentation.bitEncoding
  entry_eq : ∀ G (z : Fin (tagCount (expr G)) → Fin d),
    entry.run (G, List.ofFn z) = tables.tupleRecord (d := d) (expr G) z
  /-- (iii) The data of the cap rule. -/
  witness : CapWitnessData d (fun G => tagCount (expr G)) (fun G => tables.tupleRecord (d := d) (expr G))

namespace TypedRecordPartsQ

variable {q : ℕ} {P : Presentation q} (X : TypedRecordPartsQ P)

attribute [instance] TypedRecordPartsQ.neZero_d

/-- **The record evaluation of a Q record from its parts.** -/
def evaluation : TypedRecordEvaluation P where
  L := X.L
  ι := X.ι
  tables := X.tables
  expr := X.expr
  scalar := X.scalar
  value_eq := X.value_eq
  d := X.d
  hd := Nat.pos_of_ne_zero (NeZero.ne X.d)
  hr := X.hr
  family := X.family
  finite := X.finite
  member := X.member
  witness := capWitness X.witness.ebits X.witness.same X.witness.keep X.witness.r X.witness.positive
    X.witness.fallback X.witness.operation nonemptyConnectedPublicGraphBits X.witness.start X.witness.steps
  witness_sound := fun G => by
    obtain ⟨support, cls, pass, next, facts, first, last⟩ := X.witness.witness_facts G
    exact capWitness_isSupportWitness X.witness.ebits X.witness.same X.witness.keep X.witness.r X.witness.positive
      X.witness.fallback X.witness.operation nonemptyConnectedPublicGraphBits X.L X.witness.start X.witness.steps G _
      support cls pass next facts first last
  entry := X.entry
  entry_eq := X.entry_eq
  factor := X.factor
  factor_eq := X.factor_eq

/-- **The typed parity evaluation of a Q record from its parts.** -/
theorem nonempty_evaluation (X : TypedRecordPartsQ P) : Nonempty (TypedRecordEvaluation P) := ⟨X.evaluation⟩

end TypedRecordPartsQ

end SymPlGH.Evaluation.Ordinary.TypedRecord
