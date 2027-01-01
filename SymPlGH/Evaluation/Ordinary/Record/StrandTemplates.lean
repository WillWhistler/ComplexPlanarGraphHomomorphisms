module

public import SymPlGH.Evaluation.Ordinary.Record.StrandEval
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram

/-!
# Templates of strand programs with tag letters

Lemmas 17.26 and 17.27: a complete
entry or a zero test reads a strand program whose reader letters depend on one or two tuples of
tags. A template entry is a move code with a flag: a flagged entry takes its letter from the tag
letter table at the value of a given tuple at a given position (`TemplateEntry`, `instantiate`).
`instantiateProgram` prints the move codes, `templateValueProgram` evaluates them, and
`templateNonzeroProgram` tests the value for zero, as needed by the comparison and the test of the
cap rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement

namespace Strand

variable {m R D : ℕ} [NeZero R] [NeZero D]

/-- A template entry: a move code, and whether its letter is a tag letter, of which tuple
(`false` the first, `true` the second), at which position, of which reader kind. -/
abbrev TemplateEntry (m R : ℕ) := MoveCode m × (Bool × Bool × ℕ × Fin R)

/-- Bits of a template entry. -/
abbrev templateBits (m R : ℕ) : BitEncoding (TemplateEntry m R) :=
  prodBitEncoding (moveCodeBits m) (prodBitEncoding boolBitEncoding (prodBitEncoding boolBitEncoding
    (prodBitEncoding natBitEncoding (finBitEncoding R))))

/-- Bits of two tuples. -/
abbrev tuplesBits (D : ℕ) : BitEncoding (List (Fin D) × List (Fin D)) :=
  prodBitEncoding (listBitEncoding (finBitEncoding D)) (listBitEncoding (finBitEncoding D))

/-- **The move code of a template entry at two tuples.** -/
def instantiate (tagLetter : Fin R → Fin D → Fin m) (z : List (Fin D) × List (Fin D))
    (e : TemplateEntry m R) : MoveCode m :=
  if e.2.1 then
    (e.1.1, e.1.2.1, tagLetter e.2.2.2.2 ((if e.2.2.1 then z.2 else z.1).getD e.2.2.2.1 0), e.1.2.2.2)
  else e.1

/-- The client of the instantiation. -/
def instantiateClient (tagLetter : Fin R → Fin D → Fin m) :
    Program ((List (Fin D) × List (Fin D)) × TemplateEntry m R) (MoveCode m)
      (prodBitEncoding (tuplesBits D) (templateBits m R)) (moveCodeBits m) := by
  let LD := listBitEncoding (finBitEncoding D)
  let z := projectFirst (tuplesBits D) (templateBits m R)
  let e := projectSecond (tuplesBits D) (templateBits m R)
  let code := (projectFirst _ _).comp e
  let flags := (projectSecond _ _).comp e
  let isTag := (projectFirst _ _).comp flags
  let which := (projectFirst _ _).comp ((projectSecond _ _).comp flags)
  let pos := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp flags))
  let kind := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp flags))
  let tuple := (selectByBool LD).comp (which.fanout (((projectSecond LD LD).comp z).fanout
    ((projectFirst LD LD).comp z)))
  let value := (selectFramedListGetD (finBitEncoding D) 0).comp (pos.fanout tuple)
  let letter := (ofFiniteDomain (prodBitEncoding (finBitEncoding R) (finBitEncoding D)) (finBitEncoding m)
    fun p : Fin R × Fin D => tagLetter p.1 p.2).comp (kind.fanout value)
  let kindC := (projectFirst _ _).comp code
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let shiftC := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp code))
  let tagged : Program _ (MoveCode m) _ (moveCodeBits m) := kindC.fanout (slotC.fanout (letter.fanout shiftC))
  exact (selectByBool (moveCodeBits m)).comp (isTag.fanout (tagged.fanout code))

/-- The instantiation client instantiates a template entry at a configuration. -/
theorem instantiateClient_run (tagLetter : Fin R → Fin D → Fin m) (z : List (Fin D) × List (Fin D))
    (e : TemplateEntry m R) : (instantiateClient tagLetter).run (z, e) = instantiate tagLetter z e := by
  obtain ⟨⟨k, i, a, s⟩, b, w, t, κ⟩ := e
  cases b <;> cases w <;> simp [instantiateClient, instantiate, List.getD_eq_getElem?_getD]

/-- **The move codes of a template at two tuples.** -/
def instantiateProgram (tagLetter : Fin R → Fin D → Fin m) :
    Program ((List (Fin D) × List (Fin D)) × List (TemplateEntry m R)) (List (MoveCode m))
      (prodBitEncoding (tuplesBits D) (listBitEncoding (templateBits m R)))
      (listBitEncoding (moveCodeBits m)) :=
  retainedWordRow (instantiateClient tagLetter)

/-- The instantiation program instantiates the template at a configuration. -/
theorem instantiateProgram_run (tagLetter : Fin R → Fin D → Fin m) (z : List (Fin D) × List (Fin D))
    (template : List (TemplateEntry m R)) :
    (instantiateProgram tagLetter).run (z, template) = template.map (instantiate tagLetter z) := by
  simp [instantiateProgram, instantiateClient_run]

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tagLetter : Fin R → Fin D → Fin m)

/-- **The strand value of a template at two tuples.** -/
def templateValueProgram :
    Program ((List (Fin D) × List (Fin D)) × List (TemplateEntry m R)) L.K
      (prodBitEncoding (tuplesBits D) (listBitEncoding (templateBits m R)))
      L.toValueCodecPresentation.bitEncoding :=
  (strandValueProgram L par T).comp (instantiateProgram tagLetter)

set_option backward.isDefEq.respectTransparency false in
/-- The value program computes the value of the instantiated template. -/
theorem templateValueProgram_run (z : List (Fin D) × List (Fin D)) (template : List (TemplateEntry m R)) :
    (templateValueProgram L par T tagLetter).run (z, template) =
      (strandValueProgram L par T).run (template.map (instantiate tagLetter z)) := by
  rw [templateValueProgram, Program.comp_run, instantiateProgram_run]

open Classical in
/-- **The nonzero test of the strand value of a template at two tuples.** -/
def templateNonzeroProgram :
    Program ((List (Fin D) × List (Fin D)) × List (TemplateEntry m R)) Bool
      (prodBitEncoding (tuplesBits D) (listBitEncoding (templateBits m R))) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (templateValueProgram L par T tagLetter)))

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero test program decides whether the instantiated template has nonzero value. -/
theorem templateNonzeroProgram_run (z : List (Fin D) × List (Fin D)) (template : List (TemplateEntry m R)) :
    (templateNonzeroProgram L par T tagLetter).run (z, template) = true ↔ (strandValueProgram L par T).run (template.map (instantiate tagLetter z)) ≠ 0 := by
  classical
  unfold templateNonzeroProgram
  simp only [Program.comp_run, Program.fanout_run, constant_run, lessThan_run, templateValueProgram_run,
    SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

/-- **The complete-entry program** (Section 17): the strand value of the template of the
context, read at the query tuple. -/
def templateEntryProgram {C : Type} (bits : BitEncoding C)
    (template : Program C (List (TemplateEntry m R)) bits (listBitEncoding (templateBits m R))) :
    Program (C × List (Fin D)) L.K (prodBitEncoding bits (listBitEncoding (finBitEncoding D)))
      L.toValueCodecPresentation.bitEncoding :=
  (templateValueProgram L par T tagLetter).comp
    (((projectSecond bits _).fanout (projectSecond bits _)).fanout
      (template.comp (projectFirst bits (listBitEncoding (finBitEncoding D)))))

set_option backward.isDefEq.respectTransparency false in
/-- The template entry program reads the entries of the template. -/
theorem templateEntryProgram_run {C : Type} (bits : BitEncoding C)
    (template : Program C (List (TemplateEntry m R)) bits (listBitEncoding (templateBits m R)))
    (c : C) (z : List (Fin D)) :
    (templateEntryProgram L par T tagLetter bits template).run (c, z) =
      (strandValueProgram L par T).run ((template.run c).map (instantiate tagLetter (z, z))) := by
  rw [templateEntryProgram, Program.comp_run]
  exact templateValueProgram_run L par T tagLetter (z, z) (template.run c)

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
