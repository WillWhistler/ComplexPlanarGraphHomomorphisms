module

public import SymPlGH.Evaluation.Ordinary.Record.StrandTemplates

/-!
# Templates whose coupon letters depend on the tags of their incident readers

See Lemmas 17.26 and 17.27: under a transported centre convention the transported label is written on the next segment
by its table permutation, and the tests use the complete entries.

In frames transported along the label action, the local array of a coupon at the propagated
labels depends only on the transitions of its incident wires, which are read from the tags of the
readers on those wires. A coupon move therefore takes its letter and its parity shift from a table
at up to three tag values (`LocalEntry`, `instLocal`: a role has at most three incident wires of a
sort). In a template the three values are references into one of two tuples of tags (`RefEntry`,
`instantiateRef`), and a template prints, at given tuples, the move codes of an ordinary strand
program (`instantiateRefProgram`), which `refValueProgram` evaluates and `refNonzeroProgram` tests
for zero.

A reader is the case of a table read at one reference. A `RefEntry` placed from a `LocalEntry`
with references `rs` instantiates to the local entry at the referenced tags (`instantiateRef_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement

namespace Strand

variable {m R D : ℕ} [NeZero R] [NeZero D]

/-- A tag reference: which tuple (`false` the first, `true` the second) and the position in it. -/
abbrev TagRef := Bool × ℕ

/-- Three tag references. -/
abbrev TagRefs := TagRef × TagRef × TagRef

/-- Three tag values: the configuration of a coupon (the tags of its incident readers). -/
abbrev Config (D : ℕ) := Fin D × Fin D × Fin D

/-- A local entry of a coupon program: a move code, and whether its letter and shift are read from
a table at the configuration, and which table. -/
abbrev LocalEntry (m R : ℕ) := MoveCode m × (Bool × Fin R)

/-- A template entry with tag references: a move code, whether it is read from a table, the three
references and the table. -/
abbrev RefEntry (m R : ℕ) := MoveCode m × (Bool × TagRefs × Fin R)

/-- Bits of a tag reference. -/
abbrev tagRefBits : BitEncoding TagRef := prodBitEncoding boolBitEncoding natBitEncoding

/-- Bits of a template entry with references. -/
abbrev refEntryBits (m R : ℕ) : BitEncoding (RefEntry m R) :=
  prodBitEncoding (moveCodeBits m) (prodBitEncoding boolBitEncoding
    (prodBitEncoding (prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)) (finBitEncoding R)))

variable (tab : Fin R → Config D → Fin m × ZMod 2)

/-- **The move code of a local entry at a configuration.** -/
def instLocal (τ : Config D) (e : LocalEntry m R) : MoveCode m :=
  if e.2.1 then (e.1.1, e.1.2.1, (tab e.2.2 τ).1, (tab e.2.2 τ).2) else e.1

/-- The value of a tag reference at two tuples. -/
def refTag (z : List (Fin D) × List (Fin D)) (r : TagRef) : Fin D := (if r.1 then z.2 else z.1).getD r.2 0

/-- The configuration of three references at two tuples. -/
def refConfig (z : List (Fin D) × List (Fin D)) (rs : TagRefs) : Config D :=
  (refTag z rs.1, refTag z rs.2.1, refTag z rs.2.2)

/-- **The move code of a template entry at two tuples.** -/
def instantiateRef (z : List (Fin D) × List (Fin D)) (e : RefEntry m R) : MoveCode m :=
  if e.2.1 then (e.1.1, e.1.2.1, (tab e.2.2.2 (refConfig z e.2.2.1)).1, (tab e.2.2.2 (refConfig z e.2.2.1)).2)
  else e.1

/-- A local entry placed in a template with the references of its configuration. -/
def placeEntry (rs : TagRefs) (e : LocalEntry m R) : RefEntry m R := (e.1, (e.2.1, rs, e.2.2))

/-- A move code without table, as a template entry. -/
def plainRef (μ : MoveCode m) : RefEntry m R := (μ, (false, ((false, 0), (false, 0), (false, 0)), 0))

/-- The tag value of a reference, as a program. -/
def refTagProgram :
    Program ((List (Fin D) × List (Fin D)) × TagRef) (Fin D)
      (prodBitEncoding (tuplesBits D) tagRefBits) (finBitEncoding D) := by
  let LD := listBitEncoding (finBitEncoding D)
  let z := projectFirst (tuplesBits D) tagRefBits
  let r := projectSecond (tuplesBits D) tagRefBits
  let which := (projectFirst _ _).comp r
  let pos := (projectSecond _ _).comp r
  let tuple := (selectByBool LD).comp (which.fanout (((projectSecond LD LD).comp z).fanout
    ((projectFirst LD LD).comp z)))
  exact (selectFramedListGetD (finBitEncoding D) 0).comp (pos.fanout tuple)

/-- The reference tag program reads the referenced tag. -/
theorem refTagProgram_run (z : List (Fin D) × List (Fin D)) (r : TagRef) :
    (refTagProgram (D := D)).run (z, r) = refTag z r := by
  obtain ⟨w, p⟩ := r
  cases w <;> simp [refTagProgram, refTag, List.getD_eq_getElem?_getD]

/-- The client of the instantiation. -/
def instantiateRefClient :
    Program ((List (Fin D) × List (Fin D)) × RefEntry m R) (MoveCode m)
      (prodBitEncoding (tuplesBits D) (refEntryBits m R)) (moveCodeBits m) := by
  let z := projectFirst (tuplesBits D) (refEntryBits m R)
  let e := projectSecond (tuplesBits D) (refEntryBits m R)
  let code := (projectFirst _ _).comp e
  let flags := (projectSecond _ _).comp e
  let isTab := (projectFirst _ _).comp flags
  let rs := (projectFirst _ _).comp ((projectSecond _ _).comp flags)
  let kind := (projectSecond _ _).comp ((projectSecond _ _).comp flags)
  let r1 := (projectFirst _ _).comp rs
  let r2 := (projectFirst _ _).comp ((projectSecond _ _).comp rs)
  let r3 := (projectSecond _ _).comp ((projectSecond _ _).comp rs)
  let t1 := refTagProgram.comp (z.fanout r1)
  let t2 := refTagProgram.comp (z.fanout r2)
  let t3 := refTagProgram.comp (z.fanout r3)
  let cell := (ofFiniteDomain (prodBitEncoding (finBitEncoding R)
      (prodBitEncoding (finBitEncoding D) (prodBitEncoding (finBitEncoding D) (finBitEncoding D))))
      (prodBitEncoding (finBitEncoding m) zBits)
      fun p : Fin R × Config D => tab p.1 p.2).comp (kind.fanout (t1.fanout (t2.fanout t3)))
  let kindC := (projectFirst _ _).comp code
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let tabbed : Program _ (MoveCode m) _ (moveCodeBits m) :=
    kindC.fanout (slotC.fanout (((projectFirst _ _).comp cell).fanout ((projectSecond _ _).comp cell)))
  exact (selectByBool (moveCodeBits m)).comp (isTab.fanout (tabbed.fanout code))

/-- The instantiation client instantiates an entry at a configuration. -/
theorem instantiateRefClient_run (z : List (Fin D) × List (Fin D)) (e : RefEntry m R) :
    (instantiateRefClient tab).run (z, e) = instantiateRef tab z e := by
  obtain ⟨⟨k, i, a, s⟩, b, ⟨r1, r2, r3⟩, κ⟩ := e
  cases b <;> simp [instantiateRefClient, instantiateRef, refConfig, refTagProgram_run]

/-- **The move codes of a template at two tuples.** -/
def instantiateRefProgram :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntry m R)) (List (MoveCode m))
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryBits m R)))
      (listBitEncoding (moveCodeBits m)) :=
  retainedWordRow (instantiateRefClient tab)

/-- The instantiation program instantiates a template at a configuration. -/
theorem instantiateRefProgram_run (z : List (Fin D) × List (Fin D)) (template : List (RefEntry m R)) :
    (instantiateRefProgram tab).run (z, template) = template.map (instantiateRef tab z) := by
  simp [instantiateRefProgram, instantiateRefClient_run]

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

/-- **The strand value of a template with references at two tuples.** -/
def refValueProgram :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntry m R)) L.K
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryBits m R)))
      L.toValueCodecPresentation.bitEncoding :=
  (strandValueProgram L par T).comp (instantiateRefProgram tab)

set_option backward.isDefEq.respectTransparency false in
/-- The value program computes the value of the instantiated template. -/
theorem refValueProgram_run (z : List (Fin D) × List (Fin D)) (template : List (RefEntry m R)) :
    (refValueProgram tab L par T).run (z, template) =
      (strandValueProgram L par T).run (template.map (instantiateRef tab z)) := by
  rw [refValueProgram, Program.comp_run, instantiateRefProgram_run]

open Classical in
/-- **The nonzero test of the strand value of a template with references at two tuples.** -/
def refNonzeroProgram :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntry m R)) Bool
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryBits m R))) boolBitEncoding :=
  lessThan.comp ((constant _ natBitEncoding 0).fanout
    (L.toValueCodecPresentation.fieldNonzeroFlagProgram.comp (refValueProgram tab L par T)))

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero test program decides whether the instantiated template is nonzero. -/
theorem refNonzeroProgram_run (z : List (Fin D) × List (Fin D)) (template : List (RefEntry m R)) :
    (refNonzeroProgram tab L par T).run (z, template) = true ↔
      (strandValueProgram L par T).run (template.map (instantiateRef tab z)) ≠ 0 := by
  classical
  unfold refNonzeroProgram
  simp only [Program.comp_run, Program.fanout_run, constant_run, lessThan_run, refValueProgram_run,
    SymPlGH.Statement.Presentation.fieldNonzeroFlagProgram_run]
  split_ifs with h <;> simp [h]

/-- **The complete-entry program with references** (Section 17): the strand value of the
template of the context, read at the query tuple. -/
def refEntryProgram {C : Type} (bits : BitEncoding C)
    (template : Program C (List (RefEntry m R)) bits (listBitEncoding (refEntryBits m R))) :
    Program (C × List (Fin D)) L.K (prodBitEncoding bits (listBitEncoding (finBitEncoding D)))
      L.toValueCodecPresentation.bitEncoding :=
  (refValueProgram tab L par T).comp
    (((projectSecond bits _).fanout (projectSecond bits _)).fanout
      (template.comp (projectFirst bits (listBitEncoding (finBitEncoding D)))))

set_option backward.isDefEq.respectTransparency false in
/-- The entry program reads the entries of the template. -/
theorem refEntryProgram_run {C : Type} (bits : BitEncoding C)
    (template : Program C (List (RefEntry m R)) bits (listBitEncoding (refEntryBits m R)))
    (c : C) (z : List (Fin D)) :
    (refEntryProgram tab L par T bits template).run (c, z) =
      (strandValueProgram L par T).run ((template.run c).map (instantiateRef tab (z, z))) := by
  rw [refEntryProgram, Program.comp_run]
  exact refValueProgram_run tab L par T (z, z) (template.run c)

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
