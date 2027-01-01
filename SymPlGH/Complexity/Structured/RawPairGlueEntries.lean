module

public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Diagram.RawGlue

/-!
# Entry-level finite programs for raw pair gluing

These are the two content transformations used by raw pair gluing.  Their
inputs are explicit binary naturals and their output is the exact total raw
operation on malformed values as well as valid diagram tables.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Diagram.RawShapeCode

/-- The exact binary input encoding for two boundary positions and one
attachment entry. -/
abbrev pairGlueAttachmentEncoding :
    BitEncoding ((ℕ × ℕ) × ℕ) :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    natBitEncoding

/-- Compress a parity-tagged attachment after deleting two boundary
positions, leaving vertex tags untouched. -/
noncomputable def compressBoundaryAttachmentProgram :
    Program ((ℕ × ℕ) × ℕ) ℕ
      pairGlueAttachmentEncoding natBitEncoding := by
  let positionsEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let positions :=
    projectFirst positionsEncoding natBitEncoding
  let entry :=
    projectSecond positionsEncoding natBitEncoding
  let isBoundary := parity.comp entry
  let compressed :=
    twoMulAddOne.comp
      (compressTwo.comp
        (positions.fanout (divTwo.comp entry)))
  exact
    ((selectByBool natBitEncoding).comp
      (isBoundary.fanout (compressed.fanout entry))).transport
        (fun input =>
          compressBoundaryAttachment
            input.1.1 input.1.2 input.2)
        (fun input => by
          rcases input with ⟨⟨first, second⟩, value⟩
          have hmod : value % 2 < 2 :=
            Nat.mod_lt value (by decide)
          by_cases hzero : value % 2 = 0
          · simp [positions, entry, isBoundary, compressed,
              compressBoundaryAttachment, hzero]
          · have hone : value % 2 = 1 := by omega
            simp [positions, entry, isBoundary, compressed,
              compressBoundaryAttachment, hone]; rfl)

/-- The program compresses one boundary attachment past the two glued positions. -/
@[simp]
theorem compressBoundaryAttachmentProgram_run
    (first second entry : ℕ) :
    compressBoundaryAttachmentProgram.run
        ((first, second), entry) =
      compressBoundaryAttachment first second entry :=
  rfl

/-- Map boundary compression over a complete framed attachment row,
retaining the two removed boundary positions once for all entries. -/
noncomputable def compressBoundaryAttachmentRowProgram :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding) :=
  retainedWordRow compressBoundaryAttachmentProgram

/-- The program compresses every boundary attachment of the row. -/
@[simp]
theorem compressBoundaryAttachmentRowProgram_run
    (first second : ℕ) (entries : List ℕ) :
    compressBoundaryAttachmentRowProgram.run
        ((first, second), entries) =
      entries.map
        (compressBoundaryAttachment first second) :=
  rfl

/-- Four retained flag indices followed by the old partner index. -/
abbrev pairGlueRewireContext :=
  (ℕ × ℕ) × (ℕ × ℕ)

/-- The bit encoding of `pairGlueRewireContext`. -/
abbrev pairGlueRewireContextEncoding :
    BitEncoding pairGlueRewireContext :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- A rewiring input: a context and an entry. -/
abbrev pairGlueRewireInput :=
  pairGlueRewireContext × ℕ

/-- The bit encoding of `pairGlueRewireInput`, as pairs of `pairGlueRewireContextEncoding` and
    `natBitEncoding`. -/
abbrev pairGlueRewireEncoding :
    BitEncoding pairGlueRewireInput :=
  prodBitEncoding pairGlueRewireContextEncoding
    natBitEncoding

/-- Rewire an old pairing entry through the far ends of the two removed
boundary edges. Equality with the first removed flag takes precedence,
matching the total raw definition even when the two flags coincide. -/
noncomputable def rewirePartnerProgram :
    Program pairGlueRewireInput ℕ
      pairGlueRewireEncoding natBitEncoding := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let context :=
    projectFirst pairGlueRewireContextEncoding natBitEncoding
  let partner :=
    projectSecond pairGlueRewireContextEncoding natBitEncoding
  let flags :=
    (projectFirst pairEncoding pairEncoding).comp context
  let fars :=
    (projectSecond pairEncoding pairEncoding).comp context
  let firstFlag :=
    (projectFirst natBitEncoding natBitEncoding).comp flags
  let secondFlag :=
    (projectSecond natBitEncoding natBitEncoding).comp flags
  let firstFar :=
    (projectFirst natBitEncoding natBitEncoding).comp fars
  let secondFar :=
    (projectSecond natBitEncoding natBitEncoding).comp fars
  let isFirst :=
    equal.comp (partner.fanout firstFlag)
  let isSecond :=
    equal.comp (partner.fanout secondFlag)
  let secondBranch :=
    (selectByBool natBitEncoding).comp
      (isSecond.fanout (firstFar.fanout partner))
  exact
    ((selectByBool natBitEncoding).comp
      (isFirst.fanout (secondFar.fanout secondBranch))).transport
        (fun input =>
          rewirePartner
            input.1.1.1 input.1.1.2
            input.1.2.1 input.1.2.2 input.2)
        (fun input => by
          rcases input with
            ⟨⟨⟨f1, f2⟩,
              ⟨r1, r2⟩⟩, p⟩
          simp [context, partner, flags, fars,
            firstFlag, secondFlag, firstFar, secondFar,
            isFirst, isSecond, secondBranch,
            rewirePartner])

/-- The program rewires one pairing partner through the glued flags. -/
@[simp]
theorem rewirePartnerProgram_run
    (firstFlag secondFlag firstFar secondFar partner : ℕ) :
    rewirePartnerProgram.run
        (((firstFlag, secondFlag),
          (firstFar, secondFar)), partner) =
      rewirePartner firstFlag secondFlag
        firstFar secondFar partner :=
  rfl

/-- Rewire a whole pairing table while retaining the four selected flag
indices and far endpoints. -/
noncomputable def rewirePartnerRowProgram :
    Program
      (pairGlueRewireContext × List ℕ)
      (List ℕ)
      (prodBitEncoding pairGlueRewireContextEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding) :=
  retainedWordRow rewirePartnerProgram

/-- The program rewires every pairing partner of the row. -/
@[simp]
theorem rewirePartnerRowProgram_run
    (firstFlag secondFlag firstFar secondFar : ℕ)
    (entries : List ℕ) :
    rewirePartnerRowProgram.run
        (((firstFlag, secondFlag),
          (firstFar, secondFar)), entries) =
      entries.map
        (rewirePartner firstFlag secondFlag
          firstFar secondFar) :=
  rfl

end SymPlGH.Complexity.Structured
