module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialCanonicalRowIndexProgram
public import SymPlGH.Source.Numeric.NumericCodeRowLabelFirstPortProgram
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRowOrbitOrder
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRightRowOrbitOrder
public import SymPlGH.Source.Numeric.NumericCyclicOffsetFromFirstProgram
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation
public import SymPlGH.Bridge.Map.MapPrimalPhysicalRowRotation
public import SymPlGH.Bridge.Map.MapPrimalFrontRowSource
public import SymPlGH.Source.Numeric.NumericPhysicalRotationOffsetProgram
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import SymPlGH.Bridge.Map.MapCanonicalVertexNumbering

/-!
# Source-paid cyclic row key from a canonical seed

The input contains a proof-free official code, one canonical seed
dart rank and its printed forward orbit tour. The program selects
the seed's shore and official row, prints the palette label and
first dart of that row, then scans its position in the tour to
produce a cyclic offset. The tree-cotree physical offset is a
separate printed input for the face-family key.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_challengeOfficialCyclicRowKeyProgram := natBitEncoding
abbrev LN_challengeOfficialCyclicRowKeyProgram := listBitEncoding N_challengeOfficialCyclicRowKeyProgram
abbrev TailEncoding_challengeOfficialCyclicRowKeyProgram := prodBitEncoding N_challengeOfficialCyclicRowKeyProgram LN_challengeOfficialCyclicRowKeyProgram
abbrev InputEncoding_challengeOfficialCyclicRowKeyProgram :=
  prodBitEncoding numericCodeBitEncoding TailEncoding_challengeOfficialCyclicRowKeyProgram
abbrev ChallengeOfficialCyclicRowKeyProgram.KeyEncoding :=
  prodBitEncoding boolBitEncoding (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram)
open ChallengeOfficialCyclicRowKeyProgram

/-- Total standard TM2 for `(shore, palette label, row offset)`.
Its canonical-tour correctness is stated separately, since this
program is also total on malformed numeric codes and tours. -/
noncomputable def officialCyclicRowKeyProgram :
    Program (NumericCode × (ℕ × List ℕ))
      (Bool × (ℕ × ℕ)) InputEncoding_challengeOfficialCyclicRowKeyProgram KeyEncoding := by
  let code : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding TailEncoding_challengeOfficialCyclicRowKeyProgram
  let tail : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram TailEncoding_challengeOfficialCyclicRowKeyProgram :=
    projectSecond numericCodeBitEncoding TailEncoding_challengeOfficialCyclicRowKeyProgram
  let seed : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram :=
    (projectFirst N_challengeOfficialCyclicRowKeyProgram LN_challengeOfficialCyclicRowKeyProgram).comp tail
  let tour : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram LN_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond N_challengeOfficialCyclicRowKeyProgram LN_challengeOfficialCyclicRowKeyProgram).comp tail
  let row : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram
      (prodBitEncoding boolBitEncoding N_challengeOfficialCyclicRowKeyProgram) :=
    officialNumericDartRowIndexProgram.comp (code.fanout seed)
  let shore : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram boolBitEncoding :=
    (projectFirst boolBitEncoding N_challengeOfficialCyclicRowKeyProgram).comp row
  let rowIndex : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond boolBitEncoding N_challengeOfficialCyclicRowKeyProgram).comp row
  let rowInput : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram
      (prodBitEncoding numericCodeBitEncoding N_challengeOfficialCyclicRowKeyProgram) :=
    code.fanout rowIndex
  let leftInfo : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram
      (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram) :=
    (numericCodeRowLabelFirstDartProgram false).comp rowInput
  let rightInfo : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram
      (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram) :=
    (numericCodeRowLabelFirstDartProgram true).comp rowInput
  let info : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram) :=
    (selectByBool (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram)).comp
      (shore.fanout (rightInfo.fanout leftInfo))
  let label : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram :=
    (projectFirst N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram).comp info
  let first : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram).comp info
  let offset : Program _ _ InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram :=
    numericCyclicOffsetFromFirstProgram.comp
      (first.fanout tour)
  exact shore.fanout (label.fanout offset)

/-- The cyclic row key program reads the row label and the tour from the seed. -/
@[simp] theorem officialCyclicRowKeyProgram_run
    (code : NumericCode) (seed : ℕ) (tour : List ℕ) :
    officialCyclicRowKeyProgram.run
        (code, (seed, tour)) =
      let row := officialNumericDartRowIndexProgram.run
        (code, seed)
      let info := (numericCodeRowLabelFirstDartProgram
        row.1).run (code, row.2)
      (row.1, (info.1,
        numericCyclicOffsetFromFirstProgram.run
          (info.2, tour))) := by
  by_cases hside : seed % 2 = 1 <;>
    simp [officialCyclicRowKeyProgram, hside]

abbrev PhysicalInputEncoding :=
  prodBitEncoding InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram

/-- Combine the printed canonical row phase with a separately
printed tree-cotree physical rotation phase. The modulus is the
physical length of the canonical orbit tour. -/
noncomputable def officialPhysicalCyclicKeyProgram :
    Program ((NumericCode × (ℕ × List ℕ)) × ℕ)
      (Bool × (ℕ × ℕ)) PhysicalInputEncoding KeyEncoding := by
  let source : Program _ _ PhysicalInputEncoding InputEncoding_challengeOfficialCyclicRowKeyProgram :=
    projectFirst InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram
  let physicalOffset : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    projectSecond InputEncoding_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram
  let key : Program _ _ PhysicalInputEncoding KeyEncoding :=
    officialCyclicRowKeyProgram.comp source
  let shore : Program _ _ PhysicalInputEncoding boolBitEncoding :=
    (projectFirst boolBitEncoding (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram)).comp key
  let tail : Program _ _ PhysicalInputEncoding
      (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram) :=
    (projectSecond boolBitEncoding (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram)).comp key
  let label : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    (projectFirst N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram).comp tail
  let rowOffset : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram).comp tail
  let originalTail : Program _ _ PhysicalInputEncoding
      TailEncoding_challengeOfficialCyclicRowKeyProgram :=
    ((projectSecond numericCodeBitEncoding TailEncoding_challengeOfficialCyclicRowKeyProgram).comp
      source)
  let tour : Program _ _ PhysicalInputEncoding LN_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond N_challengeOfficialCyclicRowKeyProgram LN_challengeOfficialCyclicRowKeyProgram).comp originalTail
  let length : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    (lengthFramedList N_challengeOfficialCyclicRowKeyProgram).comp tour
  let phaseSum : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    add.comp (rowOffset.fanout physicalOffset)
  let phaseMod : Program _ _ PhysicalInputEncoding
      (prodBitEncoding N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram) :=
    naturalDivMod.comp (phaseSum.fanout length)
  let combined : Program _ _ PhysicalInputEncoding N_challengeOfficialCyclicRowKeyProgram :=
    (projectSecond N_challengeOfficialCyclicRowKeyProgram N_challengeOfficialCyclicRowKeyProgram).comp phaseMod
  exact shore.fanout (label.fanout combined)

/-- The physical cyclic key program computes the cyclic key of a tour. -/
@[simp] theorem officialPhysicalCyclicKeyProgram_run
    (code : NumericCode) (seed : ℕ) (tour : List ℕ)
    (physicalOffset : ℕ) :
    officialPhysicalCyclicKeyProgram.run
        ((code, (seed, tour)), physicalOffset) =
      let key := officialCyclicRowKeyProgram.run
        (code, (seed, tour))
      (key.1, (key.2.1,
        (key.2.2 + physicalOffset) % tour.length)) := by
  rfl

end SymPlGH.Bridge
