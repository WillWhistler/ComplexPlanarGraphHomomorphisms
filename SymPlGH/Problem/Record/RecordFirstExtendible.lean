module

public import SymPlGH.Problem.Record.RecordCornerPinProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Selecting the first extendible corner letter

The fixed alphabet order supplies the candidates. At each requested
address, a candidate is tested by the exact sparse-pin witness program
with the original pins and that candidate's pin all present.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

/-- A corner address: a node and a corner position. -/
abbrev CornerAddress := ℕ × ℕ

/-- The corner pin placing a value at a corner address. -/
def CornerAddress.pin {D : Type} (address : CornerAddress) (value : D) : CornerPin D :=
  (address.1, (address.2, value))

/-- The bit encoding of `CornerAddress`, as pairs of `natBitEncoding` and `natBitEncoding`. -/
def cornerAddressBits : BitEncoding CornerAddress := prodBitEncoding natBitEncoding natBitEncoding

variable {Local Leaf Unary Binary D : Type} {slots : ℕ}
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)

/-- A list of corner pins is in the support when some completion satisfying the pins has a nonzero
    root message. -/
def FixedRecordTree.PinnedSupport {K : Type} [Field K] {width : ℕ}
    (tree : FixedRecordTree Local Leaf Unary Binary) (tables : FixedRecordTables K Local Leaf Unary Binary width)
    (root : (Fin width → K) →ₗ[K] K) (pins : List (CornerPin D)) : Prop :=
  ∃ a : tree.Completion, tree.SatisfiesCornerPins decode a pins ∧ root (tree.message tables a) ≠ 0

variable [DecidableEq D] [DecidableEq Local]
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (F : ExactFieldPresentation) (valueBits : BitEncoding D) (localBits : BitEncoding Local)
variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable {width : ℕ} (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "InstructionsBits" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "PinBits" => cornerPinBits valueBits
local notation "PinsBits" => listBitEncoding PinBits
local notation "PinnedSourceBits" => prodBitEncoding InstructionsBits PinsBits
local notation "LetterRequestBits" => prodBitEncoding PinnedSourceBits cornerAddressBits

/-- Decide exact support under a physical list of sparse pins. -/
def cornerPinsSupportedProgram : Program (List Instruction × List (CornerPin D)) Bool
    PinnedSourceBits boolBitEncoding :=
  (optionIsSome (listBitEncoding localBits)).comp
    (fixedTableCornerPinWitnessProgram valueBits localBits leafBits unaryBits binaryBits decode F tables root)

/-- The supported pins program returns true exactly when the pins have pinned support. -/
theorem cornerPinsSupportedProgram_true_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (pins : List (CornerPin D)) :
    (cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).run
      (tree.postorder, pins) = true ↔ tree.PinnedSupport decode tables root pins := by
  rw [cornerPinsSupportedProgram, Program.comp_run, optionIsSome_run]
  cases isWitness : (fixedTableCornerPinWitnessProgram valueBits localBits leafBits unaryBits binaryBits
    decode F tables root).run (tree.postorder, pins) with
  | none =>
      have allZero := (fixedTableCornerPinWitnessProgram_none_iff valueBits localBits leafBits unaryBits binaryBits
        decode F tables root tree pins).mp isWitness
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨assignment, allowed, nonzero⟩
      exact nonzero (allZero assignment allowed)
  | some word =>
      obtain ⟨assignment, allowed, _, nonzero⟩ := fixedTableCornerPinWitnessProgram_some valueBits localBits
        leafBits unaryBits binaryBits decode F tables root tree pins isWitness
      simp only [Option.isSome_some, true_iff]
      exact ⟨assignment, allowed, nonzero⟩

def checkCornerLetterProgram : Program
    (((List Instruction × List (CornerPin D)) × CornerAddress) × D) Bool
    (prodBitEncoding LetterRequestBits valueBits) boolBitEncoding := by
  let request := projectFirst LetterRequestBits valueBits
  let original := (projectFirst PinnedSourceBits cornerAddressBits).comp request
  let instructions := (projectFirst InstructionsBits PinsBits).comp original
  let old_pins := (projectSecond InstructionsBits PinsBits).comp original
  let address := (projectSecond PinnedSourceBits cornerAddressBits).comp request
  let node := (projectFirst natBitEncoding natBitEncoding).comp address
  let slot := (projectSecond natBitEncoding natBitEncoding).comp address
  let value := projectSecond LetterRequestBits valueBits
  let pin := node.fanout (slot.fanout value)
  let pins := (consFramedList PinBits).comp (pin.fanout old_pins)
  exact (cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).comp
    (instructions.fanout pins)

private theorem checkCornerLetterProgram_run (tokens : List Instruction) (pins : List (CornerPin D))
    (address : CornerAddress) (value : D) :
    (checkCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).run
      (((tokens, pins), address), value) =
    (cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).run
      (tokens, address.pin value :: pins) := rfl

/-- Return the first letter in the supplied order which extends the current pins. -/
def firstExtendibleCornerLetterProgram (alphabet : List D) : Program
    ((List Instruction × List (CornerPin D)) × CornerAddress) (Option D)
    LetterRequestBits (optionBitEncoding valueBits) := by
  let accepted := retainedFramedFilter LetterRequestBits valueBits
    (constant LetterRequestBits (listBitEncoding valueBits) alphabet)
    (checkCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root)
  exact (selectOptionalFramedList valueBits).comp
    ((constant LetterRequestBits natBitEncoding 0).fanout accepted)

/-- The first extendible letter is the first alphabet letter that can be extended. -/
theorem firstExtendibleCornerLetterProgram_run (alphabet : List D) (tokens : List Instruction)
    (pins : List (CornerPin D)) (address : CornerAddress) :
    (firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root
      alphabet).run ((tokens, pins), address) = alphabet.find? (fun value =>
        (cornerPinsSupportedProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root).run
          (tokens, address.pin value :: pins)) := by
  simp only [firstExtendibleCornerLetterProgram, Program.comp_run, Program.fanout_run,
    selectOptionalFramedList_run, constant_run, retainedFramedFilter_run, checkCornerLetterProgram_run,
    ← List.head?_eq_getElem?, List.head?_filter]

/-- The first extendible letter program returns the first letter of the alphabet whose pin at the
    address keeps pinned support. -/
theorem firstExtendibleCornerLetterProgram_eq_some_iff (alphabet : List D)
    (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin D))
    (address : CornerAddress) (value : D) :
    (firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root
      alphabet).run ((tree.postorder, pins), address) = some value ↔
    tree.PinnedSupport decode tables root (address.pin value :: pins) ∧
      ∃ before after, alphabet = before ++ value :: after ∧
        ∀ earlier ∈ before, ¬ tree.PinnedSupport decode tables root (address.pin earlier :: pins) := by
  rw [firstExtendibleCornerLetterProgram_run, List.find?_eq_some_iff_append]
  simp only [Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff, ne_eq, cornerPinsSupportedProgram_true_iff]

/-- The first extendible letter program returns nothing exactly when no letter's pin at the address
    keeps pinned support. -/
theorem firstExtendibleCornerLetterProgram_eq_none_iff (alphabet : List D)
    (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin D)) (address : CornerAddress) :
    (firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root
      alphabet).run ((tree.postorder, pins), address) = none ↔
      ∀ value ∈ alphabet, ¬ tree.PinnedSupport decode tables root (address.pin value :: pins) := by
  rw [firstExtendibleCornerLetterProgram_run, List.find?_eq_none]
  simp only [cornerPinsSupportedProgram_true_iff]

end SymPlGH.Record
