module

public import SymPlGH.Problem.Record.RecordCornerPins
public import SymPlGH.Problem.Record.RecordMaskedWitnessProgram
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Compiling numbered corner pins into postorder masks

Every test uses an encoded pin and a fixed decoder table. The compiler
scans the pin list at each node choice and preserves the postorder positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary D : Type} {slots : ℕ}
variable (valueBits : BitEncoding D)

/-- The bit encoding of `CornerPin D`. -/
def cornerPinBits : BitEncoding (CornerPin D) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding valueBits)

local notation "PinBits" => cornerPinBits valueBits
local notation "PinsBits" => listBitEncoding PinBits
local notation "SlotValueBits" => prodBitEncoding natBitEncoding valueBits
local notation "ValueTableBits" => listBitEncoding SlotValueBits
local notation "NodeTableBits" => prodBitEncoding natBitEncoding ValueTableBits

def allPinsProgram {C : Type} (contextBits : BitEncoding C)
    (test : Program (C × CornerPin D) Bool (prodBitEncoding contextBits PinBits) boolBitEncoding) :
    Program (C × List (CornerPin D)) Bool (prodBitEncoding contextBits PinsBits) boolBitEncoding :=
  allBoolFramedListProgram.comp (retainedWordRow test)

@[simp] theorem allPinsProgram_run {C : Type} (contextBits : BitEncoding C)
    (test : Program (C × CornerPin D) Bool (prodBitEncoding contextBits PinBits) boolBitEncoding)
    (context : C) (pins : List (CornerPin D)) :
    (allPinsProgram valueBits contextBits test).run (context, pins) = pins.all (fun p => test.run (context, p)) := by
  apply Bool.eq_iff_iff.mpr
  rw [allPinsProgram, Program.comp_run, retainedWordRow_run, allBoolFramedListProgram_eq_true_iff,
    List.forall_mem_map, List.all_eq_true]

def inRangePinProgram :
    Program (ℕ × CornerPin D) Bool (prodBitEncoding natBitEncoding PinBits) boolBitEncoding := by
  let pin := projectSecond natBitEncoding PinBits
  let node := (projectFirst natBitEncoding SlotValueBits).comp pin
  let limit := projectFirst natBitEncoding PinBits
  exact lessThan.comp (node.fanout limit)

@[simp] theorem inRangePinProgram_run (count : ℕ) (pin : CornerPin D) :
    (inRangePinProgram valueBits).run (count, pin) = decide (pin.1 < count) := rfl

variable [DecidableEq D]

def matchesPinProgram : Program ((ℕ × List (ℕ × D)) × CornerPin D) Bool
    (prodBitEncoding NodeTableBits PinBits) boolBitEncoding := by
  let input := prodBitEncoding NodeTableBits PinBits
  let context := projectFirst NodeTableBits PinBits
  let pin := projectSecond NodeTableBits PinBits
  let node := (projectFirst natBitEncoding ValueTableBits).comp context
  let pinnedNode := (projectFirst natBitEncoding SlotValueBits).comp pin
  let sameNode := equal.comp (pinnedNode.fanout node)
  let table := (projectSecond natBitEncoding ValueTableBits).comp context
  let key := (projectSecond natBitEncoding SlotValueBits).comp pin
  let index := (firstIndexFramedList SlotValueBits).comp (key.fanout table)
  let length := (lengthFramedList SlotValueBits).comp table
  let found := lessThan.comp (index.fanout length)
  exact (selectByBool boolBitEncoding).comp
    (sameNode.fanout (found.fanout (constant input boolBitEncoding true)))

@[simp] theorem matchesPinProgram_run (node : ℕ) (table : List (ℕ × D)) (pin : CornerPin D) :
    (matchesPinProgram valueBits).run ((node, table), pin) =
      if pin.1 = node then decide (pin.2 ∈ table) else true := by
  simp [matchesPinProgram, List.idxOf_lt_length_iff]
  rfl

variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)

local notation "Tag" => RecordStencilTag Leaf Unary Binary
local notation "TagBits" => recordStencilTagBits leafBits unaryBits binaryBits
local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "InstructionBits" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "InstructionRowsBits" => listBitEncoding InstructionBits
local notation "ChoiceBits" => listBitEncoding localBits
local notation "MaskBits" => listBitEncoding ChoiceBits
local notation "SourceBits" => prodBitEncoding InstructionRowsBits PinsBits
local notation "NodeRequestBits" => prodBitEncoding PinsBits (prodBitEncoding natBitEncoding TagBits)

def choiceSatisfiesPinsProgram : Program ((List (CornerPin D) × (ℕ × Tag)) × Local) Bool
    (prodBitEncoding NodeRequestBits localBits) boolBitEncoding := by
  let request := projectFirst NodeRequestBits localBits
  let numberedTag := (projectSecond PinsBits (prodBitEncoding natBitEncoding TagBits)).comp request
  let node := (projectFirst natBitEncoding TagBits).comp numberedTag
  let tag := (projectSecond natBitEncoding TagBits).comp numberedTag
  let pins := (projectFirst PinsBits (prodBitEncoding natBitEncoding TagBits)).comp request
  let symbol := projectSecond NodeRequestBits localBits
  let table := (ofFiniteDomain (prodBitEncoding TagBits localBits) ValueTableBits
    (fun pair => cornerValueTable decode pair.1 pair.2)).comp (tag.fanout symbol)
  exact (allPinsProgram valueBits NodeTableBits (matchesPinProgram valueBits)).comp
    ((node.fanout table).fanout pins)

@[simp] theorem choiceSatisfiesPinsProgram_run (pins : List (CornerPin D))
    (node : ℕ) (tag : Tag) (choice : Local) :
    (choiceSatisfiesPinsProgram valueBits localBits leafBits unaryBits binaryBits decode).run
      ((pins, (node, tag)), choice) = choiceSatisfiesCornerPins decode pins node tag choice := by
  simp [choiceSatisfiesPinsProgram, choiceSatisfiesCornerPins]

def cornerChoicesProgram : Program (List (CornerPin D) × (ℕ × Instruction)) (List Local)
    (prodBitEncoding PinsBits (prodBitEncoding natBitEncoding InstructionBits)) ChoiceBits := by
  let tag := (projectFirst TagBits ChoiceBits).comp
    (splitRecordInstructionProgram localBits leafBits unaryBits binaryBits)
  let keep := retainedFramedFilter NodeRequestBits localBits
    (constant NodeRequestBits ChoiceBits (Finset.univ : Finset Local).toList)
    (choiceSatisfiesPinsProgram valueBits localBits leafBits unaryBits binaryBits decode)
  exact keep.comp ((tag.mapSecond natBitEncoding).mapSecond PinsBits)

@[simp] theorem cornerChoicesProgram_run (pins : List (CornerPin D)) (node : ℕ) (token : Instruction) :
    (cornerChoicesProgram valueBits localBits leafBits unaryBits binaryBits decode).run (pins, (node, token)) =
      cornerChoices decode pins node (splitRecordInstruction token).1 := by
  simp [cornerChoicesProgram, cornerChoices]

/-- Compile the sparse pin word into one permitted-symbol row per node. -/
def cornerPinMasksProgram : Program (List Instruction × List (CornerPin D)) (List (List Local))
    SourceBits MaskBits := by
  let instructions := projectFirst InstructionRowsBits PinsBits
  let pins := projectSecond InstructionRowsBits PinsBits
  let count := (lengthFramedList InstructionBits).comp instructions
  let valid := (allPinsProgram valueBits natBitEncoding (inRangePinProgram valueBits)).comp (count.fanout pins)
  let numbered := (enumerateFramedList InstructionBits).comp instructions
  let rows := (retainedWordRow (cornerChoicesProgram valueBits localBits leafBits unaryBits binaryBits decode)).comp
    (pins.fanout numbered)
  let emptyRows := (mapFramedList (constant InstructionBits ChoiceBits [])).comp instructions
  exact (selectByBool MaskBits).comp (valid.fanout (rows.fanout emptyRows))

/-- The corner pin masks program masks each node's choices by its pins. -/
theorem cornerPinMasksProgram_run (tokens : List Instruction) (pins : List (CornerPin D)) :
    (cornerPinMasksProgram valueBits localBits leafBits unaryBits binaryBits decode).run (tokens, pins) =
      tokens.mapIdx (fun node token =>
        if cornerPinsInRange tokens.length pins then
          cornerChoices decode pins node (splitRecordInstruction token).1 else []) := by
  simp only [cornerPinMasksProgram, Program.comp_run, Program.fanout_run, selectByBool_run, projectFirst_run,
    projectSecond_run, allPinsProgram_run, lengthFramedList_run, inRangePinProgram_run, retainedWordRow_run,
    enumerateFramedList_run, mapFramedList_run, cornerPinsInRange]
  by_cases valid : (pins.all fun p => decide (p.1 < tokens.length)) = true
  · simp only [ite_eq_left valid]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [valid]
  · simp only [ite_eq_right valid]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [valid]

/-- The corner pin masks program on a postorder returns the postorder of the corner pin mask. -/
theorem cornerPinMasksProgram_postorder (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin D)) :
    (cornerPinMasksProgram valueBits localBits leafBits unaryBits binaryBits decode).run (tree.postorder, pins) =
      tree.maskPostorder (tree.cornerPinMask decode pins) := by
  rw [cornerPinMasksProgram_run, FixedRecordTree.cornerPinMask_postorder, FixedRecordTree.postorder_length]

variable [DecidableEq Local] (F : ExactFieldPresentation) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

/-- Read a nonzero completion subject to the compiled corner pins. -/
def fixedTableCornerPinWitnessProgram : Program (List Instruction × List (CornerPin D)) (Option (List Local))
    SourceBits (optionBitEncoding ChoiceBits) :=
  (fixedTableMaskedWitnessProgram localBits leafBits unaryBits binaryBits F tables root).comp
    ((projectFirst InstructionRowsBits PinsBits).fanout
      (cornerPinMasksProgram valueBits localBits leafBits unaryBits binaryBits decode))

/-- If the corner pin witness program returns a word, that word is the completion word of a
    completion satisfying the pins with nonzero root value. -/
theorem fixedTableCornerPinWitnessProgram_some (tree : FixedRecordTree Local Leaf Unary Binary)
    (pins : List (CornerPin D)) {word : List Local}
    (found : (fixedTableCornerPinWitnessProgram valueBits localBits leafBits unaryBits binaryBits decode F tables root).run
      (tree.postorder, pins) = some word) :
    ∃ a : tree.Completion, tree.SatisfiesCornerPins decode a pins ∧ word = tree.completionWord a ∧
      root (tree.message tables a) ≠ 0 := by
  rw [fixedTableCornerPinWitnessProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    cornerPinMasksProgram_postorder] at found
  obtain ⟨a, hallowed, hword, hroot⟩ := fixedTableMaskedWitnessProgram_some localBits leafBits unaryBits binaryBits
    F tables root tree (tree.cornerPinMask decode pins) found
  exact ⟨a, (tree.maskAllows_cornerPinMask_iff decode a pins).mp hallowed, hword, hroot⟩

/-- The corner pin witness program finds nothing exactly when every completion satisfying the pins
    has root value zero. -/
theorem fixedTableCornerPinWitnessProgram_none_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (pins : List (CornerPin D)) :
    (fixedTableCornerPinWitnessProgram valueBits localBits leafBits unaryBits binaryBits decode F tables root).run
      (tree.postorder, pins) = none ↔
      ∀ a : tree.Completion, tree.SatisfiesCornerPins decode a pins → root (tree.message tables a) = 0 := by
  rw [fixedTableCornerPinWitnessProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    cornerPinMasksProgram_postorder, fixedTableMaskedWitnessProgram_none_iff]
  simp only [FixedRecordTree.maskAllows_cornerPinMask_iff]

end SymPlGH.Record
