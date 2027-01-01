module

public import SymPlGH.Problem.Record.RecordChoiceMask
public import SymPlGH.Problem.Record.RecordTreeWitnessProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# A nonzero completion with postorder node masks

Each physical mask row permits a subset of the original choices at its
node. The machine filters each list in place and uses the same fixed-table
contractions to test for a nonzero individual completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary : Type}
variable [DecidableEq Local] (localBits : BitEncoding Local)

local notation "RowBits" => listBitEncoding localBits

def maskLocalChoicesProgram :
    Program (List Local × List Local) (List Local) (prodBitEncoding RowBits RowBits) RowBits := by
  let context := prodBitEncoding RowBits RowBits
  let input := projectFirst context localBits
  let choice := projectSecond context localBits
  let allowed := (projectSecond RowBits RowBits).comp input
  let index := (firstIndexFramedList localBits).comp (choice.fanout allowed)
  let length := (lengthFramedList localBits).comp allowed
  exact retainedFramedFilter context localBits (projectFirst RowBits RowBits)
    (lessThan.comp (index.fanout length))

private theorem maskLocalChoicesProgram_run (choices allowed : List Local) :
    (maskLocalChoicesProgram localBits).run (choices, allowed) = maskLocalChoices choices allowed := by
  simp [maskLocalChoicesProgram, maskLocalChoices, List.idxOf_lt_length_iff]

variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "Tag" => RecordStencilTag Leaf Unary Binary
local notation "InstructionBits" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "TagBits" => recordStencilTagBits leafBits unaryBits binaryBits
local notation "InstructionRowsBits" => listBitEncoding InstructionBits
local notation "MaskedSourceBits" => prodBitEncoding InstructionRowsBits (listBitEncoding RowBits)

private def putInstructionChoices : Tag → List Local → Instruction
  | .inl tag, choices => .inl (tag, choices)
  | .inr (.inl tag), choices => .inr (.inl (tag, choices))
  | .inr (.inr tag), choices => .inr (.inr (tag, choices))

private def maskInstruction (token : Instruction) (allowed : List Local) : Instruction :=
  let parts := splitRecordInstruction token
  putInstructionChoices parts.1 (maskLocalChoices parts.2 allowed)

private theorem map_zip_mask_postorder (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) :
    (tree.postorder.zip (tree.maskPostorder mask)).map (fun p => maskInstruction p.1 p.2) =
      (tree.restrictChoices mask).postorder := by
  induction tree with
  | leaf tag choices => rfl
  | unary tag choices child ih =>
      simp only [FixedRecordTree.postorder, FixedRecordTree.maskPostorder, FixedRecordTree.restrictChoices]
      rw [List.zip_append (by simp), List.map_append, ih]
      rfl
  | binary tag choices left right ihLeft ihRight =>
      simp only [FixedRecordTree.postorder, FixedRecordTree.maskPostorder, FixedRecordTree.restrictChoices]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.map_append, List.map_append,
        ihLeft, ihRight]
      rfl

variable [Fintype Leaf] [Fintype Unary] [Fintype Binary]

def restoreMaskedInstructionProgram : Program (Tag × (Instruction × List Local)) Instruction
    (prodBitEncoding TagBits (prodBitEncoding InstructionBits RowBits)) InstructionBits := by
  let payload := prodBitEncoding InstructionBits RowBits
  let choices := projectSecond InstructionBits RowBits
  let leaf := prodBitEncoding leafBits RowBits
  let unary := prodBitEncoding unaryBits RowBits
  let binary := prodBitEncoding binaryBits RowBits
  let tail := sumBitEncoding unary binary
  let cases : Tag → Program (Instruction × List Local) Instruction payload InstructionBits
    | .inl tag => (sumInl leaf tail).comp ((constant payload leafBits tag).fanout choices)
    | .inr (.inl tag) => (sumInr leaf tail).comp
        ((sumInl unary binary).comp ((constant payload unaryBits tag).fanout choices))
    | .inr (.inr tag) => (sumInr leaf tail).comp
        ((sumInr unary binary).comp ((constant payload binaryBits tag).fanout choices))
  exact dispatchFiniteTagProgram TagBits payload InstructionBits cases
    (projectFirst InstructionBits RowBits)

omit [DecidableEq Local] in
private theorem restoreMaskedInstructionProgram_run (tag : Tag) (token : Instruction) (choices : List Local) :
    (restoreMaskedInstructionProgram localBits leafBits unaryBits binaryBits).run (tag, (token, choices)) =
      putInstructionChoices tag choices := by
  unfold restoreMaskedInstructionProgram
  rw [dispatchFiniteTagProgram_run]
  rcases tag with leaf | unary | binary <;> rfl

def maskInstructionProgram : Program (Instruction × List Local) Instruction
    (prodBitEncoding InstructionBits RowBits) InstructionBits := by
  let instruction := projectFirst InstructionBits RowBits
  let split := (splitRecordInstructionProgram localBits leafBits unaryBits binaryBits).comp instruction
  let tag := (projectFirst TagBits RowBits).comp split
  let oldChoices := (projectSecond TagBits RowBits).comp split
  let allowed := projectSecond InstructionBits RowBits
  let filtered := (maskLocalChoicesProgram localBits).comp (oldChoices.fanout allowed)
  exact (restoreMaskedInstructionProgram localBits leafBits unaryBits binaryBits).comp
    (tag.fanout (instruction.fanout filtered))

private theorem maskInstructionProgram_run (token : Instruction) (allowed : List Local) :
    (maskInstructionProgram localBits leafBits unaryBits binaryBits).run (token, allowed) =
      maskInstruction token allowed := by
  simp only [maskInstructionProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, splitRecordInstructionProgram_run, restoreMaskedInstructionProgram_run,
    maskLocalChoicesProgram_run, maskInstruction]

/-- Apply one allowed-symbol row at each postorder position. An absent row
in an arbitrary physical input is read as the empty mask. -/
def maskFixedRecordProgram : Program (List Instruction × List (List Local)) (List Instruction)
    MaskedSourceBits InstructionRowsBits :=
  (mapFramedList (maskInstructionProgram localBits leafBits unaryBits binaryBits)).comp
    (zipFramedListsWithDefault InstructionBits RowBits [])

/-- The mask program applied to a tree's postorder and mask postorder returns the postorder of the
    masked tree. -/
theorem maskFixedRecordProgram_postorder (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) :
    (maskFixedRecordProgram localBits leafBits unaryBits binaryBits).run (tree.postorder, tree.maskPostorder mask) =
      (tree.restrictChoices mask).postorder := by
  rw [maskFixedRecordProgram, Program.comp_run, zipFramedListsWithDefault_eq_zip_of_length_eq _ _ [] _ _ (by simp),
    mapFramedList_run, ← map_zip_mask_postorder tree mask]
  apply List.map_congr_left
  intro pair _
  exact maskInstructionProgram_run localBits leafBits unaryBits binaryBits pair.1 pair.2

variable (F : ExactFieldPresentation) [Fintype Local] {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

/-- Exact completion search under masks paid by the same physical source word. -/
def fixedTableMaskedWitnessProgram : Program (List Instruction × List (List Local)) (Option (List Local))
    MaskedSourceBits (optionBitEncoding RowBits) :=
  (fixedTableCompletionWitnessProgram F localBits leafBits unaryBits binaryBits tables root).comp
    (maskFixedRecordProgram localBits leafBits unaryBits binaryBits)

/-- If the masked witness program returns a word, that word is the completion word of an allowed
    completion with nonzero root value. -/
theorem fixedTableMaskedWitnessProgram_some (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) {word : List Local}
    (found : (fixedTableMaskedWitnessProgram localBits leafBits unaryBits binaryBits F tables root).run
      (tree.postorder, tree.maskPostorder mask) = some word) :
    ∃ a : tree.Completion, tree.MaskAllows mask a ∧ word = tree.completionWord a ∧
      root (tree.message tables a) ≠ 0 := by
  rw [fixedTableMaskedWitnessProgram, Program.comp_run, maskFixedRecordProgram_postorder] at found
  obtain ⟨a, hword, hvalue⟩ := fixedTableCompletionWitnessProgram_some F localBits leafBits unaryBits binaryBits
    tables root (tree.restrictChoices mask) found
  exact ⟨(tree.liftMaskedCompletion mask a).val, (tree.liftMaskedCompletion mask a).property,
    hword.trans (tree.completionWord_liftMasked mask a).symm, by
      rw [tree.message_liftMasked tables mask a]
      exact hvalue⟩

/-- The masked witness program finds nothing exactly when every allowed completion has root value
    zero. -/
theorem fixedTableMaskedWitnessProgram_none_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) :
    (fixedTableMaskedWitnessProgram localBits leafBits unaryBits binaryBits F tables root).run
      (tree.postorder, tree.maskPostorder mask) = none ↔
      ∀ a : tree.Completion, tree.MaskAllows mask a → root (tree.message tables a) = 0 := by
  rw [fixedTableMaskedWitnessProgram, Program.comp_run, maskFixedRecordProgram_postorder,
    fixedTableCompletionWitnessProgram_none_iff]
  constructor
  · intro zero a ha
    have hmessage := tree.message_liftMasked tables mask (tree.restrictCompletion mask a ha)
    rw [tree.liftMaskedCompletion_restrict] at hmessage
    rw [hmessage]
    exact zero _
  · intro zero a
    rw [← tree.message_liftMasked tables mask a]
    exact zero _ (tree.liftMaskedCompletion mask a).property

end SymPlGH.Record
