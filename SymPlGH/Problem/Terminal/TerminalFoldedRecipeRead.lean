module

public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalOwnerRoots
public import SymPlGH.Problem.Folded.FoldedSubdivisionLeafRead

/-!
# Resolve the retained old-only recipes on the terminal tape

Original atlas leaves retain their original keys. A subdivision cup
reads both directed words from the same registry as the grouped roots.
A detached coefficient reads its own COPY bundle directly.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The measured forward/backward words and their two raw bundle addresses. -/
abbrev TerminalFoldedCupRead := FoldedSubdivisionCupWords × (ℕ × ℕ)

/-- The bit encoding of `TerminalFoldedCupRead`. -/
abbrev terminalFoldedCupReadBits : BitEncoding TerminalFoldedCupRead :=
  prodBitEncoding foldedSubdivisionCupWordsBits (prodBitEncoding natBitEncoding natBitEncoding)

/-- A terminal folded recipe: an owner handle, a cup read, or a recipe body entry. -/
abbrev TerminalFoldedRecipe := (ℕ ⊕ TerminalFoldedCupRead) ⊕ FoldedOwnerRecipeBodyEntry

/-- The bit encoding of `TerminalFoldedRecipe`. -/
abbrev terminalFoldedRecipeBits : BitEncoding TerminalFoldedRecipe :=
  sumBitEncoding (sumBitEncoding natBitEncoding terminalFoldedCupReadBits) foldedOwnerRecipeBodyEntryBits

abbrev N_terminalFoldedRecipeRead := natBitEncoding
abbrev B_terminalFoldedRecipeRead := boolBitEncoding
abbrev CupWords := foldedSubdivisionCupWordsBits
abbrev CupRead := terminalFoldedCupReadBits
abbrev TerminalFoldedRecipeRead.Catalogue := prodBitEncoding N_terminalFoldedRecipeRead (listBitEncoding (optionBitEncoding CupWords))
open TerminalFoldedRecipeRead
abbrev TerminalFoldedRecipeRead.Recipe := foldedOwnerRecipeEntryBits
abbrev Body_terminalFoldedRecipeRead := foldedOwnerRecipeBodyEntryBits
abbrev TerminalFoldedRecipeRead.Leaf := sumBitEncoding N_terminalFoldedRecipeRead CupRead
abbrev TerminalFoldedRecipeRead.Reply := optionBitEncoding terminalFoldedRecipeBits

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Context" => prodBitEncoding N_terminalFoldedRecipeRead (Registry)
local notation "Column" => ownerColumnBits cols
local notation "Raw" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "RawRows" => listBitEncoding (Raw)
local notation "Addresses" => listBitEncoding N_terminalFoldedRecipeRead
local notation "Input" => prodBitEncoding Recipe (prodBitEncoding Catalogue (Context))

/-- Check the registered address of a directed cup word. -/
def terminalFoldedCupAddress (wordLength : ℕ) (registry : WordOwnerRegistry Kind a w cols) (word : ℕ) : Option ℕ :=
  if word < wordLength then registry.1[word]?.filter (fun slot => slot < registry.2.length) else none

def terminalCupReadProgram (column : Fin cols) :
    Program (FoldedSubdivisionCupWords × (ℕ × WordOwnerRegistry Kind a w cols))
      (Option TerminalFoldedCupRead) (prodBitEncoding CupWords (Context)) (optionBitEncoding CupRead) := by
  let input := prodBitEncoding CupWords (Context)
  let words := projectFirst CupWords (Context)
  let context := projectSecond CupWords (Context)
  let length := (projectFirst N_terminalFoldedRecipeRead (Registry)).comp context
  let book := (projectSecond N_terminalFoldedRecipeRead (Registry)).comp context
  let read (which : Program FoldedSubdivisionCupWords ℕ CupWords N_terminalFoldedRecipeRead) :=
    (mapOptionProgram (projectFirst N_terminalFoldedRecipeRead (finBitEncoding cols)) (0,column)).comp
      ((terminalWordOwnerRootProgram kindBits column).comp (((which.comp words).fanout length).fanout book))
  let l := read (projectFirst N_terminalFoldedRecipeRead N_terminalFoldedRecipeRead)
  let r := (read (projectSecond N_terminalFoldedRecipeRead N_terminalFoldedRecipeRead)).comp (projectSecond N_terminalFoldedRecipeRead input)
  let ordered := followWithOptionalWrite l r 0 0
  let attach := projectSecond (prodBitEncoding N_terminalFoldedRecipeRead N_terminalFoldedRecipeRead) CupRead
  let pair := ((projectSecond (prodBitEncoding N_terminalFoldedRecipeRead N_terminalFoldedRecipeRead) CupWords).fanout
    (projectFirst (prodBitEncoding N_terminalFoldedRecipeRead N_terminalFoldedRecipeRead) CupWords))
  exact (mapOptionProgram attach ((0,0),(0,0),(0,0))).comp
    ((mapOptionWithRetained pair (0,0)).comp (ordered.fanout words))

private theorem terminalCupReadProgram_run (column : Fin cols) (words : FoldedSubdivisionCupWords)
    (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) :
    (terminalCupReadProgram kindBits column).run (words,n,registry) =
      (terminalFoldedCupAddress n registry words.1).bind (fun forward =>
        (terminalFoldedCupAddress n registry words.2).map (fun backward => (words,forward,backward))) := by
  have read (word : ℕ) :
      ((terminalWordOwnerRootProgram kindBits column).run ((word,n),registry)).map Prod.fst =
        terminalFoldedCupAddress n registry word := by
    rw [terminalWordOwnerRootProgram_run,terminalFoldedCupAddress]
    split
    · cases registry.1[word]? with
      | none => rfl
      | some slot =>
        by_cases live : slot < registry.2.length <;> simp [Option.filter,live]
    · rfl
  have project : (projectFirst N_terminalFoldedRecipeRead (finBitEncoding cols)).run = (@Prod.fst ℕ (Fin cols)) := by
    funext p
    rfl
  simp only [terminalCupReadProgram,Program.comp_run,Program.fanout_run,mapOptionProgram_run,
    mapOptionWithRetained_run,followWithOptionalWrite_run,project,projectFirst_run,projectSecond_run,read]
  rcases terminalFoldedCupAddress n registry words.1 with _ | forward
  · rfl
  · cases terminalFoldedCupAddress n registry words.2 <;> rfl

/-- Bind a stored atlas/cup, compound, or detached recipe. An absent
cup catalogue entry stays vacant at its archive index. -/
def terminalFoldedRecipe (catalogue : ℕ × List (Option FoldedSubdivisionCupWords))
    (n : ℕ) (registry : WordOwnerRegistry Kind a w cols) : FoldedOwnerRecipeEntry → Option TerminalFoldedRecipe
  | .inl key =>
    (foldedSubdivisionLeafReadProgram.run (catalogue,key)).bind fun item =>
      match item with
      | .inl atlas => some (.inl (.inl atlas))
      | .inr words => (terminalFoldedCupAddress n registry words.1).bind (fun forward =>
          (terminalFoldedCupAddress n registry words.2).map (fun backward => .inl (.inr (words,forward,backward))))
  | .inr (.inl row) => some (.inr (.inl row))
  | .inr (.inr (.inl row)) => some (.inr (.inr (.inl row)))
  | .inr (.inr (.inr row)) => if row.1.2.1 < registry.2.length then some (.inr (.inr (.inr row))) else none

def terminalFoldedLeafProgram (column : Fin cols) :
    Program (ℕ × ((ℕ × List (Option FoldedSubdivisionCupWords)) × (ℕ × WordOwnerRegistry Kind a w cols)))
      (Option TerminalFoldedRecipe) (prodBitEncoding N_terminalFoldedRecipeRead (prodBitEncoding Catalogue (Context))) Reply := by
  let tail := prodBitEncoding Catalogue (Context)
  let atlas := projectFirst N_terminalFoldedRecipeRead tail
  let context := projectSecond N_terminalFoldedRecipeRead tail
  let catalogue := (projectFirst Catalogue (Context)).comp context
  let pair := (projectSecond Catalogue (Context)).comp context
  let names := sumBitEncoding N_terminalFoldedRecipeRead CupWords
  let decoded := foldedSubdivisionLeafReadProgram.comp (catalogue.fanout atlas)
  let src := prodBitEncoding names (Context)
  let item := projectFirst names (Context)
  let isAtlas := (twoWaySumProgram (constant N_terminalFoldedRecipeRead B_terminalFoldedRecipeRead true) (constant CupWords B_terminalFoldedRecipeRead false)).comp item
  let emit := (sumInl Leaf Body_terminalFoldedRecipeRead).comp (sumInl N_terminalFoldedRecipeRead CupRead)
  let original := (optionSome terminalFoldedRecipeBits).comp
    (emit.comp ((twoWaySumProgram (Program.identity N_terminalFoldedRecipeRead) (constant CupWords N_terminalFoldedRecipeRead 0)).comp item))
  let signed := (twoWaySumProgram (constant N_terminalFoldedRecipeRead CupWords (0,0)) (Program.identity CupWords)).comp item
  let read := (terminalCupReadProgram kindBits column).comp (signed.fanout (projectSecond names (Context)))
  let other := (mapOptionProgram ((sumInl Leaf Body_terminalFoldedRecipeRead).comp (sumInr N_terminalFoldedRecipeRead CupRead)) ((0,0),0,0)).comp read
  let resolved : Program _ _ src Reply := (selectByBool Reply).comp (isAtlas.fanout (original.fanout other))
  exact (bindOptionWithRetained resolved (.inl 0)).comp (decoded.fanout pair)

private theorem terminalFoldedLeafProgram_run (column : Fin cols)
    (catalogue : ℕ × List (Option FoldedSubdivisionCupWords)) (n : ℕ)
    (registry : WordOwnerRegistry Kind a w cols) (key : ℕ) :
    (terminalFoldedLeafProgram kindBits column).run (key,catalogue,n,registry) =
      terminalFoldedRecipe catalogue n registry (.inl key) := by
  simp only [terminalFoldedLeafProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    bindOptionWithRetained_run,terminalFoldedRecipe]
  rcases foldedSubdivisionLeafReadProgram.run (catalogue,key) with _ | (atlas | words)
  · rfl
  · rfl
  · simp only [Option.bind_some,twoWaySumProgram_run_inr,constant_run,Program.identity_run,selectByBool_run,
      Bool.false_eq_true,ite_false,terminalCupReadProgram_run,mapOptionProgram_run,sumInl_run]
    rcases terminalFoldedCupAddress n registry words.1 with _ | forward
    · rfl
    · cases terminalFoldedCupAddress n registry words.2 <;> rfl

def terminalFoldedBodyProgram :
    Program (FoldedOwnerRecipeBodyEntry × (ℕ × WordOwnerRegistry Kind a w cols))
      (Option TerminalFoldedRecipe) (prodBitEncoding Body_terminalFoldedRecipeRead (Context)) Reply := by
  let input := prodBitEncoding Body_terminalFoldedRecipeRead (Context)
  let folded := foldedOwnerRecipeRowBits
  let region := foldedRegionOwnerRecipeRowBits
  let detached := detachedOwnerRecipeRowBits
  let entry := projectFirst Body_terminalFoldedRecipeRead (Context)
  let root := (projectFirst N_terminalFoldedRecipeRead (prodBitEncoding Addresses Addresses)).comp
    (projectSecond blackLeafDetachedOwnerReceiptBits (prodBitEncoding N_terminalFoldedRecipeRead (prodBitEncoding Addresses Addresses)))
  let rootAddress := root.comp (projectFirst blackLeafDetachedRecordRootBits foldedOwnerVacuumRowBits)
  let atRule := (twoWaySumProgram (constant folded N_terminalFoldedRecipeRead 0)
    (twoWaySumProgram (constant region N_terminalFoldedRecipeRead 0) rootAddress)).comp entry
  let registry := (projectSecond N_terminalFoldedRecipeRead (Registry)).comp (projectSecond Body_terminalFoldedRecipeRead (Context))
  let limit := (lengthFramedList (Raw)).comp ((projectSecond (Addresses) (RawRows)).comp registry)
  let valid := lessThan.comp (atRule.fanout limit)
  let isDetached := (twoWaySumProgram (constant folded B_terminalFoldedRecipeRead false)
    (twoWaySumProgram (constant region B_terminalFoldedRecipeRead false) (constant detached B_terminalFoldedRecipeRead true))).comp entry
  let success := (selectByBool B_terminalFoldedRecipeRead).comp (isDetached.fanout (valid.fanout (constant input B_terminalFoldedRecipeRead true)))
  let keep := (optionSome terminalFoldedRecipeBits).comp ((sumInr Leaf Body_terminalFoldedRecipeRead).comp entry)
  exact (selectByBool Reply).comp (success.fanout (keep.fanout (constant input Reply none)))

private theorem terminalFoldedBodyProgram_run (row : FoldedOwnerRecipeBodyEntry) (n : ℕ)
    (registry : WordOwnerRegistry Kind a w cols) (catalogue : ℕ × List (Option FoldedSubdivisionCupWords)) :
    (terminalFoldedBodyProgram kindBits).run (row, n, registry) =
        terminalFoldedRecipe catalogue n registry (.inr row) := by
  rcases row with _ | (_ | _)
  all_goals simp only [terminalFoldedBodyProgram,terminalFoldedRecipe,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,twoWaySumProgram_run_inl,twoWaySumProgram_run_inr,constant_run,
    selectByBool_run,lengthFramedList_run,lessThan_run,decide_eq_true_eq,optionSome_run,sumInr_run,
    Bool.false_eq_true,ite_false,ite_true]

/-- The polynomial-time program sending `(row,catalogue,n,registry)` to `terminalFoldedRecipe
    catalogue n registry row`. -/
def terminalFoldedRecipeProgram (column : Fin cols) :
    Program (FoldedOwnerRecipeEntry × ((ℕ × List (Option FoldedSubdivisionCupWords)) ×
      (ℕ × WordOwnerRegistry Kind a w cols))) (Option TerminalFoldedRecipe) (Input) Reply := by
  let tail := prodBitEncoding Catalogue (Context)
  let row := projectFirst Recipe tail
  let context := projectSecond Recipe tail
  let atlas := (twoWaySumProgram (Program.identity N_terminalFoldedRecipeRead) (constant Body_terminalFoldedRecipeRead N_terminalFoldedRecipeRead 0)).comp row
  let compound := (twoWaySumProgram (constant N_terminalFoldedRecipeRead Body_terminalFoldedRecipeRead (.inr (.inr ((((0,false),0,0,0),0,[],[]),none,none))))
    (Program.identity Body_terminalFoldedRecipeRead)).comp row
  let isLeaf := (twoWaySumProgram (constant N_terminalFoldedRecipeRead B_terminalFoldedRecipeRead true) (constant Body_terminalFoldedRecipeRead B_terminalFoldedRecipeRead false)).comp row
  let leaf := (terminalFoldedLeafProgram kindBits column).comp (atlas.fanout context)
  let body := (terminalFoldedBodyProgram kindBits).comp (compound.fanout
      ((projectSecond Catalogue (Context)).comp context))
  exact (selectByBool Reply).comp (isLeaf.fanout (leaf.fanout body))

/-- The terminal folded recipe program computes the terminal folded recipe of a row. -/
theorem terminalFoldedRecipeProgram_run (column : Fin cols) (row : FoldedOwnerRecipeEntry)
    (catalogue : ℕ × List (Option FoldedSubdivisionCupWords)) (n : ℕ)
    (registry : WordOwnerRegistry Kind a w cols) :
    (terminalFoldedRecipeProgram kindBits column).run (row,catalogue,n,registry) =
      terminalFoldedRecipe catalogue n registry row := by
  rcases row with _ | _
  all_goals simp only [terminalFoldedRecipeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,twoWaySumProgram_run_inl,twoWaySumProgram_run_inr,constant_run,selectByBool_run,
    terminalFoldedLeafProgram_run,Program.identity_run,
    Bool.false_eq_true,ite_false,ite_true]
  exact terminalFoldedBodyProgram_run kindBits _ n registry catalogue

end SymPlGH.Record
