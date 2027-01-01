module

public import SymPlGH.Problem.Checkerboard.CheckerboardOwnerTerminalReport
public import SymPlGH.Problem.OwnerWordAddresses
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The two grouped columns in the shared terminal owner tape
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- The terminal read: an addressed word and the terminal receipt. -/
abbrev CheckerboardTerminalRead := AddressedWord × CheckerboardReplayTerminalReceipt

/-- The bit encoding of `CheckerboardTerminalRead`, as pairs of `addressedWordBits` and
    `checkerboardReplayTerminalReceiptBits`. -/
abbrev checkerboardTerminalReadBits : BitEncoding CheckerboardTerminalRead :=
  prodBitEncoding addressedWordBits checkerboardReplayTerminalReceiptBits

/-- The two grouped owner columns. -/
abbrev TerminalOwnerRoots (cols : ℕ) := OwnerColumn cols × OwnerColumn cols

/-- The bit encoding of `TerminalOwnerRoots cols`. -/
abbrev terminalOwnerRootsBits (cols : ℕ) : BitEncoding (TerminalOwnerRoots cols) :=
  prodBitEncoding (ownerColumnBits cols) (ownerColumnBits cols)

abbrev N_checkerboardTerminalOwnerRoots := natBitEncoding
abbrev CheckerboardTerminalOwnerRoots.Numbers := prodBitEncoding N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots
open CheckerboardTerminalOwnerRoots
abbrev CheckerboardTerminalOwnerRoots.Names := listBitEncoding N_checkerboardTerminalOwnerRoots
abbrev CheckerboardTerminalOwnerRoots.Read := checkerboardTerminalReadBits

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols
local notation "BundleBits" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding (BundleBits)
local notation "Column" => ownerColumnBits cols
local notation "Root" => optionBitEncoding (Column)
local notation "Roots" => terminalOwnerRootsBits cols
local notation "Input" => prodBitEncoding Read (Registry)

def checkedTerminalOwnerColumnProgram (c : Fin cols) :
    Program (ℕ × ℕ) (Option (OwnerColumn cols)) Numbers (Root) := by
  let slot := projectFirst N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots
  let bound := projectSecond N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots
  let pair := slot.fanout (constant Numbers (finBitEncoding cols) c)
  let yes := (optionSome (Column)).comp pair
  exact (selectByBool (Root)).comp ((lessThan.comp (slot.fanout bound)).fanout
    (yes.fanout (constant Numbers (Root) none)))

private theorem checkedTerminalOwnerColumnProgram_run (c : Fin cols) (slot bound : ℕ) :
    (checkedTerminalOwnerColumnProgram c).run (slot,bound) =
      if slot < bound then some (slot,c) else none := by
  simp only [checkedTerminalOwnerColumnProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lessThan_run,constant_run,optionSome_run,selectByBool_run,decide_eq_true_eq]

/-- Check the actual word index, then resolve it into the common
owner tape and check that the resolved bundle is occupied. -/
def terminalWordOwnerRootProgram (c : Fin cols) :
    Program ((ℕ × ℕ) × WordOwnerRegistry Kind a w cols) (Option (OwnerColumn cols))
      (prodBitEncoding Numbers (Registry)) (Root) := by
  let args := prodBitEncoding Numbers (Registry)
  let names := (projectFirst Names (Rows)).comp (projectSecond Numbers (Registry))
  let count := (lengthFramedList (BundleBits)).comp
    ((projectSecond Names (Rows)).comp (projectSecond Numbers (Registry)))
  let word := (projectFirst N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots).comp (projectFirst Numbers (Registry))
  let length := (projectSecond N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots).comp (projectFirst Numbers (Registry))
  let saved := (selectOptionalFramedList N_checkerboardTerminalOwnerRoots).comp (word.fanout names)
  let located := (bindOptionWithRetained (checkedTerminalOwnerColumnProgram c) 0).comp (saved.fanout count)
  let within := lessThan.comp (word.fanout length)
  exact (selectByBool (Root)).comp (within.fanout (located.fanout (constant args (Root) none)))

/-- For a word below the length, the terminal owner root is the registry slot of the word paired
    with the column `c`, provided that slot is below the length of `registry.2`; in every other
    case it is `none`. -/
theorem terminalWordOwnerRootProgram_run (c : Fin cols) (word length : ℕ)
    (registry : WordOwnerRegistry Kind a w cols) :
    (terminalWordOwnerRootProgram kindBits c).run ((word,length),registry) =
      if word < length then registry.1[word]?.bind
        (fun slot => if slot < registry.2.length then some (slot,c) else none) else none := by
  simp only [terminalWordOwnerRootProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lengthFramedList_run,selectOptionalFramedList_run,bindOptionWithRetained_run,checkedTerminalOwnerColumnProgram_run,
    lessThan_run,selectByBool_run,decide_eq_true_eq,constant_run]

/-- The owner root of a word is found exactly when the word is in range, the registry stores its
    root, the root is in range, and the column matches. -/
theorem terminalWordOwnerRootProgram_some_iff (c : Fin cols) (word length : ℕ)
    (registry : WordOwnerRegistry Kind a w cols) (root : OwnerColumn cols) :
    (terminalWordOwnerRootProgram kindBits c).run ((word,length),registry) = some root ↔
      word < length ∧ registry.1[word]? = some root.1 ∧ root.1 < registry.2.length ∧ root.2 = c := by
  rw [terminalWordOwnerRootProgram_run]
  by_cases within : word < length
  · rw [ite_eq_left within]
    constructor
    · intro chosen
      obtain ⟨slot,lookup,read⟩ := Option.bind_eq_some_iff.mp chosen
      by_cases fits : slot < registry.2.length
      · rw [ite_eq_left fits,Option.some.injEq] at read
        exact ⟨within,congrArg (fun r : OwnerColumn cols => some r.1) read ▸ lookup,
          (congrArg Prod.fst read) ▸ fits,(congrArg Prod.snd read).symm⟩
      · rw [ite_eq_right fits] at read
        cases read
    · rintro ⟨_,lookup,fits,column⟩
      rw [lookup,Option.bind_some,ite_eq_left fits]
      exact congrArg some (Prod.ext rfl column.symm)
  · simp [within]

abbrev hostBits := listBitEncoding archivedHostTokenBits
abbrev paidBits := prodBitEncoding Names hostBits
abbrev receiptTailBits := prodBitEncoding Numbers paidBits

def groupedTerminalWordsProgram : Program CheckerboardTerminalRead (ℕ × ℕ) Read Numbers :=
  (projectFirst Numbers paidBits).comp ((projectSecond N_checkerboardTerminalOwnerRoots receiptTailBits).comp
    (projectSecond addressedWordBits checkerboardReplayTerminalReceiptBits))

set_option maxRecDepth 2300 in
def terminalOwnerShoreRootProgram (shore : Bool) (column : Fin cols) :
    Program (CheckerboardTerminalRead × WordOwnerRegistry Kind a w cols) (Option (OwnerColumn cols)) (Input)
        (Root) := by
  let report := projectFirst Read (Registry)
  let dag := (projectFirst addressedWordBits checkerboardReplayTerminalReceiptBits).comp report
  let n := (lengthFramedList addressedWordRowBits).comp dag
  let root := ((if shore then projectSecond N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots else projectFirst N_checkerboardTerminalOwnerRoots N_checkerboardTerminalOwnerRoots).comp groupedTerminalWordsProgram).comp report
  exact (terminalWordOwnerRootProgram kindBits column).comp
    ((root.fanout n).fanout (projectSecond Read (Registry)))

/-- The shore root program reads the owner root of the terminal word on the given shore. -/
theorem terminalOwnerShoreRootProgram_run (shore : Bool) (column : Fin cols) (input : CheckerboardTerminalRead)
    (registry : WordOwnerRegistry Kind a w cols) :
    (terminalOwnerShoreRootProgram kindBits shore column).run (input,registry) =
      (terminalWordOwnerRootProgram kindBits column).run
        ((if shore then input.2.2.1.2 else input.2.2.1.1,input.1.length),registry) := by
  cases shore <;> rfl

/-- Resolve both printed roots on the one shared tape. Either
missing word or missing owner aborts the pair. -/
def checkerboardTerminalOwnerRootsProgram (left right : Fin cols) :
    Program (CheckerboardTerminalRead × WordOwnerRegistry Kind a w cols) (Option (TerminalOwnerRoots cols))
      (Input) (optionBitEncoding (Roots)) := by
  let L := terminalOwnerShoreRootProgram (a := a) (w := w) kindBits false left
  let R := terminalOwnerShoreRootProgram (a := a) (w := w) kindBits true right
  exact followWithOptionalWrite L (R.comp (projectSecond (Column) (Input))) (0,left) (0,right)

/-- The terminal owner roots program reads the owner roots of both terminal words. -/
theorem checkerboardTerminalOwnerRootsProgram_run (left right : Fin cols) (input : CheckerboardTerminalRead)
    (registry : WordOwnerRegistry Kind a w cols) :
    (checkerboardTerminalOwnerRootsProgram kindBits left right).run (input,registry) =
      ((terminalWordOwnerRootProgram kindBits left).run ((input.2.2.1.1,input.1.length),registry)).bind
        (fun l => ((terminalWordOwnerRootProgram kindBits right).run ((input.2.2.1.2,input.1.length),registry)).map
          (fun r => (l,r))) := by
  simp only [checkerboardTerminalOwnerRootsProgram,followWithOptionalWrite_run,terminalOwnerShoreRootProgram_run,
    Program.comp_run,projectSecond_run,Bool.false_eq_true,ite_false,ite_true]

/-- A successful read gives the literal physical word and the
occupied column on the common tape. -/
def TerminalOwnerRootAt (input : CheckerboardTerminalRead) (registry : WordOwnerRegistry Kind a w cols)
    (word : ℕ) (column : Fin cols) (root : OwnerColumn cols) : Prop :=
  word < input.1.length ∧ registry.1[word]? = some root.1 ∧ root.1 < registry.2.length ∧ root.2 = column

/-- The terminal owner roots program succeeds exactly when both terminal words have owner roots in
    the registry. -/
theorem checkerboardTerminalOwnerRootsProgram_some_iff {left right : Fin cols} {input : CheckerboardTerminalRead}
    {registry : WordOwnerRegistry Kind a w cols} {roots : TerminalOwnerRoots cols} :
    (checkerboardTerminalOwnerRootsProgram kindBits left right).run (input,registry) = some roots ↔
      TerminalOwnerRootAt input registry input.2.2.1.1 left roots.1 ∧
      TerminalOwnerRootAt input registry input.2.2.1.2 right roots.2 := by
  rw [checkerboardTerminalOwnerRootsProgram_run]
  constructor
  · intro read
    obtain ⟨l,atLeft,atRight⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,atRight,same⟩ := Option.map_eq_some_iff.mp atRight
    rw [← same]
    exact ⟨(terminalWordOwnerRootProgram_some_iff _ _ _ _ _ _).1 atLeft,
      (terminalWordOwnerRootProgram_some_iff _ _ _ _ _ _).1 atRight⟩
  · rintro ⟨atLeft,atRight⟩
    rw [(terminalWordOwnerRootProgram_some_iff _ _ _ _ _ _).2 atLeft,Option.bind_some,
      (terminalWordOwnerRootProgram_some_iff _ _ _ _ _ _).2 atRight,Option.map_some]

/-- The address of a terminal owner root lies in the registry. -/
theorem TerminalOwnerRootAt.address_lt {input : CheckerboardTerminalRead} {registry : WordOwnerRegistry Kind a w cols}
    {word : ℕ} {column : Fin cols} {root : OwnerColumn cols}
        (read : TerminalOwnerRootAt input registry word column root) :
    ownerColumnAddress root < registry.2.length*cols := by
  simpa only [ownerColumnAddress,Nat.add_zero] using
    (ownerColumnAddress_lt_iff root (registry.2.length,⟨0,Nat.zero_lt_of_lt column.isLt⟩)).2 (Or.inl read.2.2.1)

/-- For a registry matching the input whose slots are live and with both terminal positions in
    range, the terminal owner roots program returns roots that are the owner roots at the left and
    right terminals. -/
theorem checkerboardTerminalOwnerRootsProgram_atRegisteredWords (left right : Fin cols)
    (input : CheckerboardTerminalRead) (registry : WordOwnerRegistry Kind a w cols)
    (length : registry.1.length = input.1.length)
    (live : ∀ slot ∈ registry.1, slot < registry.2.length)
    (onLeft : input.2.2.1.1 < input.1.length) (onRight : input.2.2.1.2 < input.1.length) :
    ∃ roots : TerminalOwnerRoots cols,
      (checkerboardTerminalOwnerRootsProgram kindBits left right).run (input,registry) = some roots ∧
      TerminalOwnerRootAt input registry input.2.2.1.1 left roots.1 ∧
      TerminalOwnerRootAt input registry input.2.2.1.2 right roots.2 := by
  have atWord (word : ℕ) (inside : word < input.1.length) (c : Fin cols) :
      ∃ root, TerminalOwnerRootAt input registry word c root := by
    have fits : word < registry.1.length := length.symm ▸ inside
    let root : OwnerColumn cols := (registry.1[word],c)
    have named : registry.1[word]? = some root.1 := List.getElem?_eq_getElem fits
    exact ⟨root,inside,named,live root.1 (List.mem_of_getElem? named),rfl⟩
  obtain ⟨l,lRead⟩ := atWord _ onLeft left
  obtain ⟨r,rRead⟩ := atWord _ onRight right
  exact ⟨(l,r),(checkerboardTerminalOwnerRootsProgram_some_iff kindBits).2 ⟨lRead,rRead⟩,lRead,rRead⟩

end SymPlGH.Record
