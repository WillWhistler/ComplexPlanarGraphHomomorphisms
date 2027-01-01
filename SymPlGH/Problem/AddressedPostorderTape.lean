module

public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Expand an addressed postorder archive

A local instruction is either a literal symbol or a reference
to an earlier row. Preserving symbols and their order works
uniformly for the raw and projector-labelled host tapes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.AddressedPostorder

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Symbol : Type} (symbolBits : BitEncoding Symbol)

abbrev AddressedPostorderTape.N := natBitEncoding
open AddressedPostorderTape
abbrev AddressedPostorderTape.B := boolBitEncoding
local notation "Token" => symbolBits
local notation "Instruction" => sumBitEncoding Token N
local notation "Tape" => listBitEncoding Token
local notation "History" => listBitEncoding Tape
local notation "Row" => listBitEncoding Instruction
local notation "Input" => listBitEncoding Row
local notation "Client" => prodBitEncoding History Instruction

/-- Read a literal symbol or paste the corresponding earlier tape. -/
def readInstruction (read : ℕ → List Symbol) : (Symbol ⊕ ℕ) → List Symbol
  | .inl token => [token]
  | .inr owner => read owner

def resolveInstruction (prior : List (List Symbol)) :
    (Symbol ⊕ ℕ) → List Symbol :=
  readInstruction (fun owner => prior[owner]?.getD [])

def resolveInstructionProgram :
    Program (List (List Symbol) × (Symbol ⊕ ℕ)) (List Symbol) Client Tape := by
  let prior := projectFirst History Instruction
  let instruction := projectSecond History Instruction
  let linked := (twoWaySumProgram (constant Token B false) (constant N B true)).comp instruction
  let literal := (twoWaySumProgram (singletonFramedList Token) (constant N Tape [])).comp instruction
  let owner := (twoWaySumProgram (constant Token N 0) (Program.identity N)).comp instruction
  let saved := (selectFramedListGetD Tape []).comp (owner.fanout prior)
  exact (selectByBool Tape).comp (linked.fanout (saved.fanout literal))

private theorem resolveInstructionProgram_run (prior : List (List Symbol))
    (instruction : (Symbol ⊕ ℕ)) :
    (resolveInstructionProgram symbolBits).run (prior,instruction) = resolveInstruction prior instruction := by
  cases instruction <;>
    simp [resolveInstructionProgram,resolveInstruction,readInstruction]

/-- Read one local contour against the bank of resolved owner tapes. -/
def resolveRowProgram :
    Program (List (List Symbol) × List (Symbol ⊕ ℕ)) (List Symbol)
      (prodBitEncoding History Row) Tape :=
  (flattenFramedList Token).comp (retainedWordRow (resolveInstructionProgram symbolBits))

/-- The resolve program replaces each reference in a row by the earlier postorder it names. -/
theorem resolveRowProgram_run (prior : List (List Symbol))
    (row : List (Symbol ⊕ ℕ)) :
    (resolveRowProgram symbolBits).run (prior,row) =
      row.flatMap (readInstruction (fun owner => prior[owner]?.getD [])) := by
  simp only [resolveRowProgram,Program.comp_run,flattenFramedList_run,retainedWordRow_run,
    resolveInstructionProgram_run,resolveInstruction,List.flatMap]

/-- Append the expansion of a row, with addresses replaced by earlier rows. -/
def appendRow (prior : List (List Symbol)) (row : List (Symbol ⊕ ℕ)) :
    List (List Symbol) :=
  prior ++ [row.flatMap (resolveInstruction prior)]

def appendRowProgram :
    Program (List (List Symbol) × List (Symbol ⊕ ℕ)) (List (List Symbol))
      (prodBitEncoding History Row) History := by
  let prior := projectFirst History Row
  let add := (singletonFramedList Tape).comp (resolveRowProgram symbolBits)
  exact (appendFramedList Tape).comp (prior.fanout add)

private theorem appendRowProgram_run (prior : List (List Symbol))
    (row : List (Symbol ⊕ ℕ)) :
    (appendRowProgram symbolBits).run (prior,row) = appendRow prior row := by
  simp only [appendRowProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    resolveRowProgram_run,singletonFramedList_run,appendFramedList_run,appendRow,
    resolveInstruction]

/-- The expansions of all rows of the archive. -/
def postorders (rows : List (List (Symbol ⊕ ℕ))) : List (List Symbol) :=
  rows.foldl appendRow []

/-- A guarded standard polynomial-time scan of the saved rows. -/
def postordersProgram :
    Program (List (List (Symbol ⊕ ℕ))) (List (List Symbol)) Input History :=
  cappedRecordStackProgram Row Tape (appendRowProgram symbolBits) 24 4

private theorem appendRowProgram_fold (rows : List (List (Symbol ⊕ ℕ))) :
    stateAfter (appendRowProgram symbolBits).run [] rows = postorders rows := by
  unfold stateAfter postorders
  congr 1
  funext prior row
  exact appendRowProgram_run symbolBits prior row

/-- The postorders of a list of rows are a prefix of the postorders of any extension of the list. -/
theorem postorders_prefix (used rest : List (List (Symbol ⊕ ℕ))) :
    postorders used <+: postorders (used ++ rest) := by
  have grows (rows : List (List (Symbol ⊕ ℕ))) (state : List (List Symbol)) :
      state <+: rows.foldl appendRow state := by
    induction rows generalizing state with
    | nil => exact ⟨[],by simp⟩
    | cons row tail prior =>
      exact (show state <+: appendRow state row from List.prefix_append _ _).trans
        (prior (appendRow state row))
  simp only [postorders,List.foldl_append]
  exact grows _ _

/-- There is one postorder per archive row. -/
theorem postorders_length (rows : List (List (Symbol ⊕ ℕ))) :
    (postorders rows).length = rows.length := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton before row prior =>
    simp only [postorders,List.foldl_append,List.foldl_cons,List.foldl_nil,appendRow,
      List.length_append,List.length_singleton]
    exact congrArg (· + 1) prior

/-- Every old read is available in the later prefix at the
same address. -/
theorem postorders_get_before (rows : List (List (Symbol ⊕ ℕ)))
    (clock index : ℕ) (earlier : index < min clock rows.length) :
    (postorders (rows.take clock))[index]? = (postorders rows)[index]? := by
  have before := postorders_prefix (rows.take clock) (rows.drop clock)
  rw [List.take_append_drop] at before
  obtain ⟨tail,printed⟩ := before
  have fits : index < (postorders (rows.take clock)).length := by
    simpa only [postorders_length,List.length_take] using earlier
  rw [← printed,List.getElem?_append_left fits]

/-- The appended tape reads the literal local row once with
its own earlier prefix. -/
theorem postorders_get_row (rows : List (List (Symbol ⊕ ℕ)))
    (i : ℕ) (within : i < rows.length) :
    let prior := postorders (rows.take i)
    (postorders rows)[i]? =
      some (rows[i].flatMap (readInstruction (fun j => prior[j]?.getD []))) := by
  intro prior
  have fits : i < min (i+1) rows.length := lt_min (Nat.lt_succ_self _) within
  rw [← postorders_get_before rows (i+1) i fits,List.take_succ_eq_append_getElem within]
  have showAppend : postorders (rows.take i ++ [rows[i]]) =
      prior ++ [rows[i].flatMap (readInstruction (fun j => prior[j]?.getD []))] := by
    simp only [postorders,List.foldl_append,List.foldl_cons,List.foldl_nil,
      appendRow,prior,resolveInstruction]
  rw [showAppend]
  have length : prior.length = i := by
    simp only [prior,postorders_length,List.length_take,min_eq_left within.le]
  rw [List.getElem?_append_right length.le,length,Nat.sub_self,List.getElem?_cons_zero]

private theorem postorders_originalToken (rows : List (List (Symbol ⊕ ℕ)))
    (tape : List Symbol) (present : tape ∈ postorders rows)
    (token : Symbol) (printed : token ∈ tape) :
    ∃ row ∈ rows, Sum.inl token ∈ row := by
  induction rows using List.reverseRecOn generalizing tape with
  | nil => exact (List.not_mem_nil present).elim
  | append_singleton before row prior =>
    change tape ∈ postorders (before ++ [row]) at present
    rw [postorders,List.foldl_append,List.foldl_cons,List.foldl_nil,appendRow] at present
    have oldRow (tape : List Symbol) (old : tape ∈ postorders before) (atTape : token ∈ tape) :
        ∃ r ∈ before ++ [row], Sum.inl token ∈ r := by
      obtain ⟨r,used,literal⟩ := prior tape old atTape
      exact ⟨r,List.mem_append_left _ used,literal⟩
    rcases List.mem_append.mp present with old | new
    · exact oldRow tape old printed
    · rw [List.mem_singleton.mp new] at printed
      obtain ⟨instruction,part,read⟩ := List.mem_flatMap.mp printed
      cases instruction with
      | inl atToken =>
        have same : token = atToken := List.mem_singleton.mp read
        exact ⟨row,List.mem_append_right _ (List.mem_singleton_self _),same.symm ▸ part⟩
      | inr owner =>
        let priorRows := postorders before
        change token ∈ priorRows[owner]?.getD [] at read
        cases oldAt : priorRows[owner]? with
        | none => rw [oldAt,Option.getD_none] at read; exact (List.not_mem_nil read).elim
        | some earlier =>
          rw [oldAt,Option.getD_some] at read
          exact oldRow earlier (List.mem_of_getElem? oldAt) read

/-- If the original archive bounds each emitted row length,
the guarded fold reads every complete row and preserves its
order. All literal tokens are paid for by their source frames. -/
theorem postordersProgram_exact (rows : List (List (Symbol ⊕ ℕ)))
    (rowBound : ∀ tape ∈ postorders rows, tape.length ≤ ((Input).size rows+1)^2) :
    (postordersProgram symbolBits).run rows = postorders rows := by
  rw [postordersProgram,cappedRecordStackProgram_run_of_prefixBound,
    appendRowProgram_fold]
  intro used rest split
  rw [appendRowProgram_fold]
  let size := (Input).size rows
  have globalRows := length_le_listBitEncodingSize Row rows
  have fitUsed : used.length ≤ size := by
    change rows.length ≤ size at globalRows
    rw [split,List.length_append] at globalRows
    omega
  have tagFit (token : Symbol) (tape : List Symbol)
      (visible : tape ∈ postorders rows) (used : token ∈ tape) : (Token).size token ≤ size := by
    obtain ⟨original,old,atOriginal⟩ := postorders_originalToken rows tape visible token used
    have code := bitEncoding_size_le_listBitEncoding_size_of_mem Instruction original (.inl token) atOriginal
    have packed := bitEncoding_size_le_listBitEncoding_size_of_mem Row rows original old
    change (sumBitEncoding Token N).size (.inl token) ≤ (Row).size original at code
    rw [sumBitEncoding_size_inl] at code
    change (Row).size original ≤ size at packed
    omega
  have rowFit (tape : List Symbol) (present : tape ∈ postorders used) :
      (Tape).size tape ≤ 2*((size+1)^3+1) := by
    have visible : tape ∈ postorders rows :=
      (split ▸ (postorders_prefix used rest)).subset present
    have length := rowBound tape visible
    have bits := listBitEncoding_size_le Token tape size (fun token => tagFit token tape visible)
    rw [pow_succ (size+1) 2]
    exact bits.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right (size+1) length) 1))
  have table := listBitEncoding_size_le Tape (postorders used) (2*((size+1)^3+1)) rowFit
  rw [postorders_length] at table
  have total : (History).size (postorders used) ≤ 2*(size*(2*((size+1)^3+1)+1)+1) :=
    table.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ fitUsed) 1))
  change (History).size (postorders used) ≤ 24*(size+1)^4
  refine total.trans ?_
  nlinarith [Nat.zero_le size,Nat.zero_le (size^2),Nat.zero_le (size^3),Nat.zero_le (size^4)]

end SymPlGH.Record.AddressedPostorder
