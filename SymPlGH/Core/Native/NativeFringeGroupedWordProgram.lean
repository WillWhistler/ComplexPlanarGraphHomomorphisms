module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Compile the grouped fringe word in the old table

The empty word is the fixed initial root. Each member of one
group adds one concatenation with an already recorded operand.
Reading the resulting root preserves the displayed order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NativeFringeGroupedWordProgram.N := natBitEncoding
open NativeFringeGroupedWordProgram
abbrev NativeFringeGroupedWordProgram.Name := optionBitEncoding (prodBitEncoding N boolBitEncoding)
abbrev NativeFringeGroupedWordProgram.B := boolBitEncoding
abbrev NativeFringeGroupedWordProgram.Roots := listBitEncoding N

/-- The state of the grouped-word compiler: an addressed word and a counter. -/
abbrev GroupedWordState := AddressedWord × ℕ
/-- The bit encoding of grouped-word states. -/
abbrev groupedWordStateBits : BitEncoding GroupedWordState := prodBitEncoding addressedWordBits N
/-- The bit encoding of grouped-word inputs: a state and a list of roots. -/
abbrev groupedWordInputBits := prodBitEncoding groupedWordStateBits Roots

abbrev NativeFringeGroupedWordProgram.Input := prodBitEncoding groupedWordStateBits N

/-- Add one concatenation to the same addressed word table. -/
def groupedWordConsProgram : Program (GroupedWordState × ℕ) GroupedWordState Input groupedWordStateBits := by
  let state := projectFirst groupedWordStateBits N
  let words := (projectFirst addressedWordBits N).comp state
  let old := (projectSecond addressedWordBits N).comp state
  let member := projectSecond groupedWordStateBits N
  let opcode := (constant Input B true).fanout ((constant Input B false).fanout (member.fanout old))
  let row := (constant Input Name none).fanout opcode
  let singleton := (singletonFramedList addressedWordRowBits).comp row
  let next := (lengthFramedList addressedWordRowBits).comp words
  exact ((appendFramedList addressedWordRowBits).comp (words.fanout singleton)).fanout next

/-- The cons program appends to the addressed word a concatenation node of the member and the old
    word. -/
theorem groupedWordConsProgram_run (words : AddressedWord) (old member : ℕ) :
    groupedWordConsProgram.run ((words,old),member) =
      (words ++ [(WordNode.cat member old : WordNode ℕ ℕ).addressedRow],words.length) := rfl

namespace WordDag

variable {n : ℕ} (d : WordDag ℕ n) (empty : Fin n)

/-- Keep the original reads and group the supplied roots in
their displayed order, followed by the chosen ending root. -/
def groupedRoot : List (Fin n) → (ext : Extension d) × Fin ext.size
  | [] => ⟨Extension.initial d,empty⟩
  | i :: rest =>
    let tail := groupedRoot rest
    ⟨tail.1.push (.cat (i.castLE tail.1.grows) tail.2),Fin.last tail.1.size⟩

/-- Building the grouped root adds one node per root to the word table. -/
theorem groupedRoot_size (roots : List (Fin n)) : (d.groupedRoot empty roots).1.size = n+roots.length := by
  induction roots with
  | nil => rfl
  | cons i tail ih => simp only [groupedRoot,Extension.push,ih,List.length_cons,Nat.add_succ]

/-- Grouping the root keeps the names of the addressed word. -/
theorem groupedRoot_names (roots : List (Fin n)) :
    (d.groupedRoot empty roots).1.dag.addressedWord.filterMap Prod.fst = d.addressedWord.filterMap Prod.fst := by
  induction roots with
  | nil => rfl
  | cons i tail ih =>
    simp only [groupedRoot,Extension.push,addressedWord_push,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,WordNode.map,WordNode.addressedRow,List.append_nil]
    exact ih

/-- Running the grouped word cons program over the reversed roots from the addressed word and empty
    slot gives the addressed word and slot of the grouped root. -/
theorem groupedRoot_table (roots : List (Fin n)) :
    let out := d.groupedRoot empty roots
    stateAfter groupedWordConsProgram.run (d.addressedWord,empty.val) (roots.reverse.map Fin.val) =
      (out.1.dag.addressedWord,out.2.val) := by
  induction roots with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,stateAfter_append_singleton,ih,
      groupedWordConsProgram_run,groupedRoot,Extension.push,addressedWord_push,addressedWord_length,WordNode.map,
      Fin.val_last,Fin.val_castLE]

end WordDag

/-- Process the member roots in reverse to build their
right-associated word from the fixed end. -/
def groupedWordProgram : Program (GroupedWordState × List ℕ) GroupedWordState groupedWordInputBits
    groupedWordStateBits :=
  let budget := physicalMonomialBudget groupedWordInputBits 512 2
  let initial := projectFirst groupedWordStateBits Roots
  let tape := (reverseFramedList N).comp (projectSecond groupedWordStateBits Roots)
  let fold := cappedThreadFold groupedWordStateBits N groupedWordConsProgram ([],0)
  (projectSecond unaryNatBitEncoding groupedWordStateBits).comp (fold.comp ((budget.fanout initial).fanout tape))

private theorem represented_roots {n : ℕ} (used : List ℕ) (fit : ∀ a ∈ used, a < n) :
    ∃ roots : List (Fin n), roots.reverse.map Fin.val = used := by
  have forwards : ∀ values : List ℕ, (∀ a ∈ values, a < n) → ∃ typed : List (Fin n), typed.map Fin.val = values := by
    intro values
    induction values with
    | nil => intros; exact ⟨[],rfl⟩
    | cons a more ih =>
      intro valid
      obtain ⟨tail,row⟩ := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
      exact ⟨⟨a,valid a List.mem_cons_self⟩ :: tail,by simp only [List.map_cons,row]⟩
  obtain ⟨reverse,tape⟩ := forwards used.reverse (fun a live => fit a (List.mem_reverse.mp live))
  exact ⟨reverse,by rw [List.map_reverse,tape,List.reverse_reverse]⟩

/-- A chronological prefix writes one node for each processed
member, preserving the original letter names and chart handles. -/
theorem WordDag.groupedWordPrefix_size {n : ℕ} (d : WordDag ℕ n) (empty : Fin n) (roots : List (Fin n))
    (used rest : List ℕ) (split : roots.reverse.map Fin.val = used ++ rest) :
    groupedWordStateBits.size (stateAfter groupedWordConsProgram.run (d.addressedWord,empty.val) used) ≤
      512*(groupedWordInputBits.size ((d.addressedWord,empty.val),roots.map Fin.val)+1)^2 := by
  let size := groupedWordInputBits.size ((d.addressedWord,empty.val),roots.map Fin.val)
  let room := size + 1
  have positive : 1 ≤ room := by omega
  have sourceSize : size = 2*(2*addressedWordBits.size d.addressedWord + 1 + N.size empty.val)
      + 1 + Roots.size (roots.map Fin.val) := by
    simp only [size,groupedWordStateBits,prodBitEncoding_size]
  have inputRows : addressedWordBits.size d.addressedWord ≤ size := by omega
  have inputWidth : n ≤ size := by
    have h := length_le_listBitEncodingSize addressedWordRowBits d.addressedWord
    rw [addressedWord_length] at h
    exact h.trans inputRows
  have movesSize : used.length ≤ size := by
    have h := length_le_listBitEncodingSize N (roots.map Fin.val)
    change (roots.map Fin.val).length ≤ Roots.size (roots.map Fin.val) at h
    have count := congrArg List.length split
    simp only [List.length_map,List.length_reverse,List.length_append] at h count
    omega
  have fits (a : ℕ) (inUsed : a ∈ used) : a < n := by
    have there : a ∈ roots.reverse.map Fin.val := split.symm ▸ List.mem_append_left _ inUsed
    obtain ⟨typed,_,rfl⟩ := List.mem_map.mp there
    exact typed.isLt
  obtain ⟨visited,usedRead⟩ := represented_roots used fits
  let out := d.groupedRoot empty visited
  have count : visited.length = used.length := by simpa only [List.length_map,List.length_reverse] using congrArg List.length usedRead
  have width : out.1.size ≤ 2*room := by
    change (d.groupedRoot empty visited).1.size ≤ _
    rw [d.groupedRoot_size empty, count]
    omega
  have marks := d.groupedRoot_names empty visited
  have original (row : AddressedWordRow) (member : row ∈ out.1.dag.addressedWord) : Name.size row.1 ≤ room := by
    cases read : row.1 with
    | none => simpa only [Name,optionBitEncoding_size_none] using positive
    | some name =>
      have kept : name ∈ out.1.dag.addressedWord.filterMap Prod.fst := List.mem_filterMap.mpr ⟨row,member,read⟩
      rw [show out.1.dag.addressedWord.filterMap Prod.fst = _ from marks] at kept
      obtain ⟨old,listed,label⟩ := List.mem_filterMap.mp kept
      have cost := bitEncoding_size_le_listBitEncoding_size_of_mem addressedWordRowBits d.addressedWord old listed
      have nameCost : Name.size old.1 ≤ addressedWordRowBits.size old := by
        rw [show addressedWordRowBits = prodBitEncoding Name WordCursor.cursorRowBits from rfl,prodBitEncoding_size]
        omega
      rw [← label]
      exact ((nameCost.trans cost).trans inputRows).trans (Nat.le_succ _)
  have rows (row : AddressedWordRow) (member : row ∈
      out.1.dag.addressedWord) : addressedWordRowBits.size row ≤ 18*room := by
    have name := original row member
    have table := out.1.dag.addressedWord_rowSize_le member
    change addressedWordRowBits.size row ≤ 2*Name.size row.1+3*out.1.size+10 at table
    omega
  have tableSize : addressedWordBits.size out.1.dag.addressedWord ≤ 78*room^2 := by
    have bound := listBitEncoding_size_le addressedWordRowBits out.1.dag.addressedWord (18*room) rows
    rw [addressedWord_length] at bound
    apply bound.trans
    have product := Nat.mul_le_mul width (show 18*room+1 ≤ 19*room by omega)
    nlinarith
  have rootSize : N.size out.2.val ≤ 2*room := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self _).trans (out.2.isLt.le.trans width)
  rw [← usedRead,d.groupedRoot_table empty visited]
  change groupedWordStateBits.size (out.1.dag.addressedWord,out.2.val) ≤ 512*room^2
  rw [show groupedWordStateBits = prodBitEncoding addressedWordBits N from rfl,prodBitEncoding_size]
  nlinarith

/-- The costed compiler writes exactly the typed grouped root. -/
theorem WordDag.groupedWordProgram_exact {n : ℕ} (d : WordDag ℕ n) (empty : Fin n) (roots : List (Fin n)) :
    let out := d.groupedRoot empty roots
    groupedWordProgram.run ((d.addressedWord,empty.val),roots.map Fin.val) = (out.1.dag.addressedWord,out.2.val) := by
  let initial : GroupedWordState := (d.addressedWord,empty.val)
  let operands := roots.map Fin.val
  change ((cappedThreadFold groupedWordStateBits N groupedWordConsProgram ([],0)).run
    (((physicalMonomialBudget groupedWordInputBits 512 2).run (initial,operands),initial),
      (reverseFramedList N).run operands)).2 = _
  rw [physicalMonomialBudget_run,reverseFramedList_run,← List.map_reverse]
  rw [cappedThreadFold_run_of_prefixBound groupedWordStateBits N groupedWordConsProgram ([],0) initial
    (512*(groupedWordInputBits.size (initial,operands)+1)^2) (roots.reverse.map Fin.val)
    (d.groupedWordPrefix_size empty roots)]
  exact d.groupedRoot_table empty roots

end SymPlGH.NativeOwner
