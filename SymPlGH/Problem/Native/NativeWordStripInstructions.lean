module

public import SymPlGH.Problem.OwnerPhysicalOccurrenceBindings
public import SymPlGH.Problem.Native.NativeWordBlockRouting

/-!
# Emit a strip's owner instructions from its original word handles

Open every old word address at each of the finitely many outer
blocks. The right factor of a concatenation selects the left
factor's block. The reverse route of a dual selects the original
child's block. Letter packets keep their supplied literal slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- Fixed column operations on the strip bank. The two varying
columns of a concatenation or dual fix its local stencil. -/
structure StripColumnKinds (Kind : Type) (cols : ℕ) where
  empty : Fin cols → Kind
  zero : Fin cols → Kind
  concat : Fin cols → Fin cols → Kind
  dual : Fin cols → Fin cols → Kind

variable {Kind Binding : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (bindingBits : BitEncoding Binding) (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)

abbrev N_nativeWordStripInstructions := natBitEncoding
abbrev B_nativeWordStripInstructions := boolBitEncoding
abbrev T_nativeWordStripInstructions := prodBitEncoding N_nativeWordStripInstructions N_nativeWordStripInstructions
abbrev Name_nativeWordStripInstructions := prodBitEncoding N_nativeWordStripInstructions B_nativeWordStripInstructions
abbrev maybeName := optionBitEncoding Name_nativeWordStripInstructions
abbrev operatorBits := prodBitEncoding B_nativeWordStripInstructions (prodBitEncoding B_nativeWordStripInstructions T_nativeWordStripInstructions)
abbrev sourceRowBits := prodBitEncoding maybeName operatorBits

local notation "HeaderBits" => prodBitEncoding kindBits
  (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits))
local notation "Routes" => List (WordBlockRoute cols)
local notation "RouteBits" => wordBlockRouteBits cols
local notation "SlotBits" => ownerColumnBits cols
local notation "Row" => OwnerCornerInstruction Kind a w cols
local notation "RowBits" => ownerCornerInstructionBits kindBits a w cols
local notation "Input" => (Binding × Routes) × (ℕ × AddressedWordRow)
local notation "BoundRoutesBits" => prodBitEncoding bindingBits (listBitEncoding RouteBits)
local notation "IndexedRowBits" => prodBitEncoding N_nativeWordStripInstructions sourceRowBits
local notation "InputBits" => prodBitEncoding BoundRoutesBits IndexedRowBits

variable (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
  (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
  (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
    (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))

/-- The column instruction of a strip. -/
def stripColumnInstruction (binding : Binding) (routes : Routes) (address : ℕ)
    (row : AddressedWordRow) (col : Fin cols) : Row :=
  let before (i : ℕ) := routes[i]?.getD WordBlockRoute.missing
  let a₀ := row.2.2.2.1
  let a₁ := row.2.2.2.2
  let null : Row := ((kinds.zero col,fun _ => none),fun _ => none)
  if row.2.1 then
    if row.2.2.1 then
      match (before a₀).2 col with
      | none => null
      | some input => ((kinds.dual input col,fun _ => none),
          fun atPort => if atPort = ports 0 then some (a₀,input) else none)
    else
      match (before a₁).1 col with
      | none => null
      | some middle => ((kinds.concat middle col,fun _ => none),
          fun atPort => if atPort = ports 0 then some (a₀,middle) else
            if atPort = ports 1 then some (a₁,col) else none)
  else ((row.1.map (fun name => letter.run (binding,address,name) col)).getD (kinds.empty col,fun _ => none),
    fun _ => none)

def stripColumnInstructionProgram (col : Fin cols) : Program Input Row InputBits RowBits := by
  let encoding := listBitEncoding RouteBits
  let retained := projectFirst BoundRoutesBits IndexedRowBits
  let binding := (projectFirst bindingBits encoding).comp retained
  let saved := (projectSecond bindingBits encoding).comp retained
  let indexed := projectSecond BoundRoutesBits IndexedRowBits
  let address := (projectFirst N_nativeWordStripInstructions sourceRowBits).comp indexed
  let raw := (projectSecond N_nativeWordStripInstructions sourceRowBits).comp indexed
  let name := (projectFirst maybeName operatorBits).comp raw
  let core := (projectSecond maybeName operatorBits).comp raw
  let operator := (projectFirst B_nativeWordStripInstructions (prodBitEncoding B_nativeWordStripInstructions T_nativeWordStripInstructions)).comp core
  let tail := (projectSecond B_nativeWordStripInstructions (prodBitEncoding B_nativeWordStripInstructions T_nativeWordStripInstructions)).comp core
  let reverse := (projectFirst B_nativeWordStripInstructions T_nativeWordStripInstructions).comp tail
  let children := (projectSecond B_nativeWordStripInstructions T_nativeWordStripInstructions).comp tail
  let a₀ := (projectFirst N_nativeWordStripInstructions N_nativeWordStripInstructions).comp children
  let a₁ := (projectSecond N_nativeWordStripInstructions N_nativeWordStripInstructions).comp children
  let fetch := selectFramedListGetD RouteBits WordBlockRoute.missing
  let fetchSide (addr : Program Input ℕ InputBits N_nativeWordStripInstructions) (back : Bool) :=
    (ofFiniteDomain RouteBits (optionBitEncoding (finBitEncoding cols))
      (fun r : WordBlockRoute cols => if back then r.2 col else r.1 col)).comp (fetch.comp (addr.fanout saved))
  let null := constant InputBits RowBits ((kinds.zero col,fun _ => none),fun _ => none)
  let closed := constant InputBits (optionBitEncoding SlotBits) none
  let make (back : Bool) : Program Input Row InputBits RowBits := by
    let incoming := if back then fetchSide a₀ true else fetchSide a₁ false
    let ready := (optionIsSome (finBitEncoding cols)).comp incoming
    let selected := (optionGetD (finBitEncoding cols) col).comp incoming
    let kind := (ofFiniteDomain (finBitEncoding cols) HeaderBits
      (fun c => ((if back then kinds.dual c col else kinds.concat c col),fun _ => none))).comp selected
    let first := (optionSome SlotBits).comp (a₀.fanout selected)
    let second := (optionSome SlotBits).comp (a₁.fanout (constant InputBits (finBitEncoding cols) col))
    let atPort (i : Fin w) := if i = ports 0 then first else if !back && decide (i = ports 1) then second else closed
    let candidate := kind.fanout (tableFixedPrograms InputBits (optionBitEncoding SlotBits) atPort)
    exact (selectByBool RowBits).comp (ready.fanout (candidate.fanout null))
  let packet := ((optionGetD Name_nativeWordStripInstructions (0,false)).comp name)
  let fromLetter := (finitePiGet (fun _ : Fin cols => HeaderBits) col).comp
    (letter.comp (binding.fanout (address.fanout packet)))
  let atom := (selectByBool HeaderBits).comp (((optionIsSome Name_nativeWordStripInstructions).comp name).fanout
    (fromLetter.fanout (constant InputBits HeaderBits (kinds.empty col,fun _ => none))))
  let leaf := atom.fanout (constant InputBits (finitePiBitEncoding (fun _ : Fin w => optionBitEncoding SlotBits))
    (fun _ => none))
  let joined := (selectByBool RowBits).comp (reverse.fanout ((make true).fanout (make false)))
  exact (selectByBool RowBits).comp (operator.fanout (joined.fanout leaf))

private theorem stripColumnInstructionProgram_run (binding : Binding) (routes : Routes) (address : ℕ)
    (row : AddressedWordRow) (col : Fin cols) :
    (stripColumnInstructionProgram kindBits bindingBits kinds ports letter col).run ((binding,routes),address,row) =
      stripColumnInstruction kindBits bindingBits kinds ports letter binding routes address row col := by
  obtain ⟨name,operator,back,a₀,a₁⟩ := row
  cases operator with
  | false =>
    cases name <;> cases back <;> simp [stripColumnInstructionProgram,stripColumnInstruction]
  | true =>
    cases back with
    | false =>
      cases found : (routes[a₁]?.getD WordBlockRoute.missing).1 col <;>
        simp [stripColumnInstructionProgram,stripColumnInstruction,found,tableFixedPrograms]
      funext i
      by_cases first : i = ports 0
      · simp [first,found]
      · by_cases second : i = ports 1 <;> simp [first,second]
    | true =>
      cases found : (routes[a₀]?.getD WordBlockRoute.missing).2 col <;>
        simp [stripColumnInstructionProgram,stripColumnInstruction,found,tableFixedPrograms]
      funext i
      by_cases first : i = ports 0 <;> simp [first,found]

variable (routeLetter : Program (ℕ × Bool) (WordBlockRoute cols)
  (prodBitEncoding natBitEncoding boolBitEncoding) (wordBlockRouteBits cols))

/-- The strip roster uses the old word handles themselves. The
same addressed operator may be compiled with independently
bound letter packets for a second physical occurrence. -/
def addressedWordStripRosterProgram :
    Program (Binding × AddressedWord × OwnerColumn cols) (List (Fin cols → Row) × OwnerColumn cols)
      (prodBitEncoding bindingBits (prodBitEncoding addressedWordBits SlotBits))
      (prodBitEncoding (listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => RowBits))) SlotBits) := by
  let bound := projectFirst bindingBits (prodBitEncoding addressedWordBits SlotBits)
  let source := projectSecond bindingBits (prodBitEncoding addressedWordBits SlotBits)
  let words := (projectFirst addressedWordBits SlotBits).comp source
  let root := (projectSecond addressedWordBits SlotBits).comp source
  let routes := (addressedWordBlockRoutesProgram routeLetter).comp words
  let indexed := (enumerateFramedList sourceRowBits).comp words
  let node := tableFixedPrograms InputBits RowBits (stripColumnInstructionProgram kindBits bindingBits kinds ports
      letter)
  exact ((retainedWordRow node).comp ((bound.fanout routes).fanout indexed)).fanout root

/-- The strip roster program emits the strip's owner instructions. -/
theorem addressedWordStripRosterProgram_run (binding : Binding) (rows : AddressedWord) (root : OwnerColumn cols) :
    (addressedWordStripRosterProgram kindBits bindingBits kinds ports letter routeLetter).run (binding,rows,root) =
      (rows.mapIdx (fun address row => stripColumnInstruction kindBits bindingBits kinds ports letter binding
        ((addressedWordBlockRoutesProgram routeLetter).run rows) address row),root) := by
  rw [addressedWordStripRosterProgram,Program.fanout_run]
  refine Prod.ext ?_ rfl
  change (retainedWordRow (tableFixedPrograms InputBits RowBits
    (stripColumnInstructionProgram kindBits bindingBits kinds ports letter))).run
    ((binding,(addressedWordBlockRoutesProgram routeLetter).run rows),
      (enumerateFramedList sourceRowBits).run rows) = _
  rw [retainedWordRow_run,enumerateFramedList_run]
  simp only [List.mapIdx_eq_zipIdx_map,List.map_map,Function.comp_def]
  congr 1
  funext row c
  rw [tableFixedPrograms_run,stripColumnInstructionProgram_run]

/-- The strip roster has one entry per row. -/
theorem addressedWordStripRosterProgram_length (binding : Binding) (rows : AddressedWord) (root : OwnerColumn cols) :
    ((addressedWordStripRosterProgram kindBits bindingBits kinds ports letter routeLetter).run
        (binding, rows, root)).1.length =
      rows.length := by
  rw [addressedWordStripRosterProgram_run,List.length_mapIdx]

end SymPlGH.Record
