module

public import SymPlGH.Problem.Spectator.SpectatorPaddedForm
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# Framed rows for the spectator edge form

Every physical vertex frame emits two slots. An entry reads the parity
of the matching original edges times the fixed two-bit basis pairing.
The input carries the actual edge list and all vertex frames.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical BigOperators

noncomputable section

abbrev B_spectatorSlotWriter := boolBitEncoding
abbrev BB_spectatorSlotWriter := prodBitEncoding B_spectatorSlotWriter B_spectatorSlotWriter
abbrev LB_spectatorSlotWriter := listBitEncoding B_spectatorSlotWriter
abbrev N_spectatorSlotWriter := natBitEncoding
abbrev Edge_spectatorSlotWriter := ℕ × ℕ
abbrev SpectatorSlotWriter.EdgeBits := prodBitEncoding N_spectatorSlotWriter N_spectatorSlotWriter
open SpectatorSlotWriter
abbrev EdgeRows := listBitEncoding EdgeBits

def SpectatorSlotWriter.boolAnd : Program (Bool × Bool) Bool BB_spectatorSlotWriter B_spectatorSlotWriter :=
  ofFiniteDomain BB_spectatorSlotWriter B_spectatorSlotWriter (fun pair => pair.1 && pair.2)

def SpectatorSlotWriter.boolOr : Program (Bool × Bool) Bool BB_spectatorSlotWriter B_spectatorSlotWriter :=
  ofFiniteDomain BB_spectatorSlotWriter B_spectatorSlotWriter (fun pair => pair.1 || pair.2)

theorem boolean_state_bound :
    IntermediateStateSizeBound B_spectatorSlotWriter B_spectatorSlotWriter boolOr.run (monomialMajorant 1 0) := by
  intro initial entries consumed remaining hprefix
  simp [monomialMajorant_eval]

private theorem foldOr_eq_any (entries : List Bool) (initial : Bool) :
    entries.foldl Bool.or initial = (initial || entries.any id) := by
  induction entries generalizing initial with
  | nil => simp
  | cons bit tail ih => simp [ih, Bool.or_assoc]

/-- The tag parity scan retains every placement in the input row. -/
def placementRestrictedProgram (size period : ℕ) :
    Program (List (Fin size × Fin period)) Bool
      (listBitEncoding (prodBitEncoding (finBitEncoding size) (finBitEncoding period))) B_spectatorSlotWriter := by
  let entry := prodBitEncoding (finBitEncoding size) (finBitEncoding period)
  let bits := mapFramedList (ofFiniteDomain entry B_spectatorSlotWriter (fun mark => decide (Odd mark.2.val)))
  let loop := threadedListFold B_spectatorSlotWriter B_spectatorSlotWriter boolOr 1 0 boolean_state_bound
  exact loop.comp ((constant LB_spectatorSlotWriter B_spectatorSlotWriter false).fanout (Program.identity LB_spectatorSlotWriter)) |>.comp bits

/-- The placement program computes whether a word is placement restricted. -/
@[simp] theorem placementRestrictedProgram_run (size period : ℕ) (word : List (Fin size × Fin period)) :
    (placementRestrictedProgram size period).run word = placementRestricted word := by
  change (word.map (fun mark => decide (Odd mark.2.val))).foldl Bool.or false = _
  simp [foldOr_eq_any,placementRestricted,List.any_map]

/-- A numeric slot address stores a vertex index, restriction flag,
local slot number and side flag (true for the right shore). -/
abbrev SlotData := ℕ × (Bool × (Fin 2 × Bool))

abbrev SpectatorSlotWriter.Meta := Bool × (Fin 2 × Bool)
abbrev MetaBits := prodBitEncoding B_spectatorSlotWriter (prodBitEncoding (finBitEncoding 2) B_spectatorSlotWriter)
abbrev SpectatorSlotWriter.SlotBits := prodBitEncoding N_spectatorSlotWriter MetaBits
abbrev SlotRows := listBitEncoding SlotBits

def slotPairList (right : Bool) (entry : ℕ × Bool) : List SlotData :=
  [(entry.1,(entry.2,(0,right))),(entry.1,(entry.2,(1,right)))]

def slotPairListProgram (right : Bool) : Program (ℕ × Bool) (List SlotData)
    (prodBitEncoding N_spectatorSlotWriter B_spectatorSlotWriter) SlotRows := by
  let suffix := prodBitEncoding (finBitEncoding 2) B_spectatorSlotWriter
  let entry := prodBitEncoding N_spectatorSlotWriter B_spectatorSlotWriter
  let expand (k : Fin 2) :=
    (projectFirst N_spectatorSlotWriter B_spectatorSlotWriter).fanout ((projectSecond N_spectatorSlotWriter B_spectatorSlotWriter).fanout (constant entry suffix (k,right)))
  let singleton := singletonFramedList SlotBits
  exact (appendFramedList SlotBits).comp
    ((singleton.comp (expand 0)).fanout (singleton.comp (expand 1)))

@[simp] theorem slotPairListProgram_run (right : Bool) (entry : ℕ × Bool) :
    (slotPairListProgram right).run entry = slotPairList right entry := by
  simp [slotPairListProgram,slotPairList]

/-- Enumerate both slots at every physically presented vertex. -/
def slotDataProgram (right : Bool) : Program (List Bool) (List SlotData) LB_spectatorSlotWriter SlotRows :=
  ((flattenFramedList SlotBits).comp (mapFramedList (slotPairListProgram right))).comp
    (enumerateFramedList B_spectatorSlotWriter)

/-- Running `slotDataProgram` on `flags` returns `(flags.mapIdx fun i restrict =>
    (i,restrict)).flatMap (slotPairList right)`. -/
@[simp] theorem slotDataProgram_run (right : Bool) (flags : List Bool) :
    (slotDataProgram right).run flags =
      (flags.mapIdx fun i restrict => (i,restrict)).flatMap (slotPairList right) := by
  simp [slotDataProgram,List.flatMap_def,
    show (slotPairListProgram right).run = slotPairList right from funext (slotPairListProgram_run right)]

abbrev SlotPairBits := prodBitEncoding SlotBits SlotBits

def slotPairBit (row col : Meta) : Bool :=
  !row.2.2 && col.2.2 && zmod2FlipBool (slotPair row.1 col.1 row.2.1 col.2.1)

def SpectatorSlotWriter.edgeBit (row col : SlotData) (edge : Edge_spectatorSlotWriter) : Bool :=
  slotPairBit row.2 col.2 && (decide (row.1 = edge.1) && decide (col.1 = edge.2))

def edgeBitProgram : Program ((SlotData × SlotData) × Edge_spectatorSlotWriter) Bool
    (prodBitEncoding SlotPairBits EdgeBits) B_spectatorSlotWriter := by
  let pair := projectFirst SlotPairBits EdgeBits
  let edge := projectSecond SlotPairBits EdgeBits
  let row := (projectFirst SlotBits SlotBits).comp pair
  let col := (projectSecond SlotBits SlotBits).comp pair
  let rowMeta := (projectSecond N_spectatorSlotWriter MetaBits).comp row
  let colMeta := (projectSecond N_spectatorSlotWriter MetaBits).comp col
  let pairBit := (ofFiniteDomain (prodBitEncoding MetaBits MetaBits) B_spectatorSlotWriter
    (fun pair => slotPairBit pair.1 pair.2)).comp (rowMeta.fanout colMeta)
  let rowNumber := (projectFirst N_spectatorSlotWriter MetaBits).comp row
  let colNumber := (projectFirst N_spectatorSlotWriter MetaBits).comp col
  let src := (projectFirst N_spectatorSlotWriter N_spectatorSlotWriter).comp edge
  let dst := (projectSecond N_spectatorSlotWriter N_spectatorSlotWriter).comp edge
  let endpoints := boolAnd.comp ((equal.comp (rowNumber.fanout src)).fanout (equal.comp (colNumber.fanout dst)))
  exact boolAnd.comp (pairBit.fanout endpoints)

@[simp] theorem edgeBitProgram_run (row col : SlotData) (edge : Edge_spectatorSlotWriter) :
    edgeBitProgram.run ((row,col),edge) = edgeBit row col edge := by
  simp [edgeBitProgram,boolAnd,edgeBit]

abbrev EdgesWithSlot := prodBitEncoding EdgeRows SlotBits
abbrev EdgesWithSlots := prodBitEncoding EdgeRows SlotRows

def slotCellProgram : Program ((List Edge_spectatorSlotWriter × SlotData) × SlotData) Bool
    (prodBitEncoding EdgesWithSlot SlotBits) B_spectatorSlotWriter := by
  let data := projectFirst EdgesWithSlot SlotBits
  let col := projectSecond EdgesWithSlot SlotBits
  let edges := (projectFirst EdgeRows SlotBits).comp data
  let row := (projectSecond EdgeRows SlotBits).comp data
  exact xorFramedListProgram.comp
    ((retainedWordRow edgeBitProgram).comp ((row.fanout col).fanout edges))

@[simp] theorem slotCellProgram_run (edges : List Edge_spectatorSlotWriter) (row col : SlotData) :
    slotCellProgram.run ((edges,row),col) =
      (edges.map (edgeBit row col)).foldl Bool.xor false := by
  simp [slotCellProgram]

def slotRowProgram : Program ((List Edge_spectatorSlotWriter × List SlotData) × SlotData) (List Bool)
    (prodBitEncoding EdgesWithSlots SlotBits) LB_spectatorSlotWriter := by
  let data := projectFirst EdgesWithSlots SlotBits
  let row := projectSecond EdgesWithSlots SlotBits
  let edges := (projectFirst EdgeRows SlotRows).comp data
  let slots := (projectSecond EdgeRows SlotRows).comp data
  exact (retainedWordRow slotCellProgram).comp ((edges.fanout row).fanout slots)

/-- The complete Boolean square matrix in physical slot order. -/
def paddedRowsProgram : Program (List Edge_spectatorSlotWriter × List SlotData) BooleanMatrix EdgesWithSlots booleanMatrixEncoding :=
  (retainedWordRow slotRowProgram).comp
    ((Program.identity EdgesWithSlots).fanout (projectSecond EdgeRows SlotRows))

/-- Running `paddedRowsProgram` on `(edges,slots)` returns `slots.map fun row => slots.map fun col
    => (edges.map (edgeBit row col)).foldl Bool.xor false`. -/
@[simp] theorem paddedRowsProgram_run (edges : List Edge_spectatorSlotWriter) (slots : List SlotData) :
    paddedRowsProgram.run (edges,slots) =
      slots.map fun row => slots.map fun col => (edges.map (edgeBit row col)).foldl Bool.xor false := by
  simp [paddedRowsProgram,slotRowProgram]

private theorem boolFlipBit_xor (first second : Bool) :
    boolFlipBit (first ^^ second) = boolFlipBit first + boolFlipBit second := by
  cases first <;> cases second <;> decide

end
end SymPlGH.TwoSorted.Spectator
