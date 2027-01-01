module

public import SymPlGH.Problem.ArchivedHostPostorderRead
public import SymPlGH.Problem.ArchivedLinearPostorderBound

/-!
# Write local host instructions from measured slot rows

Each copied root carries its original decoder ports and the
ordered strip addresses at those ports. A saved child carries
its archive index and outer strips. The writer preserves both
orders and prints each older child as a single reference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.SavedHostTree

/-- A local port: a fringe and its addresses. -/
abbrev ArchivedHostLocalPort := ArchivedHostFringe × List ℕ

/-- A local slot of the host tape. -/
abbrev ArchivedHostLocalSlot :=
  (List ArchivedHostLocalPort × List ℕ) ⊕ ((ArchivedHostFringe ⊕ ℕ) × List ℕ)

abbrev N_archivedHostLocalTape := natBitEncoding
abbrev ArchivedHostLocalTape.Names := listBitEncoding N_archivedHostLocalTape
open ArchivedHostLocalTape
abbrev ArchivedHostLocalTape.Fringe := archivedHostFringeBits
abbrev ArchivedHostLocalTape.Port := prodBitEncoding Fringe Names
abbrev ArchivedHostLocalTape.Root := prodBitEncoding (listBitEncoding Port) Names
abbrev ArchivedHostLocalTape.Source := sumBitEncoding Fringe N_archivedHostLocalTape
abbrev ArchivedHostLocalTape.Tip := prodBitEncoding Source Names
abbrev ArchivedHostLocalTape.Leaf := optionBitEncoding Fringe
abbrev ArchivedHostLocalTape.Choices := listBitEncoding unitBitEncoding
abbrev ArchivedHostLocalTape.LeafToken := prodBitEncoding Leaf Choices
abbrev ArchivedHostLocalTape.Unary := prodBitEncoding N_archivedHostLocalTape Choices
abbrev ArchivedHostLocalTape.Binary := prodBitEncoding unitBitEncoding Choices
abbrev ArchivedHostLocalTape.Branch := sumBitEncoding Unary Binary
abbrev ArchivedHostLocalTape.Token := archivedHostTokenBits
abbrev ArchivedHostLocalTape.Instruction := archivedHostLocalInstructionBits
abbrev ArchivedHostLocalTape.Tape := listBitEncoding Instruction

/-- The bit encoding of `ArchivedHostLocalSlot`, as the sum of `Root` and `Tip`. -/
abbrev archivedHostLocalSlotBits : BitEncoding ArchivedHostLocalSlot := sumBitEncoding Root Tip

def localLeaf (tag : Option ArchivedHostFringe) : ArchivedHostLocalInstruction := .inl (.inl (tag,[]))
private def localStrip (address : ℕ) : ArchivedHostLocalInstruction := .inl (.inr (.inl (address,[])))
def ArchivedHostLocalTape.localProduct : ArchivedHostLocalInstruction := .inl (.inr (.inr ((),[])))

def localLeafProgram : Program (Option ArchivedHostFringe) ArchivedHostLocalInstruction Leaf Instruction :=
  (sumInl Token N_archivedHostLocalTape).comp ((sumInl LeafToken Branch).comp
    ((Program.identity Leaf).fanout (constant Leaf Choices [])))

def localStripProgram : Program ℕ ArchivedHostLocalInstruction N_archivedHostLocalTape Instruction :=
  (sumInl Token N_archivedHostLocalTape).comp ((sumInr LeafToken Branch).comp ((sumInl Unary Binary).comp
    ((Program.identity N_archivedHostLocalTape).fanout (constant N_archivedHostLocalTape Choices []))))

private theorem localLeafProgram_run (tag : Option ArchivedHostFringe) :
    localLeafProgram.run tag = localLeaf tag := rfl

private theorem localStripProgram_run (address : ℕ) :
    localStripProgram.run address = localStrip address := rfl

def throughLocalStrips {Entry : Type} {encoding : BitEncoding Entry}
    (start : Program Entry (List ArchivedHostLocalInstruction) encoding Tape) :
    Program (Entry × List ℕ) (List ArchivedHostLocalInstruction) (prodBitEncoding encoding Names) Tape :=
  let values := start.comp (projectFirst encoding Names)
  let strips := (mapFramedList localStripProgram).comp (projectSecond encoding Names)
  (appendFramedList Instruction).comp (values.fanout strips)

private theorem throughLocalStrips_run {Entry : Type} {encoding : BitEncoding Entry}
    (start : Program Entry (List ArchivedHostLocalInstruction) encoding Tape) (value : Entry) (strips : List ℕ) :
    (throughLocalStrips start).run (value,strips) = start.run value ++ strips.map localStrip := by
  simp [throughLocalStrips,localStripProgram_run]

def localPortProgram : Program ArchivedHostLocalPort (List ArchivedHostLocalInstruction) Port Tape :=
  throughLocalStrips ((singletonFramedList Instruction).comp (localLeafProgram.comp (optionSome Fringe)))

private theorem localPortProgram_run (p : ArchivedHostLocalPort) :
    localPortProgram.run p = localLeaf (some p.1) :: p.2.map localStrip := by
  obtain ⟨f,strips⟩ := p
  simp [localPortProgram,throughLocalStrips_run,localLeafProgram_run]

def localProductProgram {Entry : Type} {encoding : BitEncoding Entry}
    (factor : Program Entry (List ArchivedHostLocalInstruction) encoding Tape) :
    Program (List Entry) (List ArchivedHostLocalInstruction) (listBitEncoding encoding) Tape := by
  let input := listBitEncoding encoding
  let bodies := (flattenFramedList Instruction).comp (mapFramedList factor)
  let nodes := mapFramedList (constant encoding Instruction localProduct)
  let tail := (consFramedList Instruction).comp ((constant input Instruction (localLeaf none)).fanout nodes)
  exact (appendFramedList Instruction).comp (bodies.fanout tail)

private theorem localProductProgram_run {Entry : Type} {encoding : BitEncoding Entry}
    (factor : Program Entry (List ArchivedHostLocalInstruction) encoding Tape) (entries : List Entry) :
    (localProductProgram factor).run entries =
      entries.flatMap factor.run ++ (localLeaf none :: List.replicate entries.length localProduct) := by
  simp only [localProductProgram,Program.comp_run,Program.fanout_run,flattenFramedList_run,mapFramedList_run,
    constant_run,consFramedList_run,appendFramedList_run,List.flatMap]
  have always : (constant encoding Instruction localProduct).run = fun _ => localProduct :=
    funext (fun _ => constant_run _ _ _ _)
  rw [always,List.map_const']

def localTipProgram : Program (ArchivedHostFringe ⊕ ℕ) ArchivedHostLocalInstruction Source Instruction :=
  twoWaySumProgram (localLeafProgram.comp (optionSome Fringe)) (sumInr Token N_archivedHostLocalTape)

private theorem localTipProgram_run (entry : ArchivedHostFringe ⊕ ℕ) :
    localTipProgram.run entry = entry.elim (localLeaf ∘ some) Sum.inr := by
  cases entry <;> simp [localTipProgram,localLeafProgram_run]

/-- The program writing the local host instructions of a slot. -/
def archivedHostLocalSlotProgram :
    Program ArchivedHostLocalSlot (List ArchivedHostLocalInstruction) archivedHostLocalSlotBits Tape :=
  twoWaySumProgram (throughLocalStrips (localProductProgram localPortProgram))
    (throughLocalStrips ((singletonFramedList Instruction).comp localTipProgram))

/-- The exact measured port order and strip roster of a physical slot. -/
def SavedHostSlotPlacement.localSlotCode {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot}
    {slot : SelectedHostSlotRead} : SavedHostSlotPlacement storage root slot → ArchivedHostLocalSlot
  | .copiedRoot _ _ ports _ _ strips => .inl (ports.map (fun p => (p.fringe,p.strips)),strips)
  | .decoder id value _ strips => .inr (.inl (id,value),strips)
  | .saved _ binding strips => .inr (.inr binding.1.1,strips)

/-- The local slot program writes the local host instruction read from the measured slot. -/
theorem archivedHostLocalSlotProgram_reads {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot}
    {slot : SelectedHostSlotRead} (p : SavedHostSlotPlacement storage root slot) :
    archivedHostLocalSlotProgram.run p.localSlotCode = p.localInstructions := by
  cases p with
  | copiedRoot site shore ports order same strips =>
    simp only [SavedHostSlotPlacement.localSlotCode,archivedHostLocalSlotProgram,twoWaySumProgram_run_inl,
      throughLocalStrips_run,localProductProgram_run,List.flatMap_map,List.length_map,localPortProgram_run]
    have strip : localStrip = fun x => Sum.inl (Sum.inr (Sum.inl (x,[]))) := rfl
    simp [SavedHostSlotPlacement.localInstructions,archivedHostProductTail,archivedHostStripTokens,
      List.map_flatMap,localLeaf,localProduct,strip,List.map_map,Function.comp_def]
  | decoder id value read strips =>
    simp [SavedHostSlotPlacement.localSlotCode,archivedHostLocalSlotProgram,throughLocalStrips_run,
      localTipProgram_run,SavedHostSlotPlacement.localInstructions,archivedHostStripTokens,localLeaf,localStrip,
      List.map_map,Function.comp_def]
  | saved id binding strips =>
    simp [SavedHostSlotPlacement.localSlotCode,archivedHostLocalSlotProgram,throughLocalStrips_run,
      localTipProgram_run,SavedHostSlotPlacement.localInstructions,archivedHostStripTokens,localStrip,
      List.map_map,Function.comp_def]

/-- The polynomial-time program sending `row` to `row.flatMap archivedHostLocalSlotProgram.run ++
    (archivedHostProductTail row.length).map Sum.inl`. -/
def archivedHostLocalSlotsProgram :
    Program (List ArchivedHostLocalSlot) (List ArchivedHostLocalInstruction)
      (listBitEncoding archivedHostLocalSlotBits) Tape :=
  localProductProgram archivedHostLocalSlotProgram

end SymPlGH.Record
