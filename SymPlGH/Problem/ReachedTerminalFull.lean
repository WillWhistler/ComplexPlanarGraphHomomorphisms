module

public import SymPlGH.Problem.Checkerboard.CheckerboardNumberedClosedFold
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Problem.ClosedFullRecordPartition
public import SymPlGH.Problem.CompiledWordOwnerRead
public import SymPlGH.Problem.CompiledWordOwnerEarlier
public import SymPlGH.Problem.CompiledWordOwnerDecoderSeats
public import SymPlGH.Problem.Terminal.TerminalReferencedCoefficients

/-!
# Close the reached paid state on its original owner tape

The typed terminal grouping supplies one word extension and the two
root addresses. Existing coefficient references are stable under
that extension. The returned full record retains the same labelled
chart and raw owner instructions for entry and witness evaluation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Kind : Type} {a w cols : ℕ}

local notation "Registry" => WordOwnerRegistry Kind a w cols

private theorem terminalFoldedCupAddress_preserved (old new : Registry) (n m : ℕ)
    (words : n ≤ m) (kept : old.1 <+: new.1) (rows : old.2.length ≤ new.2.length)
    (word address : ℕ) (found : terminalFoldedCupAddress n old word = some address) :
    terminalFoldedCupAddress m new word = some address := by
  unfold terminalFoldedCupAddress at found ⊢
  split at found
  · rename_i fit
    obtain ⟨read,there⟩ := Option.filter_eq_some_iff.mp found
    have newRead : new.1[word]? = some address := by
      obtain ⟨tail,identity⟩ := kept
      rw [← identity,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
      exact read
    rw [ite_eq_left (fit.trans_le words)]
    exact Option.filter_eq_some_iff.mpr ⟨newRead,decide_eq_true ((of_decide_eq_true there).trans_le rows)⟩
  · cases found

private theorem terminalFoldedRecipe_preserved (catalogue : ℕ × List (Option FoldedSubdivisionCupWords))
    (n m : ℕ) (old new : Registry) (words : n ≤ m) (kept : old.1 <+: new.1)
    (rows : old.2.length ≤ new.2.length) (recipe : FoldedOwnerRecipeEntry) (value : TerminalFoldedRecipe)
    (read : terminalFoldedRecipe catalogue n old recipe = some value) :
    terminalFoldedRecipe catalogue m new recipe = some value := by
  rcases recipe with key | (folded | (region | detached))
  · rw [terminalFoldedRecipe] at read ⊢
    cases readLeaf : foldedSubdivisionLeafReadProgram.run (catalogue,key) with
    | none => simp only [readLeaf,Option.bind_none,reduceCtorEq] at read
    | some cell =>
      cases cell with
      | inl atlas => simpa only [readLeaf,Option.bind_some] using read
      | inr cups =>
        simp only [readLeaf,Option.bind_some] at read ⊢
        obtain ⟨forward,atFirst,rest⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨backward,atLast,equal⟩ := Option.map_eq_some_iff.mp rest
        rw [terminalFoldedCupAddress_preserved old new n m words kept rows cups.1 forward atFirst,Option.bind_some,
          terminalFoldedCupAddress_preserved old new n m words kept rows cups.2 backward atLast,Option.map_some,equal]
  · exact read
  · exact read
  · rw [terminalFoldedRecipe] at read ⊢
    split at read
    · rename_i fit
      rw [ite_eq_left (fit.trans_le rows)]
      exact read
    · cases read

variable (kindBits : BitEncoding Kind)

set_option maxRecDepth 2850 in
/-- Closing the paired words appends to the registry. Every live
coefficient and dependency that the entered state could already
resolve has exactly the same lowering on the closed tape. -/
theorem terminalFoldedCoefficientRecordProgram_available_of_terminalPrefix (column : Fin cols)
    (owners : NumberedFoldedReplayOwners) (n m : ℕ) (old new : Registry)
    (words : n ≤ m) (kept : old.1 <+: new.1) (rows : old.2.length ≤ new.2.length)
    (before : ∃ record, (terminalFoldedCoefficientRecordProgram kindBits column).run (owners,n,old) = some record) :
    ∃ record, (terminalFoldedCoefficientRecordProgram kindBits column).run (owners,m,new) = some record := by
  obtain ⟨⟨roots,picked,live⟩,earlier⟩ :=
    (terminalFoldedCoefficientRecordProgram_exists_iff kindBits column owners n old).mp before
  have preserves (i : ℕ)
      (prior : ∃ entry value, owners.1.1.1.1[i]? = some entry ∧
        terminalFoldedRecipe owners.1.2.2 n old entry = some value) :
      ∃ entry value, owners.1.1.1.1[i]? = some entry ∧ terminalFoldedRecipe owners.1.2.2 m new entry = some value := by
    obtain ⟨entry,value,listed,found⟩ := prior
    exact ⟨entry,value,listed,terminalFoldedRecipe_preserved owners.1.2.2 n m old new words kept rows entry value found⟩
  refine (terminalFoldedCoefficientRecordProgram_exists_iff kindBits column owners m new).mpr
    ⟨⟨roots,picked,fun i found => preserves i (live i found)⟩,?_⟩
  intro i entry listed child referenced
  obtain ⟨lt,available⟩ := earlier i entry listed child referenced
  exact ⟨lt,preserves child available⟩

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k count l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

abbrev Input_reachedTerminalFull := FieldedNonzeroConnectedInput D.residuePalette
abbrev ReachedTerminalFull.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
open ReachedTerminalFull
abbrev ReachedTerminalFull.trace (x : Input_reachedTerminalFull D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
abbrev ReachedTerminalFull.source (x : Input_reachedTerminalFull D) := publicBlockFaceMap x.val.val.val.val.graph
local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "Reply" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation "Bindings" => originalDecoderOccurrencesBits
local notation "Strip" => addressedWordStripRosterProgram kindBits (Bindings) kinds ports (Letter) (Route)
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits (Bindings) kinds ports (Letter) (Route)
local notation "Last" => checkerboardClosedFoldWordOwnerCutProgram kindBits (Bindings) kinds ports (Letter) (Route)

variable (replay : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (Option (CheckerboardPaidWordState G k Kind a w cols)) (Ibits D)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))
  (catalogue : Program (FieldedNonzeroConnectedInput D.residuePalette) PaidCoefficientCatalogue (Ibits D)
    paidCoefficientCatalogueBits)

local notation "VMProgram" => checkerboardClosedOwnerVMProgram kindBits replay

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap
  checkerboardReplayClosedFoldReadProgram appendCompiledWordOwnerTapeProgram checkerboardClosedOwnerVMProgram
  checkerboardClosedFullRecordProgram terminalFoldedCoefficientRecordProgram addressedWordStripRosterProgram

set_option maxRecDepth 3450 in
/-- The last official cut closes the one reached state. Both grouped
word roots and the complete old recipe archive are read on the
same registry and common chart. No separate proof of successful
closure or successful lowering of the enlarged tape is needed. -/
theorem checkerboardClosedFullRecordProgram_of_reachedTerminalCut
    (positive : 0 < cols) (column leftColumn rightColumn : Fin cols) (fallback : Owners) (vmDefault : VM)
    (x : Input_reachedTerminalFull D) (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (old : State)
    (ran : replay.run x = (Last column).run (old,(trace D x).get ⟨clock,active⟩))
    {n m : ℕ} (before : WordDag ℕ n) (after : WordDag ℕ m)
    (kept : before.addressedWord <+: after.addressedWord)
    (read : old.2.2.2.Reads ((Strip).run (old.2.2.1,before.addressedWord,(0,column))).1)
    (earlier : RawOwnerTapeEarlier old.2.2.2.2) (seats : old.2.2.2.UsesDecoderSeats old.2.2.1)
    (resolved : ∃ recipes, (terminalFoldedCoefficientRecordProgram kindBits column).run
      (old.2.1,before.addressedWord.length,old.2.2.2) = some recipes) :
    let step := (trace D x).get ⟨clock,active⟩
    let output := checkerboardReplayClosedFoldReadProgram.run (old.1,step)
    output.1 = after.addressedWord → output.2.2.1.1 < after.addressedWord.length →
      output.2.2.1.2 < after.addressedWord.length →
      ∃ (vm : VM) (full : Full),
        ((VMProgram) positive leftColumn rightColumn fallback).run x = some vm ∧
        (checkerboardClosedFullRecordProgram kindBits ((VMProgram) positive leftColumn rightColumn fallback)
          catalogue positive column vmDefault).run x = some full ∧ full.1.1 = vm.1 ∧
        full.1.1.1.1 = output ∧ full.1.1.1.2.1 = old.2.1 ∧ full.1.1.1.2.2.1 = old.2.2.1 ∧
        TerminalOwnerRootAt output full.1.1.1.2.2.2 output.2.2.1.1 leftColumn full.1.1.2.1 ∧
        TerminalOwnerRootAt output full.1.1.1.2.2.2 output.2.2.1.2 rightColumn full.1.1.2.2 ∧
        RawOwnerTapeEarlier full.1.1.1.2.2.2.2 ∧
        full.1.1.1.2.2.2.UsesDecoderSeats full.1.1.1.2.2.1 ∧
        ValidTerminalFoldedReferences full.2.2.1 old.2.1.1.1.1.1 full.2.2.2.2 ∧
        replay.run x = some (old.1.afterClosedFold output,full.1.1.1.2) := by
  intro step output typed leftIn rightIn
  let nextRegistry := ((Append) column).run (old.2.2.2,old.2.2.1,after.addressedWord)
  let nextOwners : Owners := (old.2.1,old.2.2.1,nextRegistry)
  have printed : replay.run x = some (old.1.afterClosedFold output,nextOwners) := by
    rw [ran,checkerboardClosedFoldWordOwnerCutProgram_atLastClock kindBits (Bindings) kinds ports (Letter) (Route)
      D column x clock active C last old.1 old.2]
    change some (old.1.afterClosedFold output,old.2.1,old.2.2.1,
      ((Append) column).run (old.2.2.2,old.2.2.1,output.1)) = _
    rw [typed]
  have installed := appendCompiledWordOwnerTapeProgram_reads kindBits (Bindings) kinds ports (Letter) (Route)
    before after kept old.2.2.1 column old.2.2.2 read
  have aligned : nextRegistry.1.length = output.1.length := by
    rw [typed]
    exact installed.count.trans (addressedWordStripRosterProgram_length kindBits (Bindings) kinds ports (Letter) (Route)
      old.2.2.1 after.addressedWord (0,column))
  have wordPrefix := appendCompiledWordOwnerTapeProgram_count kindBits (Bindings) kinds ports (Letter) (Route)
    column old.2.2.2 old.2.2.1 after.addressedWord
    ((read.count.trans (addressedWordStripRosterProgram_length kindBits (Bindings) kinds ports (Letter) (Route)
      old.2.2.1 before.addressedWord (0,column))).trans_le kept.length_le)
  have earlierNow : RawOwnerTapeEarlier nextRegistry.2 :=
    appendCompiledWordOwnerTapeProgram_earlier kindBits (Bindings) kinds ports (Letter) (Route) after
      old.2.2.1 column old.2.2.2 earlier read.addresses_fit
  have seatsNow : nextRegistry.UsesDecoderSeats old.2.2.1 :=
    appendCompiledWordOwnerTapeProgram_usesDecoderSeats kindBits kinds ports stencil route
      column old.2.2.2 old.2.2.1 after.addressedWord seats
  obtain ⟨roots,vmRead,leftAt,rightAt⟩ := checkerboardClosedOwnerVMProgram_afterClosedFold kindBits replay
    positive leftColumn rightColumn fallback x old.1 nextOwners output printed aligned installed.addresses_fit
    (by simpa only [typed] using leftIn) (by simpa only [typed] using rightIn)
  let vm : VM := (((output,nextOwners),roots),
    (terminalOwnerLedgerTapeProgram kindBits positive).run (old.2.2.1.flatten,nextRegistry,roots))
  obtain ⟨recipes,lowered⟩ := terminalFoldedCoefficientRecordProgram_available_of_terminalPrefix kindBits column
    old.2.1 before.addressedWord.length after.addressedWord.length old.2.2.2 nextRegistry kept.length_le
    wordPrefix.1 wordPrefix.2.1.length_le resolved
  have loweredVM : (checkerboardClosedFoldedCoefficientsProgram kindBits column).run vm = some recipes := by
    rw [checkerboardClosedFoldedCoefficientsProgram_run]
    change (terminalFoldedCoefficientRecordProgram kindBits column).run (old.2.1,output.1.length,nextRegistry) = _
    rw [typed]
    exact lowered
  have fullRead := checkerboardClosedFullRecordProgram_atCompiledVM kindBits
    ((VMProgram) positive leftColumn rightColumn fallback) catalogue positive column vmDefault x vm recipes vmRead
        loweredVM
  exact ⟨vm,_,vmRead,fullRead.1,rfl,rfl,rfl,rfl,leftAt,rightAt,earlierNow,seatsNow,fullRead.2,printed⟩

end SymPlGH.Record
