module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCutInvariant
public import SymPlGH.Problem.ReachedTerminalHandles
public import SymPlGH.Problem.ReachedTerminalPaths
public import SymPlGH.Problem.ReachedTerminalFull

/-!
# Read the full terminal record from the reached live state
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 2850

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

abbrev Input_checkerboardLiveCutTerminal := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardLiveCutTerminal.trace (x : Input_checkerboardLiveCutTerminal D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open CheckerboardLiveCutTerminal
abbrev CheckerboardLiveCutTerminal.source (x : Input_checkerboardLiveCutTerminal D) := publicBlockFaceMap x.val.val.val.val.graph

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
    checkerboardReplayClosedFoldReadProgram

/-- The actual last host has two typed group addresses in its emitted word. -/
theorem CheckerboardLiveCutRead.terminal_handles
    (x : Input_checkerboardLiveCutTerminal D) (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (old : CheckerboardPaidWordState G k Kind a w cols)
    (entered : CheckerboardLiveCutRead kindBits kinds ports stencil route column old C) :
    let out := checkerboardReplayClosedFoldReadProgram.run (old.1,(trace D x).get ⟨clock,active⟩)
    ∃ (m : ℕ) (after : WordDag ℕ m) (left right : Fin m),
      out.1 = after.addressedWord ∧ out.2.2.1 = (left.val,right.val) ∧
      entered.words.addressedWord <+: after.addressedWord := by
  let trees := projectedLiveHostTree old.1.projectedArchive.length entered.archive entered.live
  obtain ⟨archive,linear⟩ := entered.census.projectedLiveArchive_read entered.archivedReferences entered.liveReferences
    entered.archiveRead entered.liveRead
  have liveAt (i : ℕ) : trees (old.1.projectedArchive.length+i) = entered.live i := by
    simp only [trees,projectedLiveHostTree,ite_eq_right (by omega : ¬old.1.projectedArchive.length+i <
      old.1.projectedArchive.length),Nat.add_sub_cancel_left]
  have faces : ProjectedLiveFaceRoster C old.1.liveProjected.length
      (fun i => trees (old.1.projectedArchive.length+i)) entered.base :=
    ⟨fun i => (liveAt i.val).symm ▸ entered.faces.reads i,entered.faces.black,entered.faces.unique,entered.faces.covers⟩
  have readFringes (i : Fin old.1.liveProjected.length) (f : ArchivedHostFringe)
      (used : f ∈ (trees (old.1.projectedArchive.length+i.val)).originalFringes) :
      old.1.boundHosts.1.1.read f.1 = some f.2 := entered.liveFringes i f (liveAt i.val ▸ used)
  have readStrips (i : Fin old.1.liveProjected.length) :
      (trees (old.1.projectedArchive.length+i.val)).StripsBelow old.1.registry.length :=
    (liveAt i.val).symm ▸ entered.liveStrips i
  obtain ⟨host,tape,paths⟩ := checkerboardReplayClosedFoldReadProgram_pathsAtLast D
    x clock active C last old.1 entered.rootBank trees archive linear entered.base faces readFringes readStrips
    entered.innerPaths entered.outerPaths entered.rawTrees
  have words : old.1.words = (entered.words.addressedWord,entered.empty.val) :=
    Prod.ext entered.wordRead entered.emptyRead
  have fit (i : ℕ) (place : i ∈ old.1.boundHosts.1.1.1 ++ old.1.registry) : i < entered.size :=
    (List.mem_append.mp place).elim (entered.rootWords i) (entered.registryWords i)
  exact checkerboardReplayClosedFoldReadProgram_typed old.1 ((trace D x).get ⟨clock,active⟩)
    entered.words entered.empty words fit host tape paths

abbrev CheckerboardLiveCutTerminal.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation "Last" => checkerboardClosedFoldWordOwnerCutProgram kindBits originalDecoderOccurrencesBits kinds ports (Letter) (Route)

/-- Close the last selected cut, carrying its earlier owner rows and
exact terminal references into the record used by the evaluator. -/
theorem CheckerboardLiveCutRead.close
    (replay : Program (Input_checkerboardLiveCutTerminal D) (Option State) (Ibits D)
      (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))
    (catalogue : Program (Input_checkerboardLiveCutTerminal D) PaidCoefficientCatalogue (Ibits D) paidCoefficientCatalogueBits)
    (positive : 0 < cols) (leftColumn rightColumn : Fin cols) (fallback : Owners) (vmDefault : VM)
    (x : Input_checkerboardLiveCutTerminal D) (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (old : State)
    (entered : CheckerboardLiveCutRead kindBits kinds ports stencil route column old C)
    (ran : replay.run x = (Last column).run (old,(trace D x).get ⟨clock,active⟩))
    (seats : old.2.2.2.UsesDecoderSeats old.2.2.1)
    (resolved : ∃ recipes, (terminalFoldedCoefficientRecordProgram kindBits column).run
      (old.2.1,old.1.words.1.length,old.2.2.2) = some recipes) :
    let output := checkerboardReplayClosedFoldReadProgram.run (old.1,(trace D x).get ⟨clock,active⟩)
    let vmProgram := checkerboardClosedOwnerVMProgram kindBits replay positive leftColumn rightColumn fallback
    ∃ (vm : VM) (full : Full),
      vmProgram.run x = some vm ∧
      (checkerboardClosedFullRecordProgram kindBits vmProgram catalogue positive column vmDefault).run x = some full ∧
      full.1.1 = vm.1 ∧ full.1.1.1.1 = output ∧ full.1.1.1.2.1 = old.2.1 ∧ full.1.1.1.2.2.1 = old.2.2.1 ∧
      TerminalOwnerRootAt output full.1.1.1.2.2.2 output.2.2.1.1 leftColumn full.1.1.2.1 ∧
      TerminalOwnerRootAt output full.1.1.1.2.2.2 output.2.2.1.2 rightColumn full.1.1.2.2 ∧
      RawOwnerTapeEarlier full.1.1.1.2.2.2.2 ∧
      full.1.1.1.2.2.2.UsesDecoderSeats full.1.1.1.2.2.1 ∧
      ValidTerminalFoldedReferences full.2.2.1 old.2.1.1.1.1.1 full.2.2.2.2 ∧
      replay.run x = some (old.1.afterClosedFold output,full.1.1.1.2) := by
  intro output vmProgram
  obtain ⟨m,after,left,right,typed,roots,retained⟩ :=
    entered.terminal_handles D kindBits kinds ports stencil route column x clock active C last old
  have leftIn : output.2.2.1.1 < after.addressedWord.length := by
    rw [roots,WordDag.addressedWord_length]
    exact left.isLt
  have rightIn : output.2.2.1.2 < after.addressedWord.length := by
    rw [roots,WordDag.addressedWord_length]
    exact right.isLt
  exact checkerboardClosedFullRecordProgram_of_reachedTerminalCut kindBits D kinds ports stencil route replay catalogue
    positive column leftColumn rightColumn fallback vmDefault x clock active C last old ran entered.words after retained
    (entered.wordRead ▸ entered.wordOwners) entered.earlierOwners seats (entered.wordRead ▸ resolved) typed leftIn
        rightIn

end SymPlGH.Record
