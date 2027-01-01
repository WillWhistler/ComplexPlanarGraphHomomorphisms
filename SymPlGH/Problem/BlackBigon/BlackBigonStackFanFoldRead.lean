module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldNative
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# Keep the original grouped packets after the complete fan fold

The counted effect runs on the actual grouped word table. The two
original group rows and every earlier decoder path remain available
at their numbered addresses after all chosen occupied visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {grouped : WordDag ℕ n} {ports : ℕ → PortRow R}
  {initial : BlackBigonStackFanCarry} {original : ℕ → NativeArchivedHostStrip grouped ports sources one}
  {cuts : ℕ}

namespace BlackBigonFanStateRead

attribute [local irreducible] blackBigonStackFanStepProgram blackBigonStackFanFoldProgram
  blackBigonOneStripCornerFanProgram blackBigonOneStripFanProgram

abbrev commandsArms (clock : FieldedCheckerboardStep × (RootRoster × ℕ))
    (command : BlackBigonStackFanCommand) : BlackBigonOneStripFanInput :=
  ((command.1.1,clock.2.1),clock.1,clock.2.2)

/-- Each iteration starts at the immediately preceding emitted state. -/
theorem fold_withTapePayment (state : BlackBigonFanStateRead initial original cuts)
    (clock : FieldedCheckerboardStep × (RootRoster × ℕ)) (commands : List BlackBigonStackFanCommand)
    (visits : ∀ command ∈ commands, BlackBigonFanPlacedVisit clock initial.2.2 original command)
    (cover : ∀ flag ∈ clock.1.1.2.map Prod.fst, flag < initial.1.2.length) :
    ∃ after : BlackBigonFanStateRead initial original cuts,
      stateAfter blackBigonStackFanStepProgram.run (clock,some state.carry) commands = (clock,some after.carry) ∧
      after.extended.size = state.extended.size+(commands.map (fun command =>
        1+(blackBigonOneStripCornerFanProgram.run (commandsArms clock command)).length)).sum ∧
      after.carry.2.2.length = state.carry.2.2.length+(commands.map (fun command =>
        (blackBigonOneStripFanProgram.run (commandsArms clock command)).length)).sum ∧
      ∀ (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
        (letter : ℕ → NativeSourceOneSegment sources one),
        state.TapePaid L V letter → after.TapePaid L V letter := by
  induction commands generalizing state with
  | nil => exact ⟨state,rfl,rfl,rfl,fun _ _ _ paid => paid⟩
  | cons current remaining recurse =>
    obtain ⟨middle,written,wordWidth,registryWidth,stepPaid⟩ :=
      state.step_withTapePayment clock current (visits current List.mem_cons_self) cover
    obtain ⟨after,read,afterWords,afterRegistry,tailPaid⟩ :=
      recurse middle (fun command used => visits command (List.mem_cons_of_mem _ used))
    refine ⟨after,?_,?_,?_,fun L V letter paid => tailPaid L V letter (stepPaid L V letter paid)⟩
    · change stateAfter blackBigonStackFanStepProgram.run
        (blackBigonStackFanStepProgram.run ((clock,some state.carry),current)) remaining = _
      rw [written,read]
    · simp only [afterWords,wordWidth,List.map_cons,List.sum_cons,Nat.add_assoc]
    · simp only [afterRegistry,registryWidth,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- Read the complete counted list of measured COPY steps. -/
theorem fold (state : BlackBigonFanStateRead initial original cuts)
    (clock : FieldedCheckerboardStep × (RootRoster × ℕ)) (commands : List BlackBigonStackFanCommand)
    (visits : ∀ command ∈ commands, BlackBigonFanPlacedVisit clock initial.2.2 original command)
    (cover : ∀ flag ∈ clock.1.1.2.map Prod.fst, flag < initial.1.2.length) :
    ∃ after : BlackBigonFanStateRead initial original cuts,
      stateAfter blackBigonStackFanStepProgram.run (clock,some state.carry) commands = (clock,some after.carry) ∧
      after.extended.size = state.extended.size+(commands.map (fun command =>
        1+(blackBigonOneStripCornerFanProgram.run (commandsArms clock command)).length)).sum ∧
      after.carry.2.2.length = state.carry.2.2.length+(commands.map (fun command =>
        (blackBigonOneStripFanProgram.run (commandsArms clock command)).length)).sum := by
  obtain ⟨after,read,words,registry,_⟩ := state.fold_withTapePayment clock commands visits cover
  exact ⟨after,read,words,registry⟩

/-- An old decoder path is the literal prefix of its final path.
All old terms still interpret at their original placed coordinates. -/
theorem oldPath (state : BlackBigonFanStateRead initial original cuts) (id : ℕ)
    (fits : ∀ i ∈ initial.2.1.read id, i < initial.2.2.length) :
    ∃ fresh : List ℕ, state.carry.2.1.read id = initial.2.1.read id ++ fresh ∧
      ((state.carry.2.1.read id).take (initial.2.1.read id).length).map state.directory =
        (initial.2.1.read id).map (fun i => (original i).extendWordTable state.extended) := by
  obtain ⟨fresh,same⟩ := state.retainedPaths id
  refine ⟨fresh,same.symm,?_⟩
  rw [← same,List.take_left]
  exact List.map_congr_left (fun i used => state.originalReads i (fits i used))

end BlackBigonFanStateRead

end SymPlGH.Record
