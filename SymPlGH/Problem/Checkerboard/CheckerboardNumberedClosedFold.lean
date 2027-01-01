module

public import SymPlGH.Problem.Checkerboard.CheckerboardNumberedCommonWordCut
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayClosedFold

/-!
# Register both grouped words at the paid final fold
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2850

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev CheckerboardNumberedClosedFold.Step := fieldedCheckerboardStepBits
open CheckerboardNumberedClosedFold
abbrev CheckerboardNumberedClosedFold.Numbered := numberedFoldedReplayOwnersBits
local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Saved" => prodBitEncoding (State) Numbered

/-- Retain the numbered archive during the core's paid close. -/
def checkerboardNumberedClosedFoldCutProgram :
    Program ((Core × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
      (Option (Core × NumberedFoldedReplayOwners)) (prodBitEncoding (Saved) Step)
      (optionBitEncoding (Saved)) := by
  let old := projectFirst (Saved) Step
  let core := (projectFirst (State) Numbered).comp old
  let prior := (projectSecond (State) Numbered).comp old
  let found := (checkerboardReplayClosedFoldProgram (G := G) (k := k)).comp
    (core.fanout (projectSecond (Saved) Step))
  exact (mapOptionWithRetained (projectSecond (State) Numbered) default).comp (found.fanout prior)

/-- The numbered closed fold cut runs the closed fold replay and leaves the owners unchanged. -/
theorem checkerboardNumberedClosedFoldCutProgram_run (old : Core) (owners : NumberedFoldedReplayOwners)
    (step : FieldedCheckerboardStep) :
    (checkerboardNumberedClosedFoldCutProgram (G := G) (k := k)).run ((old,owners),step) =
      ((checkerboardReplayClosedFoldProgram (G := G) (k := k)).run (old,step)).map (fun next => (next,owners)) := by
  simp only [checkerboardNumberedClosedFoldCutProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,mapOptionWithRetained_run]

variable {Binding Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (bindingBits : BitEncoding Binding) (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Owners" => NumberedWordReplayOwners Binding Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols) bindingBits kindBits
local notation "Paired" => prodBitEncoding (State) OwnerBits

/-- The program registering both grouped words at the final closed fold. -/
def checkerboardClosedFoldWordOwnerCutProgram (column : Fin cols) :
    Program ((Core × Owners) × FieldedCheckerboardStep) (Option (Core × Owners))
      (prodBitEncoding (Paired) Step) (optionBitEncoding (Paired)) :=
  checkerboardNumberedCommonWordCutProgram kindBits bindingBits kinds ports letter route
    (checkerboardNumberedClosedFoldCutProgram (G := G) (k := k)) column

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_checkerboardNumberedClosedFold := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardNumberedClosedFold.trace (x : Input_checkerboardNumberedClosedFold D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
abbrev CheckerboardNumberedClosedFold.source (x : Input_checkerboardNumberedClosedFold D) := publicBlockFaceMap x.val.val.val.val.graph

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardReplayClosedFoldProgram checkerboardReplayClosedFoldReadProgram

/-- The last printed cut appends its grouped words to the same
registry that keeps the earlier raw coefficient roots. -/
theorem checkerboardClosedFoldWordOwnerCutProgram_atLastClock (column : Fin cols)
    (x : Input_checkerboardNumberedClosedFold D) (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (old : Core) (owners : Owners) :
    let step := (trace D x).get ⟨clock,active⟩
    let output := checkerboardReplayClosedFoldReadProgram.run (old,step)
    let compiled := (appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route column).run
      (owners.2.2,owners.2.1,output.1)
    (checkerboardClosedFoldWordOwnerCutProgram kindBits bindingBits kinds ports letter route column).run
      ((old,owners),step) = some (old.afterClosedFold output,owners.1,owners.2.1,compiled) := by
  intro step output compiled
  rw [checkerboardClosedFoldWordOwnerCutProgram,checkerboardNumberedCommonWordCutProgram_run,
    checkerboardNumberedClosedFoldCutProgram_run, framedCheckerboardReplayClosedFold_atLastClock D x clock active C last
        old,
    Option.map_some,Option.bind_some,checkerboardDegreeTwoWordOwnerWriter_run,Option.map_some]
  rfl

end SymPlGH.Record
