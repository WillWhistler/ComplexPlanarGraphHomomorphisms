module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoWordReads

/-!
# Retain the common word tape through a paid numbered cut
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2800

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Binding Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

abbrev CheckerboardNumberedCommonWordCut.Step := fieldedCheckerboardStepBits
open CheckerboardNumberedCommonWordCut
abbrev CheckerboardNumberedCommonWordCut.Numbered := numberedFoldedReplayOwnersBits
/-- Helper `State` of this file. -/
abbrev checkerboardNumberedCommonWordCutState := checkerboardReplayStateBits G k
local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => checkerboardNumberedCommonWordCutState (G := G) (k := k)
local notation "Owners" => NumberedWordReplayOwners Binding Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols) bindingBits kindBits
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "WithNumbered" => prodBitEncoding (CoreBits) Numbered
local notation "Paired" => prodBitEncoding (CoreBits) OwnerBits
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (Paired) Step
local notation "Measured" => Core × NumberedFoldedReplayOwners
local notation "AtCut" => prodBitEncoding (WithNumbered) Step
local notation "Arrived" => prodBitEncoding (WithNumbered) (MoveBits)
local notation "Writer" => checkerboardDegreeTwoWordOwnerWriter kindBits bindingBits kinds ports letter route

def numberedCoreCutInput :
    Program Move (Measured × FieldedCheckerboardStep) (MoveBits) (AtCut) := by
  let before := projectFirst (Paired) Step
  let core := (projectFirst (CoreBits) OwnerBits).comp before
  let owners := (projectSecond (CoreBits) OwnerBits).comp before
  let numbered := (projectFirst Numbered (prodBitEncoding bindingBits Registry)).comp owners
  exact (core.fanout numbered).fanout (projectSecond (Paired) Step)

private theorem numberedCoreCutInput_run (input : Move) :
    (numberedCoreCutInput (G := G) (k := k) kindBits bindingBits).run input =
      ((input.1.1,input.1.2.1),input.2) := rfl

def putNumberedTapeAfterCut (column : Fin cols) :
    Program (Measured × Move) (Option (Core × Owners)) (Arrived) (optionBitEncoding (Paired)) := by
  let paid := projectFirst (WithNumbered) (MoveBits)
  let before := projectSecond (WithNumbered) (MoveBits)
  let next := (projectFirst (CoreBits) Numbered).comp paid
  let numbered := (projectSecond (CoreBits) Numbered).comp paid
  let old := (projectFirst (Paired) Step).comp before
  let original := (projectSecond (CoreBits) OwnerBits).comp old
  let wordState := (projectSecond Numbered (prodBitEncoding bindingBits Registry)).comp original
  let binding := (projectFirst bindingBits Registry).comp wordState
  let saved := (projectSecond bindingBits Registry).comp wordState
  let words := checkerboardReplayWordTapeProgram.comp next
  let appended := (appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route column).comp
    (saved.fanout (binding.fanout words))
  exact (optionSome (Paired)).comp (next.fanout (numbered.fanout (binding.fanout appended)))

private theorem putNumberedTapeAfterCut_run (column : Fin cols) (next : Measured) (old : Move) :
    (putNumberedTapeAfterCut kindBits bindingBits kinds ports letter route column).run (next,old) =
      ((Writer column).run (next.1,((old.1.1,next.2,old.1.2.2),old.2))).map (fun new => (next.1,new)) := by
  simp only [putNumberedTapeAfterCut,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,checkerboardReplayWordTapeProgram_run,optionSome_run,
    checkerboardDegreeTwoWordOwnerWriter_run,Option.map_some]

variable (paid : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k × NumberedFoldedReplayOwners))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)
      fieldedCheckerboardStepBits)
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)))

/-- The paid handler supplies the exact new numbered archive.
The shared tape compiler then reads only its successful core reply
and retains the existing occurrence binding. -/
def checkerboardNumberedCommonWordCutProgram (column : Fin cols) :
    Program Move (Option (Core × Owners)) (MoveBits) (optionBitEncoding (Paired)) := by
  let found := paid.comp (numberedCoreCutInput (G := G) (k := k) (a := a) (w := w) (cols := cols) kindBits bindingBits)
  let write := putNumberedTapeAfterCut (G := G) (k := k) kindBits bindingBits kinds ports letter route column
  exact (bindOptionWithRetained write default).comp (found.fanout (Program.identity (MoveBits)))

/-- The program runs `paid` on `((old.1.1, old.1.2.1), old.2)` and pairs its first output component
    with the column writer's output on `(next.1, ((old.1.1, next.2, old.1.2.2), old.2))`; it
    returns `none` when either step does. -/
theorem checkerboardNumberedCommonWordCutProgram_run (column : Fin cols) (old : Move) :
    (checkerboardNumberedCommonWordCutProgram kindBits bindingBits kinds ports letter route paid column).run old =
      (paid.run ((old.1.1,old.1.2.1),old.2)).bind (fun next =>
        ((Writer column).run (next.1,((old.1.1,next.2,old.1.2.2),old.2))).map (fun new => (next.1,new))) := by
  simp only [checkerboardNumberedCommonWordCutProgram,Program.comp_run,Program.fanout_run,Program.identity_run,
    bindOptionWithRetained_run,numberedCoreCutInput_run,putNumberedTapeAfterCut_run]

end SymPlGH.Record
