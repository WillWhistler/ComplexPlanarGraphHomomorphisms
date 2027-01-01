module

public import SymPlGH.Problem.FramedNumberedRootReplay
public import SymPlGH.Problem.Fielded.FieldedBlackLeafBasePorts

/-!
# The shore writes of a numbered root move

A root decoder keeps the public shore of the original contact
where it was installed. Black bigons allocate the two shore
slots in left, right order. The black leaf and the open folded
petal each take their shore from their retained contact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

abbrev N_numberedRootShoreProgram := natBitEncoding
abbrev B_numberedRootShoreProgram := boolBitEncoding
abbrev NumberedRootShoreProgram.Shores := listBitEncoding B_numberedRootShoreProgram
open NumberedRootShoreProgram
abbrev NumberedRootShoreProgram.Step := fieldedCheckerboardStepBits
abbrev NumberedRootShoreProgram.Tick := prodBitEncoding Shores Step
abbrev NumberedRootShoreProgram.row := projectSecond Shores Step

def contactShore {α : Type} {bits : BitEncoding α} (flag : Program α ℕ bits N_numberedRootShoreProgram) :
    Program α Bool bits B_numberedRootShoreProgram :=
  (ofFiniteDomain B_numberedRootShoreProgram B_numberedRootShoreProgram Bool.not).comp (parity.comp flag)

def blackBase := (projectSecond N_numberedRootShoreProgram N_numberedRootShoreProgram).comp
  ((projectSecond N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram N_numberedRootShoreProgram)).comp (blackLeafStepBasePortsProgram.comp row))

def foldedMarks : Program (List Bool × FieldedCheckerboardStep) (ℕ × (ℕ × (ℕ × Bool))) Tick
    (prodBitEncoding N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram B_numberedRootShoreProgram))) :=
  foldedWhiteStepSlotsProgram.comp row
def foldedEntry := (projectFirst N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram B_numberedRootShoreProgram))).comp foldedMarks
def foldedTerminal := (projectSecond N_numberedRootShoreProgram B_numberedRootShoreProgram).comp
  ((projectSecond N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram B_numberedRootShoreProgram)).comp
    ((projectSecond N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram (prodBitEncoding N_numberedRootShoreProgram B_numberedRootShoreProgram))).comp foldedMarks))

def shoreWrites : Fin 5 → Program (List Bool × FieldedCheckerboardStep) (List Bool) Tick Shores
  | ⟨0,_⟩ => constant Tick Shores []
  | ⟨1,_⟩ => constant Tick Shores [false,true]
  | ⟨2,_⟩ => (singletonFramedList B_numberedRootShoreProgram).comp (contactShore blackBase)
  | ⟨3,_⟩ => constant Tick Shores []
  | ⟨4,_⟩ => (selectByBool Shores).comp (foldedTerminal.fanout ((constant Tick Shores []).fanout
      ((singletonFramedList B_numberedRootShoreProgram).comp (contactShore foldedEntry))))

/-- Read the public shore for each new decoder numeral. The order
of the returned list is the order of the allocations. -/
def fieldedCheckerboardRootShoreWritesProgram : Program FieldedCheckerboardStep (List Bool) Step Shores :=
  (fieldedCheckerboardMoveProgram Shores shoreWrites []).comp
    ((constant Step Shores []).fanout (Program.identity Step))

/-- The numbered root writer and the shore table advance on the
same chronological row. Previously allocated shore slots keep
their order and indices. -/
def fieldedCheckerboardNumberedRootShoreMoveProgram :
    Program ((NumberedRootRoster × List Bool) × FieldedCheckerboardStep) (NumberedRootRoster × List Bool)
      (prodBitEncoding (prodBitEncoding numberedRootRosterBits Shores) Step)
      (prodBitEncoding numberedRootRosterBits Shores) := by
  let state := projectFirst (prodBitEncoding numberedRootRosterBits Shores) Step
  let root := (projectFirst numberedRootRosterBits Shores).comp state
  let old := (projectSecond numberedRootRosterBits Shores).comp state
  let step := projectSecond (prodBitEncoding numberedRootRosterBits Shores) Step
  let newShores := (appendFramedList B_numberedRootShoreProgram).comp (old.fanout (fieldedCheckerboardRootShoreWritesProgram.comp step))
  exact (fieldedCheckerboardNumberedRootMoveProgram.comp (root.fanout step)).fanout newShores

end SymPlGH.Record
