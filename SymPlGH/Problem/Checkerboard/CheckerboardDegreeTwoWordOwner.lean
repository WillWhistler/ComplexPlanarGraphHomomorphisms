module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayWordTape
public import SymPlGH.Problem.CompiledWordOwnerRead
public import SymPlGH.Problem.Numbered.NumberedDegreeTwoRetainedOwners
public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare

/-!
# Install the word columns of the paid degree-two cut
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

/-- The numbered replay owners with the word bindings. -/
abbrev NumberedWordReplayOwners (Binding Kind : Type) (a w cols : ℕ) :=
  NumberedFoldedReplayOwners × (Binding × WordOwnerRegistry Kind a w cols)

/-- The bit encoding of `NumberedWordReplayOwners Binding Kind a w cols`. -/
abbrev numberedWordReplayOwnersBits {Binding Kind : Type} {a w cols : ℕ}
    (bindingBits : BitEncoding Binding) (kindBits : BitEncoding Kind) :
    BitEncoding (NumberedWordReplayOwners Binding Kind a w cols) :=
  prodBitEncoding numberedFoldedReplayOwnersBits (prodBitEncoding bindingBits (wordOwnerRegistryBits kindBits))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Kind Binding : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => checkerboardReplayStateBits G k
local notation "Owners" => NumberedWordReplayOwners Binding Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols) bindingBits kindBits
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Paired" => prodBitEncoding (CoreBits) OwnerBits
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (Paired) fieldedCheckerboardStepBits
local notation "Writes" => Program (Core × Move) (Option Owners) (prodBitEncoding (CoreBits) (MoveBits)) (optionBitEncoding OwnerBits)
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route

/-- Only the word suffix of the already priced update is new. The
paid move preserves the occupied coefficient and vacuum directory. -/
def checkerboardDegreeTwoWordOwnerWriter (column : Fin cols) : Writes := by
  let prior := projectSecond (CoreBits) (MoveBits)
  let moved := projectFirst (CoreBits) (MoveBits)
  let entered := ((projectSecond (CoreBits) OwnerBits).comp
      (projectFirst (Paired) fieldedCheckerboardStepBits)).comp prior
  let old := (projectFirst numberedFoldedReplayOwnersBits (prodBitEncoding bindingBits Registry)).comp entered
  let tail := (projectSecond numberedFoldedReplayOwnersBits (prodBitEncoding bindingBits Registry)).comp entered
  let binding := (projectFirst bindingBits Registry).comp tail
  let owners := (projectSecond bindingBits Registry).comp tail
  let words := checkerboardReplayWordTapeProgram.comp moved
  let new := (Append column).comp (owners.fanout (binding.fanout words))
  exact (optionSome OwnerBits).comp (old.fanout (binding.fanout new))

/-- The owner writer installs the word column of a degree-two move. -/
theorem checkerboardDegreeTwoWordOwnerWriter_run (column : Fin cols) (next : Core) (before : Move) :
    (checkerboardDegreeTwoWordOwnerWriter kindBits bindingBits kinds ports letter route column).run (next,before) =
      some (before.1.2.1,before.1.2.2.1,
        (Append column).run (before.1.2.2.2,before.1.2.2.1,next.words.1)) := by
  simp only [checkerboardDegreeTwoWordOwnerWriter,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,checkerboardReplayWordTapeProgram_run,optionSome_run]

variable (left right : ScalarLedger G k) (menu : List (NativePassageFactors (ScalarLedger G k)))
  (turn : ScalarLedger G k →* ScalarLedger G k)
  (whiteBigon openFold : Program
    ((CheckerboardReplayState G k × NumberedWordReplayOwners Binding Kind a w cols) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
      (numberedWordReplayOwnersBits bindingBits kindBits)) fieldedCheckerboardStepBits)
    (optionBitEncoding (checkerboardReplayStateBits G k)))

end SymPlGH.Record
