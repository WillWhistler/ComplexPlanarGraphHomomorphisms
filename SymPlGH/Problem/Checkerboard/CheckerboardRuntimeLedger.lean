module

public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Complexity.Structured.IntegerListSum
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# The encoded running scalar of a replay
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open scoped Classical

variable {State Layout Step G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  (stateBits : BitEncoding State) (layoutBits : BitEncoding Layout) (stepBits : BitEncoding Step)

local notation "Ledger" => ScalarLedger G k
local notation "ScalarBits" => scalarLedgerBits G k
local notation "Runtime" => State × Layout
local notation "RuntimeBits" => prodBitEncoding stateBits layoutBits
local notation "Paid" => State × (Layout × Ledger)
local notation "PaidBits" => prodBitEncoding stateBits (prodBitEncoding layoutBits (ScalarBits))
local notation "Input" => prodBitEncoding (optionBitEncoding (PaidBits)) stepBits
local notation "PlainMove" => Program (Option Runtime × Step) (Option Runtime)
  (prodBitEncoding (optionBitEncoding (RuntimeBits)) stepBits) (optionBitEncoding (RuntimeBits))
local notation "Factor" => Program (Runtime × Step) Ledger (prodBitEncoding (RuntimeBits) stepBits) (ScalarBits)

/-- Read the scalar stored beside the current layout. -/
def replayWrittenLedgerProgram : Program (Paid) Ledger (PaidBits) (ScalarBits) :=
  (projectSecond layoutBits (ScalarBits)).comp (projectSecond stateBits (prodBitEncoding layoutBits (ScalarBits)))

def replayPlainRuntimeProgram : Program (Paid) Runtime (PaidBits) (RuntimeBits) :=
  (projectFirst stateBits (prodBitEncoding layoutBits (ScalarBits))).fanout
    ((projectFirst layoutBits (ScalarBits)).comp (projectSecond stateBits (prodBitEncoding layoutBits (ScalarBits))))

@[simp] theorem replayPlainRuntimeProgram_run (old : Paid) :
    (replayPlainRuntimeProgram stateBits layoutBits).run old = (old.1,old.2.1) := rfl

/-- The program returns the written ledger `old.2.2` of the paid state. -/
@[simp] theorem replayWrittenLedgerProgram_run (old : Paid) :
    (replayWrittenLedgerProgram stateBits layoutBits).run old = old.2.2 := rfl

/-- Start the same replay with a unit correction. -/
def replaySeedWithLedgerProgram (base : Runtime) :
    Program (Option Runtime) (Option (Paid)) (optionBitEncoding (RuntimeBits)) (optionBitEncoding (PaidBits)) :=
  let init := (associateRightProduct stateBits layoutBits (ScalarBits)).comp
    ((Program.identity (RuntimeBits)).fanout (constant (RuntimeBits) (ScalarBits) 1))
  mapOptionProgram init base

/-- The program sends a seed runtime `start` to `(start.1, start.2, 1)`, starting the ledger at
    `1`, and sends `none` to `none`. -/
@[simp] theorem replaySeedWithLedgerProgram_run (base : Runtime) (seed : Option Runtime) :
    (replaySeedWithLedgerProgram stateBits layoutBits (G := G) (k := k) base).run seed =
      seed.map (fun start => (start.1,start.2,1)) := by
  first | rw [replaySeedWithLedgerProgram,mapOptionProgram_run] | (rw [replaySeedWithLedgerProgram]; dsimp only; rw [mapOptionProgram_run])
  apply congrArg (fun f : Runtime → Paid => seed.map f)
  funext start
  obtain ⟨word,layout⟩ := start
  simp only [Program.comp_run,Program.fanout_run,Program.identity_run,constant_run,associateRightProduct_run]

end SymPlGH.Record
