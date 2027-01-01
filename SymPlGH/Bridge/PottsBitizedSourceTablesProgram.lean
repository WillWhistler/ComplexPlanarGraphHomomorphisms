module

public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Bridge.PottsTemperatureQueryMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Public Potts word parser with a bitized input

The source-table parser reads the official statement-alphabet word. This
module pays for converting its canonical bit encoding back to that word,
then exposes the resulting framed numeric rotation and pairing tables as
a reusable standard TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PottsBitizedSourceTablesProgram.Tables :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)
open PottsBitizedSourceTablesProgram

/-- Convert the exact three-bit public source word to the source's two
ordinary numeric successor tables. -/
noncomputable def pottsBitizedSourceTablesProgram :
    Program PlanarPottsInput (List ℕ × List ℕ)
      pottsInputBitEncoding Tables := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      pottsInputBitEncoding.encode encodePlanarPottsInput
      (id : PlanarPottsInput → PlanarPottsInput)) := by
    exact ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have htables := TM2OutputSize.comp_polytime_witnesses
    hdecode ⟨pottsSourceTablesWitness⟩
  have hpoly : PolytimeComputable
      pottsInputBitEncoding Tables numericPottsTables := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      pottsInputBitEncoding.encode Tables.encode numericPottsTables)
    simpa only [Function.comp_def, id_eq] using htables
  exact Program.ofPolytime pottsInputBitEncoding Tables
    numericPottsTables hpoly

/-- `pottsBitizedSourceTablesProgram` computes `numericPottsTables`. -/
@[simp] theorem pottsBitizedSourceTablesProgram_run
    (input : PlanarPottsInput) :
    pottsBitizedSourceTablesProgram.run input =
      numericPottsTables input := rfl

end SymPlGH.Bridge
