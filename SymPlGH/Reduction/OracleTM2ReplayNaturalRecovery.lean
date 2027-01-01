module

public import SymPlGH.Reduction.OracleTM2ReplayOutputProgram
public import SymPlGH.Reduction.OracleTM2ReplayFuelProgram
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OfPolytime
public import PlanarHom.NatCanonicalizationMachine

/-!
# Natural-number recovery from physical oracle replay

The source machine's output stack contains a raw binary natural word.
This program supplies polynomial scan fuel from the source, completes the
answer replay, and decodes the output. On an arbitrary history a failed
replay defaults to the empty word, which decodes to zero.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Supply fixed polynomial fuel to the physical answer-replay and output
reader. -/
noncomputable def replayOutputWordWithFuelProgram
    (m : OracleTM2) (p : Polynomial ℕ) :
    Program (List Bool × List (List Bool)) (Option (List Bool))
      replayRawAdaptiveInputEncoding
      (optionBitEncoding bitstringEncoding) :=
  m.replayOutputWordProgram.comp
    ((m.replayFuelSourceProgram p).mapFirst
      (listBitEncoding bitstringEncoding))

/-- Running `m.replayOutputWordWithFuelProgram` on `(input, answers)` returns
    `m.replayOutputWordProgram.run ((p.eval input.length, input), answers)`. -/
@[simp] theorem replayOutputWordWithFuelProgram_run
    (m : OracleTM2) (p : Polynomial ℕ)
    (input : List Bool) (answers : List (List Bool)) :
    (m.replayOutputWordWithFuelProgram p).run
      (input, answers) =
      m.replayOutputWordProgram.run
        ((p.eval input.length, input), answers) := by
  rw [replayOutputWordWithFuelProgram]
  dsimp only [Program.comp, Program.transport, Function.comp]
  simp only [Program.mapFirst_run, replayFuelSourceProgram_run]

/-- Decode mathlib's canonical binary natural word with its standard
polynomial-time TM2 machine. -/
noncomputable def rawNaturalDecoderProgram :
    Program (List Bool) ℕ bitstringEncoding natBitEncoding :=
  Program.ofPolytime bitstringEncoding natBitEncoding
    Computability.decodeNat
    ⟨PlanarHom.NatCanonicalizationMachine.decodeComputer⟩

/-- Running `rawNaturalDecoderProgram` on `raw` returns `Computability.decodeNat raw`. -/
@[simp] theorem rawNaturalDecoderProgram_run (raw : List Bool) :
    rawNaturalDecoderProgram.run raw = Computability.decodeNat raw :=
  rfl

/-- Total natural recovery from a source word and arbitrary raw answer
history. The empty-word fallback is used only if replay fails. -/
noncomputable def replayRecoverNaturalProgram
    (m : OracleTM2) (p : Polynomial ℕ) :
    Program (List Bool × List (List Bool)) ℕ
      replayRawAdaptiveInputEncoding natBitEncoding :=
  rawNaturalDecoderProgram.comp
    ((optionGetD bitstringEncoding []).comp
      (m.replayOutputWordWithFuelProgram p))

/-- Running `m.replayRecoverNaturalProgram` on `(input, answers)` returns `Computability.decodeNat
    (((m.replayOutputWordWithFuelProgram p).run (input, answers)).getD [])`. -/
@[simp] theorem replayRecoverNaturalProgram_run
    (m : OracleTM2) (p : Polynomial ℕ)
    (input : List Bool) (answers : List (List Bool)) :
    (m.replayRecoverNaturalProgram p).run (input, answers) =
      Computability.decodeNat
        (((m.replayOutputWordWithFuelProgram p).run
          (input, answers)).getD []) := by
  simp [replayRecoverNaturalProgram]

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- The recovered natural is the source machine's exact count on a
complete charged transcript. -/
theorem replayRecoverNaturalProgram_run_of_chargedRun
    {m : OracleTM2} {oracle : Bits → Bits}
    (p : Polynomial ℕ) (input : Bits) (count : ℕ)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input)
      (m.final (BitEncoding.nat.encode count))
      steps cost transcript)
    (hbudget : cost ≤ p.eval input.length) :
    (m.replayRecoverNaturalProgram p).run
      (input, transcript.map Prod.snd) = count := by
  rw [m.replayRecoverNaturalProgram_run,
    m.replayOutputWordWithFuelProgram_run,
    replayOutputWordProgram_run_of_chargedRun
      input (BitEncoding.nat.encode count)
      steps cost (p.eval input.length)
      transcript h hbudget]
  simp [BitEncoding.nat, Computability.decode_encodeNat]

end PlanarHom.Complexity.OracleTM2.Run
