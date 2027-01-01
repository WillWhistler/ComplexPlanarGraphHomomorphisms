module

public import SymPlGH.Reduction.OracleTM2ReplayCapSoundness
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.CertificateLengthPolynomial

/-!
# Physical polynomial scan fuel from a raw source word

The fixed polynomial is evaluated on the raw input length by the proved
PlanarHom unary machine. The resulting source pair is fed to capped replay
without an externally supplied fuel word.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print fixed polynomial scan fuel beside the unchanged raw source word. -/
noncomputable def replayFuelSourceProgram
    (m : OracleTM2) (p : Polynomial ℕ) :
    Program (List Bool) (ℕ × List Bool)
      bitstringEncoding (replaySourceBitEncoding m) := by
  let hpLength : PlanarHom.Complexity.FP
      PlanarHom.Complexity.BitEncoding.bits
      PlanarHom.Complexity.BitEncoding.unaryNat
      (fun input : List Bool => p.eval input.length) :=
    (show PlanarHom.Complexity.FP
      PlanarHom.Complexity.BitEncoding.bits
      PlanarHom.Complexity.BitEncoding.unaryNat
      (fun input : List Bool => input.length) from
        ⟨PlanarHom.InputLengthMachine.computer
          PlanarHom.Complexity.BitEncoding.bits⟩).comp
      (PlanarHom.CertificateLengthPolynomial.fp_eval p)
  let hpInput : PlanarHom.Complexity.FP
      PlanarHom.Complexity.BitEncoding.bits
      PlanarHom.Complexity.BitEncoding.bits
      (id : List Bool → List Bool) :=
    PlanarHom.Complexity.fp_id _
  let hp : PolytimeComputable
      bitstringEncoding (replaySourceBitEncoding m)
      (fun input : List Bool => (p.eval input.length, input)) :=
    hpLength.pair hpInput
  exact Program.ofPolytime
    bitstringEncoding (replaySourceBitEncoding m)
    (fun input => (p.eval input.length, input)) hp

/-- The fuel program pairs the input with the polynomial evaluated at its length. -/
@[simp] theorem replayFuelSourceProgram_run
    (m : OracleTM2) (p : Polynomial ℕ)
    (input : List Bool) :
    (m.replayFuelSourceProgram p).run input =
      (p.eval input.length, input) :=
  rfl

/-- The adaptive input is one raw source and a framed answer history. -/
noncomputable def replayRawAdaptiveInputEncoding :
    SymPlGH.BitEncoding
      (List Bool × List (List Bool)) :=
  prodBitEncoding bitstringEncoding
    (listBitEncoding bitstringEncoding)

/-- Run the physical next-query extractor with source-paid polynomial
fuel, accepting a raw source and an arbitrary answer history. -/
noncomputable def replayNextRawQueryWithFuelProgram
    (m : OracleTM2) (p : Polynomial ℕ) :
    Program (List Bool × List (List Bool))
      (Option (List Bool))
      replayRawAdaptiveInputEncoding
      (optionBitEncoding bitstringEncoding) :=
  m.replayNextRawQueryProgram.comp
    ((m.replayFuelSourceProgram p).mapFirst
      (listBitEncoding bitstringEncoding))

/-- Running `m.replayNextRawQueryWithFuelProgram` on `(input, answers)` returns
    `m.replayNextRawQueryProgram.run ((p.eval input.length, input), answers)`. -/
@[simp] theorem replayNextRawQueryWithFuelProgram_run
    (m : OracleTM2) (p : Polynomial ℕ)
    (input : List Bool) (answers : List (List Bool)) :
    (m.replayNextRawQueryWithFuelProgram p).run
      (input, answers) =
      m.replayNextRawQueryProgram.run
        ((p.eval input.length, input), answers) := by
  rw [replayNextRawQueryWithFuelProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [Program.mapFirst_run,
    replayFuelSourceProgram_run]

/-- Under uniform query safety, every raw query printed after capped
replay is in the promised oracle domain, for all answer histories. -/
theorem replayNextRawQueryWithFuelProgram_valid
    (m : OracleTM2) (P : PromiseProblem)
    (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise P
      (fun input => p.eval input.length))
    (input : List Bool) (answers : List (List Bool))
    (query : List Bool)
    (hquery : (m.replayNextRawQueryWithFuelProgram p).run
      (input, answers) = some query) :
    P.valid query := by
  rw [m.replayNextRawQueryWithFuelProgram_run] at hquery
  exact m.replayNextRawQueryProgram_valid P
    (fun input => p.eval input.length) safe
    input answers query hquery

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- The source-only polynomial-fuel program prints the exact raw
request of the original oracle machine on every charged transcript. -/
theorem replayNextRawQueryWithFuelProgram_run_of_chargedRun
    {m : OracleTM2} {oracle : Bits → Bits}
    (p : Polynomial ℕ)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish
      steps cost transcript)
    (hbudget : cost ≤ p.eval input.length) :
    (m.replayNextRawQueryWithFuelProgram p).run
      (input, transcript.map Prod.snd) =
      m.rawNextQuery
        (fun word => p.eval word.length)
        input (transcript.map Prod.snd) := by
  rw [m.replayNextRawQueryWithFuelProgram_run]
  exact replayNextRawQueryProgram_run_of_chargedRun
    input finish steps cost (p.eval input.length)
    transcript h hbudget

end PlanarHom.Complexity.OracleTM2.Run
