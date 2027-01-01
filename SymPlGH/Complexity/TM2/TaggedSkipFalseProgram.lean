module

public import SymPlGH.Complexity.TM2.TaggedSkipFalse
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Encoding.Product

/-!
# Costed program from a tagged TM2 router

A left packet runs a supplied polynomial-time source machine. A right packet
prints its encoded payload through the router's private transfer. The
single machine has one source layout and one private Boolean stack; the
right path does not execute a source label or require its time bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2TaggedSkipFalse

open Turing
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One public polynomial bounds the selected source run and the
linear right-packet transfer. -/
noncomputable def routerTime
    (sourceTime : Polynomial ℕ) : Polynomial ℕ :=
  sourceTime + 4 * Polynomial.X + 3

/-- The router time polynomial is the source time plus `4 n + 3`. -/
@[simp] theorem routerTime_eval
    (sourceTime : Polynomial ℕ) (size : ℕ) :
    (routerTime sourceTime).eval size =
      sourceTime.eval size + 4 * size + 3 := by
  simp [routerTime]

/-- The concrete router turns a source machine into a lazy sum client.
The right case returns its payload directly, so its run cost is independent
of the source machine's cost on that payload. -/
noncomputable def witness
    {Source Result : Type}
    (sourceEncoding : BitEncoding Source)
    (resultEncoding : BitEncoding Result)
    (sourceFunction : Source → Result)
    (source : Turing.TM2ComputableInPolyTime
      sourceEncoding.encode resultEncoding.encode
      sourceFunction) :
    Turing.TM2ComputableInPolyTime
      (sumBitEncoding sourceEncoding resultEncoding).encode
      resultEncoding.encode
      (fun packet : Source ⊕ Result =>
        packet.elim sourceFunction id) where
  tm := machine source.tm source.inputAlphabet
    source.outputAlphabet
  inputAlphabet := source.inputAlphabet
  outputAlphabet := source.outputAlphabet
  time := routerTime source.time
  outputsFun packet := by
    cases packet with
    | inl input =>
        have run := left_evalsInTime
          source.tm source.inputAlphabet
          source.outputAlphabet
          (sourceEncoding.encode input |>.map
            source.inputAlphabet.invFun)
          (resultEncoding.encode (sourceFunction input) |>.map
            source.outputAlphabet.invFun)
          (source.time.eval
            (sourceEncoding.encode input).length)
          (source.outputsFun input)
        have htime :
            source.time.eval
                (sourceEncoding.encode input).length + 1 ≤
              (routerTime source.time).eval
                ((sumBitEncoding sourceEncoding
                  resultEncoding).encode
                    (Sum.inl input)).length := by
          simp only [routerTime_eval,
            sumBitEncoding, List.length_cons]
          have hmono :
              Polynomial.eval
                  (sourceEncoding.encode input).length
                  source.time ≤
                Polynomial.eval
                  ((sourceEncoding.encode input).length + 1)
                  source.time :=
            polynomial_eval_mono source.time
              (Nat.le_succ
                (sourceEncoding.encode input).length)
          omega
        unfold Turing.TM2OutputsInTime
        simpa [sumBitEncoding] using
          (TM2Run.EvalsToInTime.mono run htime)
    | inr output =>
        have run := right_evalsInTime
          source.tm source.inputAlphabet
          source.outputAlphabet
          (resultEncoding.encode output |>.map
            source.inputAlphabet.invFun)
        unfold Turing.TM2OutputsInTime
        simpa [sumBitEncoding, List.map_map,
          Function.comp_def] using
          (TM2Run.EvalsToInTime.mono run (by
            simp
            omega))

/-- The tagged router as a structured program. -/
noncomputable def program
    {Source Result : Type}
    (sourceEncoding : BitEncoding Source)
    (resultEncoding : BitEncoding Result)
    (source : Program Source Result
      sourceEncoding resultEncoding) :
    Program (Source ⊕ Result) Result
      (sumBitEncoding sourceEncoding resultEncoding)
      resultEncoding := by
  let sourceWitness := Classical.choice source.polytime
  exact Program.ofPolytime
    (sumBitEncoding sourceEncoding resultEncoding)
    resultEncoding
    (fun packet => packet.elim source.run id)
    ⟨witness sourceEncoding resultEncoding
      source.run sourceWitness⟩

/-- On a left packet, the program runs the source program. -/
@[simp] theorem program_run_inl
    {Source Result : Type}
    (sourceEncoding : BitEncoding Source)
    (resultEncoding : BitEncoding Result)
    (source : Program Source Result
      sourceEncoding resultEncoding)
    (input : Source) :
    (program sourceEncoding resultEncoding source).run
      (Sum.inl input) = source.run input := by
  rfl

/-- On a right packet, the program returns its payload. -/
@[simp] theorem program_run_inr
    {Source Result : Type}
    (sourceEncoding : BitEncoding Source)
    (resultEncoding : BitEncoding Result)
    (source : Program Source Result
      sourceEncoding resultEncoding)
    (output : Result) :
    (program sourceEncoding resultEncoding source).run
      (Sum.inr output) = output := by
  rfl

end SymPlGH.Complexity.TM2TaggedSkipFalse
