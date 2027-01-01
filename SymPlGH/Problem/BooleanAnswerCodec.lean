module

public import SymPlGH.Problem.Counting.CountingSourceComparison
public import SymPlGH.Complexity.TM2.Run

/-!
# The fixed Boolean answer-code converter

The public verifier emits one `Γ′.bit`; PlanarHom's verifier emits
one binary symbol. A two-stack TM2 reads the former and prints the
latter in one transition on every canonical Boolean input.
-/

@[expose] public section

namespace PlanarCounting.Statement.BooleanAnswerCodec

open Turing
open SymPlGH.Complexity.TM2Run

/-- The stacks of the machine. -/
inductive Stack
  | input
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by
    cases stack <;> simp

/-- The finite TM2 machine of this file. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ
    | .input => Alphabet
    | .output => Bool
  Λ := Unit
  main := ()
  σ := Option Alphabet
  initialState := none
  m _ :=
    .pop .input (fun _ value => value)
      (.push .output
        (fun value => match value with
          | some (.bit b) => b
          | _ => false)
        (.load (fun _ => none) .halt))

theorem ProblemBooleanAnswerCodec.machine_step (b : Bool) :
    machine.step (Turing.initList machine (encodeBool b)) =
      some (Turing.haltList machine
        (PlanarHom.Complexity.BitEncoding.bool.encode b)) := by
  cases b <;>
    simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, Turing.initList,
      Turing.haltList, machine, encodeBool,
      PlanarHom.Complexity.BitEncoding.bool] <;>
    (congr 2; funext stack; cases stack <;> simp [Function.update])
open ProblemBooleanAnswerCodec

/-- The Boolean answer-code converter is computable in polynomial time. -/
noncomputable def writerPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      encodeBool
      PlanarHom.Complexity.BitEncoding.bool.encode
      (id : Bool → Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b := by
    unfold Turing.TM2OutputsInTime
    simpa using evalsToInTimeOne machine.step (machine_step b)

end PlanarCounting.Statement.BooleanAnswerCodec

namespace PlanarCounting.Statement

/-- An input codec gives a #P certificate for the planar homomorphism problem. -/
theorem CountingProblem.planarHomCertificateSharpP_of_inputCodec
    (problem : CountingProblem)
    (inputWriter : Nonempty
      (Turing.TM2ComputableInPolyTime
        (PlanarHom.Complexity.BitEncoding.bits.prod
          PlanarHom.Complexity.BitEncoding.bits).encode
        encodeBitPair
        (id : (List Bool × List Bool) → (List Bool × List Bool)))) :
    PlanarHom.Complexity.CertificateSharpP problem.count :=
  problem.planarHomCertificateSharpP_of_codecs
    inputWriter ⟨BooleanAnswerCodec.writerPolytimeWitness⟩

end PlanarCounting.Statement
