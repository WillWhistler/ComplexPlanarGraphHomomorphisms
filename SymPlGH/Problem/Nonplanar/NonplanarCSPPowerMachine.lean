module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.EncodingTransport

/-!
# Input-paid machine for checked CSP power-query codes

The constraint list is repeated by a standard polynomial-time machine
when the repetition exponent is supplied in unary. The public raw CSP
code has exactly the nested product representation used by the
structured machine, so the same finite TM2 transports to the code
encoding without an additional parser.

Later query generation must pay for the unary exponent from the
polynomially bounded candidate-class enumeration.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The physical product encoding of a raw CSP code's two stored
fields. -/
abbrev rawPowerFieldsEncoding :
    BitEncoding (ℕ × List RawConstraint) :=
  prodBitEncoding unaryNatBitEncoding
    (listBitEncoding RawConstraint.bitEncoding)

/-- The structured representation-level machine. It preserves the
variable count and repeats the constraint records. -/
noncomputable def repeatPowerFieldsProgram :
    Program ((ℕ × List RawConstraint) × ℕ)
      (ℕ × List RawConstraint)
      (prodBitEncoding rawPowerFieldsEncoding unaryNatBitEncoding)
      rawPowerFieldsEncoding := by
  let listEncoding := listBitEncoding RawConstraint.bitEncoding
  let countProgram :
      Program ((ℕ × List RawConstraint) × ℕ) ℕ
        (prodBitEncoding rawPowerFieldsEncoding unaryNatBitEncoding)
        unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding listEncoding).comp
      (projectFirst rawPowerFieldsEncoding unaryNatBitEncoding)
  let listAndExponent :
      Program ((ℕ × List RawConstraint) × ℕ)
        (List RawConstraint × ℕ)
        (prodBitEncoding rawPowerFieldsEncoding unaryNatBitEncoding)
        (prodBitEncoding listEncoding unaryNatBitEncoding) :=
    (projectSecond unaryNatBitEncoding listEncoding).mapFirst
      unaryNatBitEncoding
  let repeated :=
    (repeatFramedListByUnary RawConstraint.bitEncoding).comp
      listAndExponent
  exact (countProgram.fanout repeated).transport
    (fun input =>
      (input.1.1, (List.replicate input.2 input.1.2).flatten))
    (by
      rintro ⟨⟨count, values⟩, exponent⟩
      simp [countProgram, repeated, listAndExponent])

/-- Running `repeatPowerFieldsProgram` on `(fields, k)` returns `(fields.1, (List.replicate k
    fields.2).flatten)`. -/
@[simp] theorem repeatPowerFieldsProgram_run
    (fields : ℕ × List RawConstraint) (k : ℕ) :
    repeatPowerFieldsProgram.run (fields, k) =
      (fields.1, (List.replicate k fields.2).flatten) :=
  rfl

/-- Reinterpret the same standard TM2 machine as a transformation of
raw CSP instance codes with a unary repetition exponent. -/
noncomputable def RawInstance.repeatConstraintsProgram :
    Program (RawInstance × ℕ) RawInstance
      (prodBitEncoding RawInstance.complexityBitEncoding
        unaryNatBitEncoding)
      RawInstance.complexityBitEncoding where
  run input := input.1.repeatConstraints input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : RawInstance × ℕ =>
        (input.1.serialise, input.2))
      (function := fun input => input.1.repeatConstraints input.2)
      (raw := repeatPowerFieldsProgram.outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : RawInstance × ℕ =>
        (input.1.serialise, input.2))
      (function := fun input => input.1.repeatConstraints input.2)
      (raw := repeatPowerFieldsProgram.polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- Running `RawInstance.repeatConstraintsProgram` on `(code, k)` returns `code.repeatConstraints
    k`. -/
@[simp] theorem RawInstance.repeatConstraintsProgram_run
    (code : RawInstance) (k : ℕ) :
    RawInstance.repeatConstraintsProgram.run (code, k) =
      code.repeatConstraints k :=
  rfl

/-- A compact binary exponent can be used when a unary bound pays for
every possible copy. On all inputs this machine safely caps the exponent
at the physical bound. -/
noncomputable def RawInstance.repeatConstraintsBoundedProgram :
    Program (RawInstance × (ℕ × ℕ)) RawInstance
      (prodBitEncoding RawInstance.complexityBitEncoding
        (prodBitEncoding natBitEncoding unaryNatBitEncoding))
      RawInstance.complexityBitEncoding := by
  let inputEncoding := prodBitEncoding RawInstance.complexityBitEncoding
    (prodBitEncoding natBitEncoding unaryNatBitEncoding)
  let code : Program (RawInstance × (ℕ × ℕ)) RawInstance
      inputEncoding RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding
      (prodBitEncoding natBitEncoding unaryNatBitEncoding)
  let exponent : Program (RawInstance × (ℕ × ℕ)) ℕ
      inputEncoding unaryNatBitEncoding :=
    boundedBinaryToUnary.comp
      (projectSecond RawInstance.complexityBitEncoding
        (prodBitEncoding natBitEncoding unaryNatBitEncoding))
  exact RawInstance.repeatConstraintsProgram.comp
    (code.fanout exponent)

/-- Running `RawInstance.repeatConstraintsBoundedProgram` on `(code, (k, bound))` returns
    `code.repeatConstraints (min k bound)`. -/
@[simp] theorem RawInstance.repeatConstraintsBoundedProgram_run
    (code : RawInstance) (k bound : ℕ) :
    RawInstance.repeatConstraintsBoundedProgram.run
        (code, (k, bound)) =
      code.repeatConstraints (min k bound) :=
  rfl

/-- Produce every raw power-query code in the first `n` moments. The
unary input count supplies physical markers for all output query
records, including those that duplicate a large constraint list. -/
noncomputable def RawInstance.powerQueryRangeProgram :
    Program (RawInstance × ℕ) (List RawInstance)
      (prodBitEncoding RawInstance.complexityBitEncoding
        unaryNatBitEncoding)
      (listBitEncoding RawInstance.complexityBitEncoding) := by
  let C := RawInstance.complexityBitEncoding
  let U := unaryNatBitEncoding
  let R := prodBitEncoding C U
  let count : Program (RawInstance × ℕ) ℕ R U :=
    projectSecond C U
  let code : Program (RawInstance × ℕ) RawInstance R C :=
    projectFirst C U
  let input : Program (RawInstance × ℕ)
      ((RawInstance × ℕ) × List ℕ) R
      (prodBitEncoding R (listBitEncoding natBitEncoding)) :=
    (code.fanout count).fanout (unaryRange.comp count)
  let retainedEncoding := prodBitEncoding C U
  let entryInput := prodBitEncoding retainedEncoding natBitEncoding
  let retained : Program ((RawInstance × ℕ) × ℕ)
      (RawInstance × ℕ) entryInput retainedEncoding :=
    projectFirst retainedEncoding natBitEncoding
  let clientCode : Program ((RawInstance × ℕ) × ℕ)
      RawInstance entryInput C :=
    (projectFirst C U).comp retained
  let clientCount : Program ((RawInstance × ℕ) × ℕ)
      ℕ entryInput natBitEncoding :=
    projectSecond retainedEncoding natBitEncoding
  let clientBound : Program ((RawInstance × ℕ) × ℕ)
      ℕ entryInput U :=
    (projectSecond C U).comp retained
  let client := RawInstance.repeatConstraintsBoundedProgram.comp
    (clientCode.fanout (clientCount.fanout clientBound))
  exact (retainedWordRow client).comp input

/-- Running `RawInstance.powerQueryRangeProgram` on `(code, n)` returns `(List.range n).map
    (code.repeatConstraints ·)`. -/
@[simp] theorem RawInstance.powerQueryRangeProgram_run
    (code : RawInstance) (n : ℕ) :
    RawInstance.powerQueryRangeProgram.run (code, n) =
      (List.range n).map (code.repeatConstraints ·) := by
  simp [RawInstance.powerQueryRangeProgram]
  intro k hk
  simp [Nat.le_of_lt hk]

/-- The power query range program returns `n` queries. -/
@[simp] theorem RawInstance.powerQueryRangeProgram_length
    (code : RawInstance) (n : ℕ) :
    (RawInstance.powerQueryRangeProgram.run (code, n)).length = n := by
  simp

/-- Read the query at a certified index of the machine's output list. -/
noncomputable def RawInstance.powerQueryRangeProgramAt
    (code : RawInstance) (n : ℕ) (index : Fin n) :
    RawInstance :=
  (RawInstance.powerQueryRangeProgram.run (code, n)).get
    (Fin.cast (by simp) index)

/-- The power query range program at `index` gives the repeated constraints of `code` at `index`. -/
@[simp] theorem RawInstance.powerQueryRangeProgramAt_eq
    (code : RawInstance) (n : ℕ) (index : Fin n) :
    code.powerQueryRangeProgramAt n index =
      code.repeatConstraints index.val := by
  simp [RawInstance.powerQueryRangeProgramAt,
    RawInstance.powerQueryRangeProgram_run]

/-- Generate one power-query code per entry in an existing framed list.
The entries may be the distinct exact candidate values; their
payloads do not affect the queries, only their physical count does. -/
noncomputable def RawInstance.powerQueryRangeFromFramesProgram
    {α : Type} (encoding : BitEncoding α) :
    Program (RawInstance × List α) (List RawInstance)
      (prodBitEncoding RawInstance.complexityBitEncoding
        (listBitEncoding encoding))
      (listBitEncoding RawInstance.complexityBitEncoding) := by
  let C := RawInstance.complexityBitEncoding
  let A := listBitEncoding encoding
  let inputEncoding := prodBitEncoding C A
  let code : Program (RawInstance × List α) RawInstance
      inputEncoding C := projectFirst C A
  let count : Program (RawInstance × List α) ℕ
      inputEncoding unaryNatBitEncoding :=
    (framedListLengthUnary encoding).comp (projectSecond C A)
  exact RawInstance.powerQueryRangeProgram.comp
    (code.fanout count)

/-- The power query range program lists the repeated constraints of `code` for each index below the
    number of frames. -/
@[simp] theorem RawInstance.powerQueryRangeFromFramesProgram_run
    {α : Type} (encoding : BitEncoding α)
    (code : RawInstance) (frames : List α) :
    (RawInstance.powerQueryRangeFromFramesProgram encoding).run
        (code, frames) =
      (List.range frames.length).map (code.repeatConstraints ·) := by
  simp [RawInstance.powerQueryRangeFromFramesProgram]

end SymPlGH.Problem.CSP

namespace SymPlGH.Problem

open scoped Classical BigOperators Matrix

variable {d : ℕ}

end SymPlGH.Problem
