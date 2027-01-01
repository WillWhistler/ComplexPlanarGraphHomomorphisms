module

public import SymPlGH.Problem.Counting.CountingSignedTripleRawRowProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Fixed local one-in-three blocks on numeric fields

Every arithmetic coordinate and each of the thirteen fixed clause
templates is assembled from checked natural arithmetic, product routing,
Boolean selection, and fixed-size list writers. The input numerals are
binary; unary source widths and table frames will pay for their creation
in the enclosing program.
-/

@[expose] public section

namespace SymPlGH.Problem.SignedTriplePositiveLocalProgram

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SignedTriplePositiveNumeric

abbrev CountingSignedTriplePositiveLocalProgram.N := natBitEncoding
open CountingSignedTriplePositiveLocalProgram
abbrev CountingSignedTriplePositiveLocalProgram.B := boolBitEncoding
abbrev CountingSignedTriplePositiveLocalProgram.P := prodBitEncoding N N
abbrev CountingSignedTriplePositiveLocalProgram.L := prodBitEncoding N B
abbrev CountingSignedTriplePositiveLocalProgram.T := prodBitEncoding L (prodBitEncoding L L)
abbrev CountingSignedTriplePositiveLocalProgram.C := prodBitEncoding N (prodBitEncoding N N)
abbrev CountingSignedTriplePositiveLocalProgram.CS := listBitEncoding C
abbrev NegInput := P
abbrev CountingSignedTriplePositiveLocalProgram.ClauseInput := prodBitEncoding P (prodBitEncoding N T)

noncomputable def CountingSignedTriplePositiveLocalProgram.scale (factor : ℕ) :
    Program ℕ ℕ N N :=
  multiplication.comp
    ((Program.identity N).fanout (constant N N factor))

@[simp] theorem scale_run (factor value : ℕ) :
    (scale factor).run value = value * factor := by
  simp [scale]

noncomputable def CountingSignedTriplePositiveLocalProgram.addConstant
    {Input : Type} (encoding : BitEncoding Input)
    (value : Program Input ℕ encoding N) (constantValue : ℕ) :
    Program Input ℕ encoding N :=
  add.comp (value.fanout
    (constant encoding N constantValue))

@[simp] theorem addConstant_run
    {Input : Type} (encoding : BitEncoding Input)
    (value : Program Input ℕ encoding N)
    (constantValue : ℕ) (input : Input) :
    (addConstant encoding value constantValue).run input =
      value.run input + constantValue := by
  simp [addConstant]

/-- Three source-paid numeric values become one nested raw clause. -/
noncomputable def makeClause
    {Input : Type} (encoding : BitEncoding Input)
    (first second third : Program Input ℕ encoding N) :
    Program Input RawClause encoding C :=
  first.fanout (second.fanout third)

@[simp] theorem makeClause_run
    {Input : Type} (encoding : BitEncoding Input)
    (first second third : Program Input ℕ encoding N)
    (input : Input) :
    (makeClause encoding first second third).run input =
      (first.run input, second.run input, third.run input) := rfl

noncomputable def negSource :
    Program (ℕ × ℕ) ℕ NegInput N :=
  projectSecond N N

noncomputable def negBase :
    Program (ℕ × ℕ) ℕ NegInput N :=
  add.comp
    ((projectFirst N N).fanout
      ((scale 4).comp negSource))

noncomputable def negSlot (slot : ℕ) :
    Program (ℕ × ℕ) ℕ NegInput N :=
  addConstant NegInput negBase slot

/-- The three physical clauses for one source variable's complement. -/
noncomputable def negationClauses :
    Program (ℕ × ℕ) (List RawClause) NegInput CS :=
  listFixedPrograms NegInput C
    [makeClause NegInput negSource (negSlot 2) (negSlot 1),
     makeClause NegInput negSource (negSlot 3) (negSlot 1),
     makeClause NegInput (negSlot 0) (negSlot 2) (negSlot 3)]

/-- The negation clauses program computes the negation clauses. -/
@[simp] theorem negationClauses_run (varCount index : ℕ) :
    negationClauses.run (varCount, index) =
      SignedTriplePositiveNumeric.negationClauses
        varCount index := by
  simp [negationClauses, negSource, negBase, negSlot,
    SignedTriplePositiveNumeric.negationClauses,
    SignedTriplePositiveNumeric.negationSlot, Nat.mul_comm]

noncomputable def CountingSignedTriplePositiveLocalProgram.base :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (ℕ × ℕ) ClauseInput P :=
  projectFirst P (prodBitEncoding N T)

noncomputable def CountingSignedTriplePositiveLocalProgram.sourceCount :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectFirst N N).comp base

noncomputable def clauseCountProgram :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectSecond N N).comp base

noncomputable def CountingSignedTriplePositiveLocalProgram.indexed :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (ℕ × RawTriple) ClauseInput (prodBitEncoding N T) :=
  projectSecond P (prodBitEncoding N T)

noncomputable def clauseIndex :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  (projectFirst N T).comp indexed

noncomputable def CountingSignedTriplePositiveLocalProgram.triple :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawTriple
      ClauseInput T :=
  (projectSecond N T).comp indexed

noncomputable def firstLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectFirst L (prodBitEncoding L L)).comp triple

noncomputable def secondLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectFirst L L).comp
    ((projectSecond L (prodBitEncoding L L)).comp triple)

noncomputable def thirdLiteral :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) RawLiteral
      ClauseInput L :=
  (projectSecond L L).comp
    ((projectSecond L (prodBitEncoding L L)).comp triple)

/-- Read a signed literal's positive variable or its unique complement. -/
noncomputable def literalSlotProgram :
    Program (ℕ × RawLiteral) ℕ (prodBitEncoding N L) N := by
  let I := prodBitEncoding N L
  let literal := projectSecond N L
  let number := (projectFirst N B).comp literal
  let sign := (projectSecond N B).comp literal
  let source := projectFirst N L
  let complement :=
    addConstant I
      (add.comp (source.fanout ((scale 4).comp number))) 1
  exact (selectByBool N).comp
    (sign.fanout (number.fanout complement))

@[simp] theorem literalSlotProgram_run
    (varCount : ℕ) (literal : RawLiteral) :
    literalSlotProgram.run (varCount, literal) =
      SignedTriplePositiveNumeric.literalSlot varCount literal := by
  cases h : literal.2 <;>
    simp [literalSlotProgram, SignedTriplePositiveNumeric.literalSlot,
      SignedTriplePositiveNumeric.negationSlot, h, Nat.mul_comm]

noncomputable def CountingSignedTriplePositiveLocalProgram.lit
    (value : Program ((ℕ × ℕ) × (ℕ × RawTriple))
      RawLiteral ClauseInput L) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  literalSlotProgram.comp (sourceCount.fanout value)

noncomputable def clauseBase :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  add.comp
    ((add.comp
      (sourceCount.fanout ((scale 4).comp sourceCount))).fanout
      ((scale 12).comp clauseIndex))

noncomputable def clauseSlotProgram
    (stage slot : ℕ) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  addConstant ClauseInput clauseBase (4 * stage + slot)

noncomputable def trueSlotProgram :
    Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
      ClauseInput N :=
  add.comp
    ((add.comp
      (sourceCount.fanout ((scale 4).comp sourceCount))).fanout
      ((scale 12).comp clauseCountProgram))

noncomputable def localClause
    (first second third :
      Program ((ℕ × ℕ) × (ℕ × RawTriple)) ℕ
        ClauseInput N) :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      RawClause ClauseInput C :=
  makeClause ClauseInput first second third

/-- The ten physical positive clauses of an ordered signed source
triple, including the output pin. -/
noncomputable def clauseClauses :
    Program ((ℕ × ℕ) × (ℕ × RawTriple))
      (List RawClause) ClauseInput CS := by
  let x := lit firstLiteral
  let y := lit secondLiteral
  let z := lit thirdLiteral
  let e₀ := clauseSlotProgram 0 0
  let n₀ := clauseSlotProgram 0 1
  let i₀ := clauseSlotProgram 0 2
  let j₀ := clauseSlotProgram 0 3
  let e₁ := clauseSlotProgram 1 0
  let n₁ := clauseSlotProgram 1 1
  let i₁ := clauseSlotProgram 1 2
  let j₁ := clauseSlotProgram 1 3
  let e₂ := clauseSlotProgram 2 0
  let n₂ := clauseSlotProgram 2 1
  let i₂ := clauseSlotProgram 2 2
  let j₂ := clauseSlotProgram 2 3
  exact listFixedPrograms ClauseInput C
    [localClause x i₀ n₀, localClause y j₀ n₀,
     localClause e₀ i₀ j₀, localClause n₀ i₁ n₁,
     localClause n₀ j₁ n₁, localClause e₁ i₁ j₁,
     localClause n₁ i₂ n₂, localClause z j₂ n₂,
     localClause e₂ i₂ j₂,
     localClause trueSlotProgram n₂ n₂]

/-- The local program writes the positive clauses of a signed clause. -/
@[simp] theorem clauseClauses_run
    (varCount clauseCount index : ℕ)
    (source : RawTriple) :
    clauseClauses.run ((varCount, clauseCount),
      (index, source)) =
      SignedTriplePositiveNumeric.clauseClauses
        varCount clauseCount index source := by
  simp [clauseClauses, localClause, lit,
    firstLiteral, secondLiteral, thirdLiteral,
    clauseSlotProgram, clauseBase, trueSlotProgram,
    sourceCount, clauseCountProgram, clauseIndex, triple,
    indexed, base,
    SignedTriplePositiveNumeric.clauseClauses,
    SignedTriplePositiveNumeric.clauseSlot,
    SignedTriplePositiveNumeric.positiveVarCount,
    SignedTriplePositiveNumeric.literalSlot]
  omega

end SymPlGH.Problem.SignedTriplePositiveLocalProgram
