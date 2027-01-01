module

public import SymPlGH.Problem.InvariantGramCosetFactor
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningReduction
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Problem.InvariantGramQueryProgram
public import SymPlGH.Problem.InvariantGramMarginalNormalization
public import SymPlGH.Reduction.StructuredFiniteQueryComposition
public import SymPlGH.Problem.InvariantGramCSP
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Group
public import Mathlib
public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelStructured
public import SymPlGH.Core.FieldSubgroupValueChange
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Reduction.StructuredFiniteQuery

@[expose] public section

noncomputable section

/-!
# Costed recovery of an invariant coset block

On a connected positive graph, a left-invariant matrix with coset
support has the coset index times its identity-block value. The
reduction asks the same graph to the full matrix oracle and divides
its one answer by the fixed nonzero index in the presented field.
-/

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {G : Type*} [Group G] [Fintype G]
variable {d : ℕ}

/-- The unique query reuses the connected input's public graph word.
Both connectedness and positivity certificates are erased. -/
noncomputable def cosetBlockSingletonQueryProgram :
    Program ConnectedPositiveCode (List Code)
      connectedPositiveBitEncoding
      (listBitEncoding bitEncoding) :=
  (singletonFramedList bitEncoding).comp
    ((Program.eraseSubtype bitEncoding
        (fun code : Code => 0 < code.val.variableCount)).comp
      (Program.eraseSubtype positiveBitEncoding
        (fun input : PositiveCode =>
          EdgeConnected (positiveEdges input))))

/-- The query program asks only for the input. -/
@[simp] theorem cosetBlockSingletonQueryProgram_run
    (input : ConnectedPositiveCode) :
    cosetBlockSingletonQueryProgram.run input =
      [input.val.val] := rfl

/-- Read the single oracle answer and divide it by the fixed coset
index using polynomial-time fixed-field arithmetic. -/
noncomputable def cosetBlockSingletonRecoveryProgram
    (P : Presentation d) (H : Subgroup G) :
    Program (ConnectedPositiveCode × List P.K) P.K
      (prodBitEncoding connectedPositiveBitEncoding
        (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let I := prodBitEncoding connectedPositiveBitEncoding
    (listBitEncoding P.bitEncoding)
  let answers := projectSecond connectedPositiveBitEncoding
    (listBitEncoding P.bitEncoding)
  let index := constant I natBitEncoding 0
  let first := (selectFramedListGetD P.bitEncoding 0).comp
    (index.fanout answers)
  let scalar := constant I P.bitEncoding
    (Nat.card (G ⧸ H) : P.K)⁻¹
  exact P.multiplicationProgram.comp (scalar.fanout first)

/-- The recovery program divides the first answer by the index of `H`. -/
@[simp] theorem cosetBlockSingletonRecoveryProgram_run
    (P : Presentation d) (H : Subgroup G)
    (input : ConnectedPositiveCode × List P.K) :
    (cosetBlockSingletonRecoveryProgram P H).run input =
      (Nat.card (G ⧸ H) : P.K)⁻¹ *
        input.2[0]?.getD 0 := by
  simp [cosetBlockSingletonRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
