module

public import SymPlGH.Problem.Record.RecordFixedTreeProgram
public import SymPlGH.Problem.Record.RecordRootRead

/-!
# A nonzero-completion witness for a fixed-table record tree

The source-paid roster machine supplies the root messages. The fixed
linear root read selects an actual completion whose value is nonzero, or
returns none when every individual completion has zero value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary : Type}

variable (F : ExactFieldPresentation)
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

/-- Find a nonzero individual completion of the supplied instruction word. -/
def fixedTableCompletionWitnessProgram :
    Program (List (FixedRecordInstruction Local Leaf Unary Binary)) (Option (List Local))
      (listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits))
      (optionBitEncoding (listBitEncoding localBits)) :=
  (rootWitnessReadProgram F.toValueCodecPresentation root localBits).comp
    (fixedTableRecordProgram F localBits leafBits unaryBits binaryBits tables)

/-- If the completion witness program returns a word, it is the completion word of a completion
    with nonzero root value. -/
theorem fixedTableCompletionWitnessProgram_some
    (tree : FixedRecordTree Local Leaf Unary Binary) {chosen : List Local}
    (found : (fixedTableCompletionWitnessProgram F localBits leafBits unaryBits binaryBits tables root).run
      tree.postorder = some chosen) :
    ∃ assignment : tree.Completion, chosen = tree.completionWord assignment ∧
      root (tree.message tables assignment) ≠ 0 :=
  rootWitnessReadProgram_some F.toValueCodecPresentation root localBits tree.completionWord (tree.message tables) _
    (fixedTableRecordProgram_spec F localBits leafBits unaryBits binaryBits tables tree).1 found

/-- The completion witness program finds nothing exactly when every completion has root value zero. -/
theorem fixedTableCompletionWitnessProgram_none_iff
    (tree : FixedRecordTree Local Leaf Unary Binary) :
    (fixedTableCompletionWitnessProgram F localBits leafBits unaryBits binaryBits tables root).run
      tree.postorder = none ↔
      ∀ assignment : tree.Completion, root (tree.message tables assignment) = 0 :=
  rootWitnessReadProgram_none_iff F.toValueCodecPresentation root localBits tree.completionWord (tree.message tables) _
    (fixedTableRecordProgram_spec F localBits leafBits unaryBits binaryBits tables tree).1

end SymPlGH.Record
