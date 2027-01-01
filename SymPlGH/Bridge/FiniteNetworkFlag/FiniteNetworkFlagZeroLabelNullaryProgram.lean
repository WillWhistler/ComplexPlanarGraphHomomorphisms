module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelNullary
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeCheckProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawBaseCheckProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Costed guard for zero-label nullary raw tables

The source word can have no labels while carrying nonempty tuple rows
at nullary vertices. This guard checks exactly that case without the
positive-label decoder's off-occurrence default.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagZeroLabelNullaryProgram := natBitEncoding
abbrev FiniteNetworkFlagZeroLabelNullaryProgram.LN := listBitEncoding N_finiteNetworkFlagZeroLabelNullaryProgram
open FiniteNetworkFlagZeroLabelNullaryProgram
abbrev Row_finiteNetworkFlagZeroLabelNullaryProgram := prodBitEncoding N_finiteNetworkFlagZeroLabelNullaryProgram LN
abbrev FiniteNetworkFlagZeroLabelNullaryProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding)
    (listBitEncoding Row_finiteNetworkFlagZeroLabelNullaryProgram)
abbrev Raw_finiteNetworkFlagZeroLabelNullaryProgram := finiteNetworkFlagRawInputEncoding

/-- Test that every entry of the physical arity frame is zero. -/
noncomputable def finiteNetworkFlagRawAllNullaryProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagZeroLabelNullaryProgram boolBitEncoding := by
  let shape : Program _ _ Raw_finiteNetworkFlagZeroLabelNullaryProgram ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding Tail
  let arities : Program _ _ Raw_finiteNetworkFlagZeroLabelNullaryProgram LN :=
    (finiteNetworkShapeFieldProgram 6).comp shape
  let zero : Program ℕ ℕ N_finiteNetworkFlagZeroLabelNullaryProgram N_finiteNetworkFlagZeroLabelNullaryProgram := constant N_finiteNetworkFlagZeroLabelNullaryProgram N_finiteNetworkFlagZeroLabelNullaryProgram 0
  let zeroTest : Program ℕ Bool N_finiteNetworkFlagZeroLabelNullaryProgram boolBitEncoding :=
    equal.comp ((Program.identity N_finiteNetworkFlagZeroLabelNullaryProgram).fanout zero)
  exact allBoolFramedListProgram.comp
    ((mapFramedList zeroTest).comp arities)

/-- The all-nullary test checks that every vertex has arity zero. -/
@[simp] theorem finiteNetworkFlagRawAllNullaryProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawAllNullaryProgram.run input =
      ((List.ofFn input.1.arity).map
        (fun arity => decide (arity = 0))).foldl
          (fun accumulated valid => accumulated && valid) true := by
  change allBoolFramedListProgram.run
      ((mapFramedList
        (equal.comp ((Program.identity N_finiteNetworkFlagZeroLabelNullaryProgram).fanout
          (constant N_finiteNetworkFlagZeroLabelNullaryProgram N_finiteNetworkFlagZeroLabelNullaryProgram 0)))).run
        ((finiteNetworkShapeFieldProgram 6).run input.1)) = _
  rw [mapFramedList_run, finiteNetworkShapeFieldProgram_arity,
    allBoolFramedListProgram_run]
  congr 1

/-- Zero is the physical marker-list length exactly when the label
alphabet is empty. -/
noncomputable def finiteNetworkFlagRawNoLabelsProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagZeroLabelNullaryProgram boolBitEncoding :=
  equal.comp (finiteNetworkFlagRawLabelCountProgram.fanout
    (constant Raw_finiteNetworkFlagZeroLabelNullaryProgram N_finiteNetworkFlagZeroLabelNullaryProgram 0))

/-- The no-labels guard accepts exactly the inputs with an empty label list. -/
@[simp] theorem finiteNetworkFlagRawNoLabelsProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawNoLabelsProgram.run input =
      decide (input.2.1.length = 0) := rfl

/-- A standard-TM2 guard for closed, all-nullary, zero-label raw
tuples. The ordinary row checker also verifies every tuple's vertex
index and the empty row length. -/
noncomputable def finiteNetworkFlagRawZeroLabelNullaryProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagZeroLabelNullaryProgram boolBitEncoding :=
  andBoolProgram.comp
    ((andBoolProgram.comp
      ((andBoolProgram.comp
        (finiteNetworkFlagRawShapeCheckProgram.fanout
          finiteNetworkFlagRawRowsCheckProgram)).fanout
        finiteNetworkFlagRawNoLabelsProgram)).fanout
      finiteNetworkFlagRawAllNullaryProgram)

/-- The zero-label nullary test is the conjunction of the shape check, the rows check, the absence
    of labels, and every vertex being nullary. -/
@[simp] theorem finiteNetworkFlagRawZeroLabelNullaryProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawZeroLabelNullaryProgram.run input =
      (((finiteNetworkFlagRawShapeCheckProgram.run input &&
        finiteNetworkFlagRawRowsCheckProgram.run input) &&
        finiteNetworkFlagRawNoLabelsProgram.run input) &&
        finiteNetworkFlagRawAllNullaryProgram.run input) := by
  simp [finiteNetworkFlagRawZeroLabelNullaryProgram]

end SymPlGH.Bridge
