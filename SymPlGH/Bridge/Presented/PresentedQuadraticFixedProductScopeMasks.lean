module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalScopeRow
public import SymPlGH.Complexity.Structured.BooleanNumericRows
public import SymPlGH.Complexity.Structured.Natural

/-!
# Physical 0/1 and two-basis scope masks

The local quadratic word is evaluated at the pullback of one global
basis vector, or the sum of two. Repeated local ports with the same
global coordinate are retained as separate coefficients. The largest
mask entry is two, so the bounded field-word evaluator may
use the fixed exponent cap three even when the group modulus is one
or two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticFixedProductScopeMasks := natBitEncoding
abbrev PresentedQuadraticFixedProductScopeMasks.LN := listBitEncoding N_presentedQuadraticFixedProductScopeMasks
open PresentedQuadraticFixedProductScopeMasks
abbrev Pair_presentedQuadraticFixedProductScopeMasks := prodBitEncoding N_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks

/-- The 0/1 mask of the scope positions equal to `target`. -/
def fixedProductScopeOneMask
    (target : ℕ) (scope : List ℕ) : List ℕ :=
  scope.map fun coordinate =>
    (decide (target = coordinate)).toNat

/-- The mask of the scope positions equal to `first` or `second`. -/
def fixedProductScopeTwoMask
    (first second : ℕ) (scope : List ℕ) : List ℕ :=
  scope.map fun coordinate =>
    (decide (first = coordinate)).toNat +
      (decide (second = coordinate)).toNat

/-- One local port receives the coefficient of one pulled-back global
basis vector. -/
noncomputable def fixedProductScopeOneMaskEntryProgram :
    Program (ℕ × ℕ) ℕ Pair_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks :=
  boolToNatProgram.comp equal

/-- The one-mask entry is one at the target coordinate and zero elsewhere. -/
@[simp] theorem fixedProductScopeOneMaskEntryProgram_run
    (target coordinate : ℕ) :
    fixedProductScopeOneMaskEntryProgram.run
        (target, coordinate) =
      (decide (target = coordinate)).toNat :=
  rfl

/-- The pair mask carries coefficient two at a port when the two
requested global variables coincide. -/
noncomputable def fixedProductScopeTwoMaskEntryProgram :
    Program ((ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding Pair_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks) N_presentedQuadraticFixedProductScopeMasks := by
  let pair : Program _ (ℕ × ℕ) _ Pair_presentedQuadraticFixedProductScopeMasks :=
    projectFirst Pair_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks
  let coordinate : Program _ ℕ _ N_presentedQuadraticFixedProductScopeMasks :=
    projectSecond Pair_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks
  let first : Program _ ℕ _ N_presentedQuadraticFixedProductScopeMasks :=
    (projectFirst N_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks).comp pair
  let second : Program _ ℕ _ N_presentedQuadraticFixedProductScopeMasks :=
    (projectSecond N_presentedQuadraticFixedProductScopeMasks N_presentedQuadraticFixedProductScopeMasks).comp pair
  let firstBit : Program _ Bool _ boolBitEncoding :=
    equal.comp (first.fanout coordinate)
  let secondBit : Program _ Bool _ boolBitEncoding :=
    equal.comp (second.fanout coordinate)
  exact add.comp
    ((boolToNatProgram.comp firstBit).fanout
      (boolToNatProgram.comp secondBit))

/-- The two-mask entry counts how many of the two targets equal the coordinate. -/
@[simp] theorem fixedProductScopeTwoMaskEntryProgram_run
    (first second coordinate : ℕ) :
    fixedProductScopeTwoMaskEntryProgram.run
        ((first, second), coordinate) =
      (decide (first = coordinate)).toNat +
        (decide (second = coordinate)).toNat :=
  rfl

/-- The polynomial-time program sending `(target, scope)` to `fixedProductScopeOneMask target
    scope`. -/
noncomputable def fixedProductScopeOneMaskProgram :
    Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding N_presentedQuadraticFixedProductScopeMasks LN) LN :=
  retainedWordRow fixedProductScopeOneMaskEntryProgram

/-- `fixedProductScopeOneMaskProgram` computes `fixedProductScopeOneMask`. -/
@[simp] theorem fixedProductScopeOneMaskProgram_run
    (target : ℕ) (scope : List ℕ) :
    fixedProductScopeOneMaskProgram.run
        (target, scope) =
      fixedProductScopeOneMask target scope :=
  rfl

/-- The polynomial-time program sending `((first, second), scope)` to `fixedProductScopeTwoMask
    first second scope`. -/
noncomputable def fixedProductScopeTwoMaskProgram :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding Pair_presentedQuadraticFixedProductScopeMasks LN) LN :=
  retainedWordRow fixedProductScopeTwoMaskEntryProgram

/-- `fixedProductScopeTwoMaskProgram` computes `fixedProductScopeTwoMask`. -/
@[simp] theorem fixedProductScopeTwoMaskProgram_run
    (first second : ℕ) (scope : List ℕ) :
    fixedProductScopeTwoMaskProgram.run
        ((first, second), scope) =
      fixedProductScopeTwoMask first second scope :=
  rfl

/-- The one-mask has the length of the scope. -/
@[simp] theorem fixedProductScopeOneMask_length
    (target : ℕ) (scope : List ℕ) :
    (fixedProductScopeOneMask target scope).length =
      scope.length := by
  simp [fixedProductScopeOneMask]

/-- The two-mask has the length of the scope. -/
@[simp] theorem fixedProductScopeTwoMask_length
    (first second : ℕ) (scope : List ℕ) :
    (fixedProductScopeTwoMask first second scope).length =
      scope.length := by
  simp [fixedProductScopeTwoMask]

end SymPlGH.Bridge
