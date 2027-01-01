module

public import SymPlGH.Problem.Counting.CountingVerifierAcceptingFinalCircuit

/-!
# Local symbolic coding of the verifier's paired input word

Every symbol of the verifier's public paired input is either fixed by
the source word or selected by one witness bit. A symbolic cell
therefore has a constant-size equality formula. List lookup adds a
constant blank case, so every initial-stack one-hot bit can be
expressed with a bound independent of input and witness length.
-/

@[expose] public section

namespace SymPlGH.Problem.SymbolicInputWord

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Statement

/-- A finite-alphabet cell that is fixed or selected by one Boolean
witness input wire. -/
inductive Cell (α : Type*) (inputs : ℕ) where
  | fixed : α → Cell α inputs
  | choose : Fin inputs → α → α → Cell α inputs

/-- The value of a cell at an input. -/
def Cell.eval {α : Type*} {inputs : ℕ}
    (cell : Cell α inputs)
    (input : Fin inputs → Bool) : α :=
  match cell with
  | .fixed value => value
  | .choose wire onFalse onTrue =>
      if input wire then onTrue else onFalse

/-- Apply a function to the values of a cell. -/
def Cell.map {α β : Type*} {inputs : ℕ}
    (function : α → β) : Cell α inputs → Cell β inputs
  | .fixed value => .fixed (function value)
  | .choose wire onFalse onTrue =>
      .choose wire (function onFalse) (function onTrue)

/-- Evaluating a mapped symbolic cell applies the map to the evaluated cell. -/
theorem Cell.map_eval {α β : Type*} {inputs : ℕ}
    (function : α → β) (cell : Cell α inputs)
    (input : Fin inputs → Bool) :
    (cell.map function).eval input =
      function (cell.eval input) := by
  cases cell with
  | fixed value => rfl
  | choose wire onFalse onTrue =>
      cases hbit : input wire <;>
        simp [Cell.map, Cell.eval, hbit]

def CountingSymbolicInputWord.boolConstant {inputs : ℕ}
    (value : Bool) : BooleanExpression inputs :=
  if value then .trueExpr else .falseExpr
open CountingSymbolicInputWord

private theorem boolConstant_eval {inputs : ℕ}
    (value : Bool) (input : Fin inputs → Bool) :
    (boolConstant (inputs := inputs) value).eval input =
      value := by
  cases value <;> rfl

/-- Test equality of a symbolic cell with a fixed alphabet symbol. -/
noncomputable def Cell.equalFormula
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (cell : Cell α inputs) (target : α) :
    BooleanExpression inputs :=
  match cell with
  | .fixed value => boolConstant (decide (value = target))
  | .choose wire onFalse onTrue =>
      BooleanExpression.cond (.input wire)
        (boolConstant (decide (onTrue = target)))
        (boolConstant (decide (onFalse = target)))

/-- The equality formula of a cell tests whether the cell has the target value. -/
theorem Cell.equalFormula_eval
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (cell : Cell α inputs) (target : α)
    (input : Fin inputs → Bool) :
    (cell.equalFormula target).eval input =
      decide (cell.eval input = target) := by
  cases cell with
  | fixed value =>
      exact boolConstant_eval _ input
  | choose wire onFalse onTrue =>
      rw [Cell.equalFormula, BooleanExpression.eval_cond]
      cases hbit : input wire <;>
        simp [Cell.eval, hbit, BooleanExpression.eval,
          boolConstant_eval]

/-- A missing list cell has value `none`; present cells are tested
against a `some` target. -/
noncomputable def optionalEqualFormula
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (cell : Option (Cell α inputs))
    (target : Option α) : BooleanExpression inputs :=
  match cell, target with
  | none, none => .trueExpr
  | none, some _ => .falseExpr
  | some _, none => .falseExpr
  | some value, some wanted => value.equalFormula wanted

/-- The optional equality formula tests whether the optional cell has the target value. -/
theorem optionalEqualFormula_eval
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (cell : Option (Cell α inputs))
    (target : Option α)
    (input : Fin inputs → Bool) :
    (optionalEqualFormula cell target).eval input =
      decide (cell.map (fun value => value.eval input) =
        target) := by
  cases cell <;> cases target <;>
    simp [optionalEqualFormula, BooleanExpression.eval,
      Cell.equalFormula_eval]

/-- One-hot test of a symbolic word's optional indexed cell. -/
noncomputable def wordBit
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (word : List (Cell α inputs))
    (index : ℕ) (target : Option α) :
    BooleanExpression inputs :=
  optionalEqualFormula word[index]? target

/-- The word bit expression evaluates to whether the evaluated word has the entry `target` at
    `index`. -/
theorem wordBit_eval
    {α : Type*} [DecidableEq α] {inputs : ℕ}
    (word : List (Cell α inputs))
    (index : ℕ) (target : Option α)
    (input : Fin inputs → Bool) :
    (wordBit word index target).eval input =
      decide ((word.map (fun cell => cell.eval input))[index]? =
        target) := by
  rw [wordBit, optionalEqualFormula_eval,
    List.getElem?_map]

/-- Before the input-alphabet conversion, the paired source/witness
word consists of fixed brackets, source bits and punctuation, then one
symbolic cell per witness bit. -/
def pairedCells (source : List Bool) (witnessLength : ℕ) :
    List (Cell Alphabet witnessLength) :=
  [Cell.fixed Computability.Γ'.bra] ++
    source.map (fun bit => Cell.fixed (Computability.Γ'.bit bit)) ++
    [Cell.fixed Computability.Γ'.comma] ++
    List.ofFn (fun index : Fin witnessLength =>
      Cell.choose index (Computability.Γ'.bit false)
        (Computability.Γ'.bit true)) ++
    [Cell.fixed Computability.Γ'.ket]

/-- Evaluating those cells yields the exact canonical public pair
encoding, with no dependence on a tableau or machine interpretation. -/
theorem pairedCells_eval
    (source : List Bool) (witnessLength : ℕ)
    (witness : Fin witnessLength → Bool) :
    (pairedCells source witnessLength).map
        (fun cell => cell.eval witness) =
      encodeBitPair (source, List.ofFn witness) := by
  simp [pairedCells, encodeBitPair, encodePair, encodeBits,
    List.map_append, List.map_map, Cell.eval,
    List.map_ofFn, Function.comp_def]
  funext index
  cases witness index <;> rfl

/-- Convert the symbolic public alphabet to the actual fixed
verifier machine's input-stack alphabet. -/
def machineInputCells
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength : ℕ) :
    List (Cell (tm.Γ tm.k₀) witnessLength) :=
  (pairedCells source witnessLength).map (Cell.map alphabet)

/-- The input cells of the machine evaluate to the encoded input. -/
theorem machineInputCells_eval
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength : ℕ)
    (witness : Fin witnessLength → Bool) :
    (machineInputCells tm alphabet source witnessLength).map
        (fun cell => cell.eval witness) =
      (encodeBitPair (source, List.ofFn witness)).map alphabet := by
  simp only [machineInputCells, List.map_map]
  have hmap :
      (pairedCells source witnessLength).map
          (fun cell => (cell.map alphabet).eval witness) =
        (pairedCells source witnessLength).map
          (fun cell => alphabet (cell.eval witness)) := by
    congr 1
    funext cell
    exact Cell.map_eval alphabet cell witness
  calc
    _ = (pairedCells source witnessLength).map
          (fun cell => alphabet (cell.eval witness)) := by
        simpa only [Function.comp_def] using hmap
    _ = _ := by
        simpa [List.map_map, Function.comp_def]
          using congrArg (List.map alphabet)
            (pairedCells_eval source witnessLength witness)

end SymPlGH.Problem.SymbolicInputWord
