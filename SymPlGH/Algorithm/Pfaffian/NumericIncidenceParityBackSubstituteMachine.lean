module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsMachine
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Standard-machine Boolean back-substitution

The pivot table is reversed physically. A threaded fold prepends each
solved bit to the suffix already computed. Every update appends only one
bit to the state, giving a linear prefix-size envelope.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericIncidenceParityBackSubstituteMachine.B := boolBitEncoding
open NumericIncidenceParityBackSubstituteMachine
abbrev NumericIncidenceParityBackSubstituteMachine.LB := listBitEncoding B
abbrev NumericIncidenceParityBackSubstituteMachine.R := prodBitEncoding LB B
abbrev NumericIncidenceParityBackSubstituteMachine.O := optionBitEncoding R
abbrev NumericIncidenceParityBackSubstituteMachine.BS := listBitEncoding O
abbrev NumericIncidenceParityBackSubstituteMachine.I := prodBitEncoding LB O

/-- Prepend one solved bit from an optional triangular pivot. -/
def boolBackSubstituteStep
    (input : List Bool × Option BoolParityRow) : List Bool :=
  let bit := match input.2 with
    | none => false
    | some row => row.2 ^^ boolDot row.1 input.1
  bit :: input.1

noncomputable def NumericIncidenceParityBackSubstituteMachine.xorProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 ^^ input.2)

/-- One standard-machine back-substitution column update. -/
noncomputable def boolBackSubstituteStepProgram :
    Program (List Bool × Option BoolParityRow) (List Bool) I LB := by
  let values := projectFirst LB O
  let entry := projectSecond LB O
  let present := (optionIsSomeProgram R).comp entry
  let row := (optionGetD R ([], false)).comp entry
  let coeff := (projectFirst LB B).comp row
  let rhs := (projectSecond LB B).comp row
  let dot := boolDotProgram.comp (coeff.fanout values)
  let pivotBit := xorProgram.comp (rhs.fanout dot)
  let zero := constant I B false
  let bit := (selectByBool B).comp
    (present.fanout (pivotBit.fanout zero))
  let singleton := (singletonFramedList B).comp bit
  exact ((appendFramedList B).comp
    (singleton.fanout values)).transport
      boolBackSubstituteStep
      (by
        rintro ⟨valuesValue, entryValue⟩
        cases entryValue <;>
          simp [boolBackSubstituteStep, values, entry,
            present, row, coeff, rhs, dot,
            pivotBit, zero, bit, singleton, xorProgram])

/-- The back-substitution step program computes the back-substitution step. -/
@[simp] theorem boolBackSubstituteStepProgram_run
    (values : List Bool) (entry : Option BoolParityRow) :
    boolBackSubstituteStepProgram.run (values, entry) =
      boolBackSubstituteStep (values, entry) := rfl

private theorem boolBackSubstituteStep_length
    (values : List Bool) (entry : Option BoolParityRow) :
    (boolBackSubstituteStep (values, entry)).length =
      values.length + 1 := by
  simp [boolBackSubstituteStep]

private theorem boolBackSubstituteFold_length
    (values : List Bool) (entries : BoolParityBasis) :
    (entries.foldl
      (fun state entry => boolBackSubstituteStep (state, entry)) values).length =
      values.length + entries.length := by
  induction entries generalizing values with
  | nil => simp
  | cons entry rest ih =>
      simp only [List.foldl_cons, List.length_cons,
        ih, boolBackSubstituteStep_length]
      omega

private theorem boolList_size (values : List Bool) :
    LB.size values = 4 * values.length + 2 := by
  induction values with
  | nil => simp [listEncodingTokenCount]
  | cons bit rest ih =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        boolBitEncoding_size] at ih ⊢
      omega

private theorem basis_length_le_size (entries : BoolParityBasis) :
    entries.length ≤ BS.size entries := by
  induction entries with
  | nil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons entry rest ih =>
      simp [listBitEncoding_size, listEncodingTokenCount] at ih ⊢
      omega

theorem boolBackSubstituteStep_prefixSizeBound :
    IntermediateStateSizeBound LB O
      boolBackSubstituteStepProgram.run (monomialMajorant 4 1) := by
  intro initial entries consumed remaining hprefix
  let n := (inputEncoding LB O).size (initial, entries)
  have hn : n = 2 * LB.size initial + 1 + BS.size entries := by
    simp [n]
  have hprefixSize : BS.size consumed ≤ BS.size entries := by
    have h := listBitEncoding_size_take_le O entries consumed.length
    rw [hprefix] at h
    simpa [hprefix] using h
  have hlength := (basis_length_le_size consumed).trans hprefixSize
  simp only [stateAfter, monomialMajorant_eval,
    boolBackSubstituteStepProgram_run, one_mul, pow_one]
  rw [boolList_size, boolBackSubstituteFold_length]
  have hinit := boolList_size initial
  change 4 * (initial.length + consumed.length) + 2 ≤
    4 * (n + 1)
  omega

theorem boolBackSubstitute_fold_reverse
    (basis : BoolParityBasis) :
    basis.reverse.foldl
      (fun values entry => boolBackSubstituteStep (values, entry)) [] =
      boolBasisBackSubstitute basis := by
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      rw [List.reverse_cons, List.foldl_append]
      simp only [ih, List.foldl_cons, List.foldl_nil]
      cases entry <;>
        simp [boolBackSubstituteStep,
          boolBasisBackSubstitute]

/-- Complete standard two-tape polynomial-time triangular
back-substitution with free variables set to zero. -/
noncomputable def boolBackSubstituteProgram :
    Program BoolParityBasis (List Bool) BS LB := by
  let initial := constant BS LB []
  let reversed := reverseFramedList O
  let loop := threadedListFold LB O
    boolBackSubstituteStepProgram 4 1
    boolBackSubstituteStep_prefixSizeBound
  exact (loop.comp (initial.fanout reversed)).transport
    boolBasisBackSubstitute
    (by
      intro basis
      simpa [loop, initial, reversed,
        foldWords_eq_stateAfter, stateAfter] using
        boolBackSubstitute_fold_reverse basis)

/-- The back-substitution program computes the back substitution of a parity basis. -/
@[simp] theorem boolBackSubstituteProgram_run
    (basis : BoolParityBasis) :
    boolBackSubstituteProgram.run basis =
      boolBasisBackSubstitute basis := rfl

end SymPlGH.Algorithm.Pfaffian
