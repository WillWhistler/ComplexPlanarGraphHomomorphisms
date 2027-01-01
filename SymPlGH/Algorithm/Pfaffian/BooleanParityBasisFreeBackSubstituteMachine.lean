module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeEquiv
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBackSubstituteMachine
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# Standard-machine free-column back substitution

The triangular Boolean parity basis is scanned from right to left. A
framed list supplies one Boolean value per free column, in left-to-right
column order. The machine reverses that list once and consumes one bit
at each unpivoted column. The program is total on malformed lengths;
its exact semantic theorem uses the declared free-column count.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev BooleanParityBasisFreeBackSubstituteMachine.B := boolBitEncoding
open BooleanParityBasisFreeBackSubstituteMachine
abbrev BooleanParityBasisFreeBackSubstituteMachine.LB := listBitEncoding B
abbrev BooleanParityBasisFreeBackSubstituteMachine.R := prodBitEncoding LB B
abbrev BooleanParityBasisFreeBackSubstituteMachine.O := optionBitEncoding R
abbrev BooleanParityBasisFreeBackSubstituteMachine.BS := listBitEncoding O
abbrev BooleanParityBasisFreeBackSubstituteMachine.S := prodBitEncoding LB LB
abbrev BooleanParityBasisFreeBackSubstituteMachine.I := prodBitEncoding S O

noncomputable def retainSecondBitProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ Prod.snd

theorem retain_second_bit_prefix_bound :
    IntermediateStateSizeBound B B retainSecondBitProgram.run
      (monomialMajorant 1 0) := by
  intro initial entries consumed remaining hprefix
  simp [monomialMajorant_eval]

/-- Extract the first Boolean from a physically framed list, with a
false default on the empty list. -/
noncomputable def boolFramedHeadDProgram :
    Program (List Bool) Bool LB B := by
  let initial := constant LB B false
  let reversed := reverseFramedList B
  let loop := threadedListFold B B
    retainSecondBitProgram 1 0 retain_second_bit_prefix_bound
  exact (loop.comp (initial.fanout reversed)).transport
    (fun values => values.headD false)
    (by
      intro values
      cases values with
      | nil => rfl
      | cons bit bits =>
          simp [loop, initial, reversed,
            foldWords_eq_stateAfter, stateAfter,
            List.reverse_cons, List.foldl_append,
            retainSecondBitProgram])

/-- The framed head program returns the first value, or `false` for the empty list. -/
@[simp] theorem boolFramedHeadDProgram_run (values : List Bool) :
    boolFramedHeadDProgram.run values = values.headD false := rfl

/-- One reverse-column update. The second list is the still-unused,
reversed row of free-column values. -/
def boolFreeBackStep
    (input : (List Bool × List Bool) × Option BoolParityRow) :
    List Bool × List Bool :=
  match input.2 with
  | none => (input.1.2.headD false :: input.1.1, input.1.2.tail)
  | some row =>
      ((row.2 ^^ boolDot row.1 input.1.1) :: input.1.1,
        input.1.2)

noncomputable def BooleanParityBasisFreeBackSubstituteMachine.xorProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 ^^ input.2)

/-- Standard two-tape implementation of one reverse-column update. -/
noncomputable def boolFreeBackStepProgram :
    Program ((List Bool × List Bool) × Option BoolParityRow)
      (List Bool × List Bool) I S := by
  let state := projectFirst S O
  let entry := projectSecond S O
  let values := (projectFirst LB LB).comp state
  let free := (projectSecond LB LB).comp state
  let present := (optionIsSomeProgram R).comp entry
  let row := (optionGetD R ([], false)).comp entry
  let coeff := (projectFirst LB B).comp row
  let rhs := (projectSecond LB B).comp row
  let dot := boolDotProgram.comp (coeff.fanout values)
  let pivotBit := xorProgram.comp (rhs.fanout dot)
  let freeBit := boolFramedHeadDProgram.comp free
  let pivotValues := (appendFramedList B).comp
    (((singletonFramedList B).comp pivotBit).fanout values)
  let freeValues := (appendFramedList B).comp
    (((singletonFramedList B).comp freeBit).fanout values)
  let freeTail := (dropFirstFramedList B).comp free
  let pivotState := pivotValues.fanout free
  let freeState := freeValues.fanout freeTail
  exact ((selectByBool S).comp
    (present.fanout (pivotState.fanout freeState))).transport
      boolFreeBackStep
      (by
        rintro ⟨⟨valuesValue, freeValue⟩, entryValue⟩
        cases entryValue <;>
          simp [boolFreeBackStep, present, row, coeff, rhs,
            dot, pivotBit, freeBit, pivotValues, freeValues,
            freeTail, pivotState, freeState, xorProgram,
            values, free, state, entry])

/-- The free back-substitution step program computes the free back-substitution step. -/
@[simp] theorem boolFreeBackStepProgram_run
    (values free : List Bool) (entry : Option BoolParityRow) :
    boolFreeBackStepProgram.run ((values, free), entry) =
      boolFreeBackStep ((values, free), entry) := rfl

private theorem boolFreeBackStep_values_length
    (state : List Bool × List Bool)
    (entry : Option BoolParityRow) :
    (boolFreeBackStep (state, entry)).1.length =
      state.1.length + 1 := by
  cases entry <;> simp [boolFreeBackStep]

private theorem boolFreeBackStep_free_length_le
    (state : List Bool × List Bool)
    (entry : Option BoolParityRow) :
    (boolFreeBackStep (state, entry)).2.length ≤
      state.2.length := by
  cases entry with
  | none => simp [boolFreeBackStep]
  | some row => simp [boolFreeBackStep]

private theorem boolFreeBackFold_values_length
    (initial : List Bool × List Bool)
    (entries : BoolParityBasis) :
    ((entries.foldl
      (fun state entry => boolFreeBackStep (state, entry))
        initial).1).length = initial.1.length + entries.length := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry rest ih =>
      rw [List.foldl_cons, ih]
      rw [boolFreeBackStep_values_length]
      simp only [List.length_cons]
      omega

private theorem boolFreeBackFold_free_length_le
    (initial : List Bool × List Bool)
    (entries : BoolParityBasis) :
    ((entries.foldl
      (fun state entry => boolFreeBackStep (state, entry))
        initial).2).length ≤ initial.2.length := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry rest ih =>
      rw [List.foldl_cons]
      exact (ih _).trans (boolFreeBackStep_free_length_le initial entry)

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

theorem boolFreeBackStep_prefixSizeBound :
    IntermediateStateSizeBound S O
      boolFreeBackStepProgram.run (monomialMajorant 8 1) := by
  intro initial entries consumed remaining hprefix
  let n := (inputEncoding S O).size (initial, entries)
  have hn : n = 2 * S.size initial + 1 + BS.size entries := by
    simp [n]
  have hprefixSize : BS.size consumed ≤ BS.size entries := by
    have h := listBitEncoding_size_take_le O entries consumed.length
    rw [hprefix] at h
    simpa [hprefix] using h
  have hcount : consumed.length ≤ BS.size entries :=
    (basis_length_le_size consumed).trans hprefixSize
  have hstep :
      (fun state entry => boolFreeBackStepProgram.run (state, entry)) =
      (fun state entry => boolFreeBackStep (state, entry)) := by
    funext state entry
    rcases state with ⟨values, free⟩
    rfl
  have hvalues := boolFreeBackFold_values_length initial consumed
  have hfree := boolFreeBackFold_free_length_le initial consumed
  simp only [stateAfter, monomialMajorant_eval,
    hstep, pow_one]
  have hinFirst := boolList_size initial.1
  have hinSecond := boolList_size initial.2
  have houtFirst := boolList_size
    (consumed.foldl
      (fun state entry => boolFreeBackStep (state, entry))
        initial).1
  have houtSecond := boolList_size
    (consumed.foldl
      (fun state entry => boolFreeBackStep (state, entry))
        initial).2
  simp only [S, prodBitEncoding_size] at hn ⊢
  rw [← hn]
  omega

/-- The physical reverse-column scan is total on all framed words. -/
noncomputable def boolBasisBackSubstituteFreeProgram :
    Program (BoolParityBasis × List Bool) (List Bool)
      (prodBitEncoding BS LB) LB := by
  let basis := projectFirst BS LB
  let free := projectSecond BS LB
  let empty := constant (prodBitEncoding BS LB) LB []
  let reverseFree := (reverseFramedList B).comp free
  let initial := empty.fanout reverseFree
  let reverseBasis := (reverseFramedList O).comp basis
  let loop := threadedListFold S O
    boolFreeBackStepProgram 8 1
    boolFreeBackStep_prefixSizeBound
  exact (projectFirst LB LB).comp
    (loop.comp (initial.fanout reverseBasis))

/-- Exact operational meaning of the total costed program. -/
@[simp] theorem boolBasisBackSubstituteFreeProgram_run
    (basis : BoolParityBasis) (free : List Bool) :
    boolBasisBackSubstituteFreeProgram.run (basis, free) =
      ((basis.reverse.foldl
        (fun state entry => boolFreeBackStep (state, entry))
        ([], free.reverse)).1) := rfl

private theorem boolFreeBackFold_withReserve
    (basis : BoolParityBasis) (free reserve : List Bool)
    (hlen : free.length = boolBasisFreeCount basis) :
    basis.reverse.foldl
      (fun state entry => boolFreeBackStep (state, entry))
      ([], free.reverse ++ reserve) =
        (boolBasisBackSubstituteFree basis free, reserve) := by
  induction basis generalizing free reserve with
  | nil =>
      have hnil : free = [] := List.length_eq_zero_iff.mp hlen
      subst free
      rfl
  | cons entry rest ih =>
      cases entry with
      | none =>
          cases free with
          | nil => simp [boolBasisFreeCount] at hlen
          | cons bit bits =>
              have htail : bits.length = boolBasisFreeCount rest := by
                simpa [boolBasisFreeCount] using hlen
              simp only [List.reverse_cons, List.foldl_append,
                List.foldl_cons, List.foldl_nil,
                List.append_assoc, List.singleton_append]
              rw [ih bits (bit :: reserve) htail]
              simp [boolFreeBackStep,
                boolBasisBackSubstituteFree]
      | some row =>
          have htail : free.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hlen
          simp only [List.reverse_cons, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          rw [ih free reserve htail]
          simp [boolFreeBackStep,
            boolBasisBackSubstituteFree]

/-- The costed program prints the unique assignment belonging to the
specified free-column row whenever the row has the declared length. -/
theorem boolBasisBackSubstituteFreeProgram_correct
    (basis : BoolParityBasis) (free : List Bool)
    (hlen : free.length = boolBasisFreeCount basis) :
    boolBasisBackSubstituteFreeProgram.run (basis, free) =
      boolBasisBackSubstituteFree basis free := by
  rw [boolBasisBackSubstituteFreeProgram_run]
  simpa using congrArg Prod.fst
    (boolFreeBackFold_withReserve basis free [] hlen)

end SymPlGH.Algorithm.Pfaffian
