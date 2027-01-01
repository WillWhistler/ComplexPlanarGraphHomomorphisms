module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticTrace
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Total costed terminal candidate for a public repeated scope

The physical terminal route accepts a positive-width permutation
table. At zero distinct width its output is discarded by the later
branch selector. We print a fixed one-wire identity row in that case.
The positive case is exactly the certified terminal row.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Decide zero first-occurrence width from the physical public scope
word. -/
noncomputable def publicRepeatedZeroWidthProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedScopeInput L) Bool
      (publicRepeatedScopeInputBitEncoding L) boolBitEncoding := by
  let raw := publicRepeatedRawConstraintProgram L
  let first := RawConstraint.firstScopeProgram.comp raw
  let length := (lengthFramedList natBitEncoding).comp first
  let one := constant (publicRepeatedScopeInputBitEncoding L)
    natBitEncoding 1
  exact lessThan.comp (length.fanout one)

/-- The zero width program decides whether a repeated scope has width zero. -/
@[simp] theorem publicRepeatedZeroWidthProgram_run
    (L : WeightedLanguage F d)
    (input : PublicRepeatedScopeInput L) :
    (publicRepeatedZeroWidthProgram L).run input =
      decide (input.val.val.1.firstScope.length = 0) := by
  simp [publicRepeatedZeroWidthProgram, Nat.lt_one_iff,
    decide_eq_true_eq]

/-- The total raw row is the true terminal row at positive width.
At zero width it is the fixed `[0]` permutation of one dummy wire. -/
noncomputable def publicRepeatedTerminalOrDummyRowProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedScopeInput L) (List ℕ)
      (publicRepeatedScopeInputBitEncoding L)
      (listBitEncoding natBitEncoding) := by
  let zero := publicRepeatedZeroWidthProgram L
  let terminal := publicConstraintTerminalRowProgram.comp
    (publicRepeatedRawConstraintProgram L)
  let dummy := constant (publicRepeatedScopeInputBitEncoding L)
    (listBitEncoding natBitEncoding) [0]
  exact (selectByBool (listBitEncoding natBitEncoding)).comp
    (zero.fanout (dummy.fanout terminal))

/-- The terminal row program returns a dummy row for constraints with empty first scope. -/
@[simp] theorem publicRepeatedTerminalOrDummyRowProgram_run
    (L : WeightedLanguage F d)
    (input : PublicRepeatedScopeInput L) :
    (publicRepeatedTerminalOrDummyRowProgram L).run input =
      if input.val.val.1.firstScope.length = 0 then [0]
      else publicConstraintTerminalRowProgram.run
        input.val.val.1 := by
  simp [publicRepeatedTerminalOrDummyRowProgram]

/-- Every output row has a positive-width permutation witness,
including the deliberately harmless zero-width dummy candidate. -/
theorem publicRepeatedTerminalOrDummyRow_valid
    (L : WeightedLanguage F d)
    (input : PublicRepeatedScopeInput L) :
    ∃ n : ℕ, ∃ permutation : Equiv.Perm (Fin (n + 1)),
      (publicRepeatedTerminalOrDummyRowProgram L).run input =
        List.ofFn (fun index : Fin (n + 1) =>
          (permutation index).val) := by
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · rw [publicRepeatedTerminalOrDummyRowProgram_run,
      ite_eq_left hzero]
    refine ⟨0, 1, ?_⟩
    decide
  · let positive : PublicRepeatedPositiveInput L :=
      ⟨input, Nat.pos_of_ne_zero hzero⟩
    rw [publicRepeatedTerminalOrDummyRowProgram_run,
      ite_eq_right hzero]
    rw [← positive.certifiedTerminalRow_val]
    exact positive.certifiedTerminalRow.property

/-- Erase the permutation witness from the same physical numeric
row, then run the certified table writer. -/
noncomputable def publicRepeatedTerminalOrDummyTableProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedScopeInput L) FinitePermutationTable
      (publicRepeatedScopeInputBitEncoding L)
      finitePermutationTableBitEncoding :=
  certifiedNumericRouteRowTableProgram.comp
    ((publicRepeatedTerminalOrDummyRowProgram L).certifyOutput
      (publicRepeatedTerminalOrDummyRow_valid L))

/-- On a positive-width source, the total candidate is exactly the
original public terminal table. -/
theorem publicRepeatedTerminalOrDummyTableProgram_run_positive
    (L : WeightedLanguage F d)
    (input : PublicRepeatedScopeInput L)
    (hpositive : 0 < input.val.val.1.firstScope.length) :
    (publicRepeatedTerminalOrDummyTableProgram L).run input =
      (publicRepeatedTerminalTableProgram L).run
        ⟨input, hpositive⟩ := by
  let positive : PublicRepeatedPositiveInput L :=
    ⟨input, hpositive⟩
  have hzero : input.val.val.1.firstScope.length ≠ 0 :=
    Nat.ne_of_gt hpositive
  have hrow :
      (⟨(publicRepeatedTerminalOrDummyRowProgram L).run input,
          publicRepeatedTerminalOrDummyRow_valid L input⟩ :
            CertifiedNumericRouteRow) =
        positive.certifiedTerminalRow := by
    apply Subtype.ext
    change (publicRepeatedTerminalOrDummyRowProgram L).run input =
      positive.certifiedTerminalRow.val
    rw [publicRepeatedTerminalOrDummyRowProgram_run,
      ite_eq_right hzero]
    exact positive.certifiedTerminalRow_val.symm
  change CertifiedNumericRouteRow.toFinitePermutationTable
      (⟨(publicRepeatedTerminalOrDummyRowProgram L).run input,
        publicRepeatedTerminalOrDummyRow_valid L input⟩ :
          CertifiedNumericRouteRow) =
      CertifiedNumericRouteRow.toFinitePermutationTable
        positive.certifiedTerminalRow
  rw [hrow]

end SymPlGH.Bridge
