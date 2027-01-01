module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimStep
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid bounded iteration of full-phase elimination

The number of transitions is the number of physical input row frames.
The supplied unary cap is checked after every transition, and an
oversized state is reset to a fixed empty state. The generic capped
fold proves an all-input linear intermediate-state bound, so this is
an unconditional standard TM2 polynomial-time program. Exactness of
the ordinary elimination loop is stated separately under its explicit
prefix-size condition; a bound deriving that condition from a
well-formed table remains a separate proof obligation.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The initial elimination state of a table, with empty outputs. -/
def booleanFullPhaseElimInitial
    (table : BooleanFullPhaseBranchInput) :
    BooleanFullPhaseElimState :=
  (table, ([], []))

/-- The empty elimination state. -/
def booleanFullPhaseElimReset :
    BooleanFullPhaseElimState :=
  (([], []), ([], []))

/-- One transition accepts and ignores a physical row marker. The
marker controls the count of calls rather than the pivot choice. -/
noncomputable def booleanFullPhaseElimClient :
    Program
      (BooleanFullPhaseElimState × ℕ)
      BooleanFullPhaseElimState
      (prodBitEncoding booleanFullPhaseElimStateEncoding
        natBitEncoding)
      booleanFullPhaseElimStateEncoding :=
  booleanFullPhaseElimStepProgram.comp
    (projectFirst booleanFullPhaseElimStateEncoding
      natBitEncoding)

/-- One run of the elimination client performs one elimination step on the state, ignoring the
    marker. -/
@[simp] theorem booleanFullPhaseElimClient_run
    (state : BooleanFullPhaseElimState)
    (marker : ℕ) :
    booleanFullPhaseElimClient.run (state, marker) =
      booleanFullPhaseElimStep state := rfl

/-- The exact semantic guarded iteration. The row count is read from
the physically supplied matrix, and the size cap is a separate unary
input field. -/
noncomputable def booleanFullPhaseCappedElimination
    (input : ℕ × BooleanFullPhaseBranchInput) :
    BooleanFullPhaseElimState :=
  ((cappedThreadFold booleanFullPhaseElimStateEncoding
      natBitEncoding booleanFullPhaseElimClient
      booleanFullPhaseElimReset).run
    ((input.1, booleanFullPhaseElimInitial input.2),
      List.range input.2.1.length)).2

/-- An unconditional polynomial-time standard TM2 for the guarded
iteration. Its workload and cap are both visibly present in the input
word or generated from its physical row frames. -/
noncomputable def booleanFullPhaseCappedEliminationProgram :
    Program
      (ℕ × BooleanFullPhaseBranchInput)
      BooleanFullPhaseElimState
      (prodBitEncoding unaryNatBitEncoding
        booleanFullPhaseBranchInputEncoding)
      booleanFullPhaseElimStateEncoding := by
  let T := booleanFullPhaseBranchInputEncoding
  let S := booleanFullPhaseElimStateEncoding
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let I := prodBitEncoding U T
  let C := cappedThreadStateEncoding S
  let table : Program _ _ I T := projectSecond U T
  let cap : Program _ _ I U := projectFirst U T
  let initial : Program _ _ I S := by
    let empty : Program _ _ I gaussianBlockInputEncoding :=
      constant I gaussianBlockInputEncoding ([], [])
    exact table.fanout empty
  let matrix : Program _ _ I booleanMatrixEncoding :=
    (projectFirst booleanMatrixEncoding
      (listBitEncoding phase4BitEncoding)).comp table
  let markers : Program _ _ I N :=
    booleanMatrixRowIndicesProgram.comp matrix
  let foldInput : Program _ _ I
      (prodBitEncoding C N) :=
    (cap.fanout initial).fanout markers
  let folded :=
    (cappedThreadFold S natBitEncoding
      booleanFullPhaseElimClient
      booleanFullPhaseElimReset).comp foldInput
  exact ((projectSecond U S).comp folded).transport
    booleanFullPhaseCappedElimination
    (fun input => by
      rcases input with ⟨capValue, tableValue⟩
      change
        ((cappedThreadFold S natBitEncoding
          booleanFullPhaseElimClient
          booleanFullPhaseElimReset).run
            ((capValue,
              booleanFullPhaseElimInitial tableValue),
              (booleanMatrixRowIndicesProgram.run
                tableValue.1))).2 =
          booleanFullPhaseCappedElimination
            (capValue, tableValue)
      rw [booleanMatrixRowIndicesProgram_run]
      rfl)

/-- The program computes the capped elimination. -/
@[simp] theorem booleanFullPhaseCappedEliminationProgram_run
    (input : ℕ × BooleanFullPhaseBranchInput) :
    booleanFullPhaseCappedEliminationProgram.run input =
      booleanFullPhaseCappedElimination input := rfl

/-- The exact ordinary iteration agrees with the guarded machine
when every physical prefix state fits the supplied unary cap. -/
theorem booleanFullPhaseCappedElimination_eq_fold
    (cap : ℕ) (table : BooleanFullPhaseBranchInput)
    (hprefix : ∀ consumed remaining,
      List.range table.1.length = consumed ++ remaining →
      booleanFullPhaseElimStateEncoding.size
        (stateAfter booleanFullPhaseElimClient.run
          (booleanFullPhaseElimInitial table) consumed) ≤ cap) :
    booleanFullPhaseCappedElimination (cap, table) =
      foldWords booleanFullPhaseElimClient.run
        (booleanFullPhaseElimInitial table,
          List.range table.1.length) := by
  unfold booleanFullPhaseCappedElimination
  rw [cappedThreadFold_run_of_prefixBound
    booleanFullPhaseElimStateEncoding natBitEncoding
    booleanFullPhaseElimClient booleanFullPhaseElimReset
    (booleanFullPhaseElimInitial table) cap
    (List.range table.1.length) hprefix]

end SymPlGH.Complexity.Structured
