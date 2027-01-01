module

public import SymPlGH.Problem.PresentationPfaffianStepMachine
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Finite fixed-field Pfaffian elimination fold

The complete pivot step is already an unconditional standard TM2 Program.
To repeat it, the generic threaded-list host requires one bound on every
intermediate state. This module states that bound literally and derives
the resulting standard TM2 evaluator as a conditional construction. The
fold scans one physical input row per step; empty matrices are terminal,
so a square matrix of order `2m` receives at least `m` pivot slots.

The size hypothesis is the remaining arithmetic invariant. A one-step
polynomial bound cannot be iterated without it. The intended proof uses
selected minors of the original matrix, with a guard for malformed inputs.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev PresentationPfaffianFoldMachine.matrixEncoding {d : ℕ}
    (P : Presentation d) :=
  presentationNumericMatrixEncoding P
open PresentationPfaffianFoldMachine
noncomputable abbrev PresentationPfaffianFoldMachine.rowEncoding {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev PresentationPfaffianFoldMachine.stateEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (matrixEncoding P) P.bitEncoding

/-- The pivot step ignores each input marker; the physical marker frames
pay for a finite number of calls to the standard machine. -/
noncomputable def presentationPfaffianFoldClient
    {d : ℕ} (P : Presentation d) :
    Program
      ((List (List P.K) × P.K) × List P.K)
      (List (List P.K) × P.K)
      (prodBitEncoding (stateEncoding P) (rowEncoding P))
      (stateEncoding P) :=
  (presentationNumericPfaffianStepProgram P).comp
    (projectFirst (stateEncoding P) (rowEncoding P))

/-- The fold client performs one Pfaffian step. -/
@[simp] theorem presentationPfaffianFoldClient_run
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K)
    (marker : List P.K) :
    (presentationPfaffianFoldClient P).run
        (state, marker) =
      presentationNumericPfaffianStep P state :=
  rfl

/-- The exact prefix-size obligation for the repeated fixed-field step.
This quantifies over all public threaded-fold inputs, including malformed
states, as required by a global polynomial-time TM2 certificate. -/
def PresentationPfaffianIntermediateSizeBound
    {d : ℕ} (P : Presentation d)
    (constant exponent : ℕ) : Prop :=
  IntermediateStateSizeBound
    (stateEncoding P) (rowEncoding P)
    (presentationPfaffianFoldClient P).run
    (monomialMajorant constant exponent)

/-- Run one pivot slot for every physical row, starting with accumulator
one. This semantic function is total on arbitrary nested field lists. -/
noncomputable def presentationNumericPfaffianFold
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) : P.K :=
  (matrix.foldl
    (fun state _ => presentationNumericPfaffianStep P state)
    (matrix, 1)).2

/-- Conditional standard TM2 evaluator. The sole hypothesis is the
literal intermediate-state bound needed by the audited threaded host;
every individual field and matrix operation is certified. -/
noncomputable def presentationNumericPfaffianFoldProgram
    {d : ℕ} (P : Presentation d)
    (budgetConstant exponent : ℕ)
    (hstate : PresentationPfaffianIntermediateSizeBound
      P budgetConstant exponent) :
    Program (List (List P.K)) P.K
      (matrixEncoding P) P.bitEncoding := by
  let encoding := matrixEncoding P
  let initial : Program _ _ encoding (stateEncoding P) :=
    (Program.identity encoding).fanout
      (constant encoding P.bitEncoding 1)
  let withMarkers : Program _ _ encoding
      (prodBitEncoding (stateEncoding P)
        (listBitEncoding (rowEncoding P))) :=
    initial.fanout (Program.identity encoding)
  let fold := threadedListFold
    (stateEncoding P) (rowEncoding P)
    (presentationPfaffianFoldClient P)
    budgetConstant exponent hstate
  let result := projectSecond (matrixEncoding P) P.bitEncoding
  exact (result.comp (fold.comp withMarkers)).transport
    (presentationNumericPfaffianFold P)
    (by
      intro matrix
      simp [presentationNumericPfaffianFold,
        withMarkers, initial, fold, result,
        foldWords, presentationPfaffianFoldClient])

/-- The fold program computes the numeric Pfaffian fold of the matrix rows. -/
@[simp] theorem presentationNumericPfaffianFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (budgetConstant exponent : ℕ)
    (hstate : PresentationPfaffianIntermediateSizeBound
      P budgetConstant exponent)
    (matrix : List (List P.K)) :
    (presentationNumericPfaffianFoldProgram
      P budgetConstant exponent hstate).run matrix =
        presentationNumericPfaffianFold P matrix :=
  rfl

end SymPlGH.Problem
