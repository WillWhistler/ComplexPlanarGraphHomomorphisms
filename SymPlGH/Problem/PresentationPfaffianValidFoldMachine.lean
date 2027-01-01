module

public import SymPlGH.Problem.PresentationPfaffianValidStateMachine
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Fixed-field Pfaffian fold on valid skew matrices

This is the final typed interface for the fixed-field exact evaluator.
Inputs and intermediate states carry mathematical even-square/skew proofs,
which add no bits to the nested matrix word. The complete step is a
certified standard TM2 program. A polynomial-time fold needs in addition a
uniform encoded-size bound on its valid prefix states, which the
parameter below states literally.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian

/-- A proof-carrying even square skew matrix in the physical nested-list
representation. -/
abbrev PresentedSkewEvenRows
    {d : ℕ} (P : Presentation d) :=
  {rows : List (List P.K) //
    IsPresentedSkewEvenRows P rows}

/-- The bit encoding of `PresentedSkewEvenRows P`. -/
noncomputable def presentedSkewEvenRowsEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PresentedSkewEvenRows P) :=
  BitEncoding.restrict
    (presentationNumericMatrixEncoding P)
    (IsPresentedSkewEvenRows P)

/-- Valid skew rows are encoded as their rows. -/
@[simp] theorem presentedSkewEvenRowsEncoding_encode
    {d : ℕ} (P : Presentation d)
    (rows : PresentedSkewEvenRows P) :
    (presentedSkewEvenRowsEncoding P).encode rows =
      (presentationNumericMatrixEncoding P).encode rows.val :=
  rfl

noncomputable abbrev PresentationPfaffianValidFoldMachine.rowEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
open PresentationPfaffianValidFoldMachine

/-- The polynomial-time program sending `(state, marker)` to `(presentedPfaffianStepProgram P).run
    state`. -/
noncomputable def presentedPfaffianFoldClient
    {d : ℕ} (P : Presentation d) :
    Program
      (PresentedPfaffianState P × List P.K)
      (PresentedPfaffianState P)
      (prodBitEncoding
        (presentedPfaffianStateEncoding P)
        (rowEncoding P))
      (presentedPfaffianStateEncoding P) :=
  (presentedPfaffianStepProgram P).comp
    (projectFirst
      (presentedPfaffianStateEncoding P)
      (rowEncoding P))

/-- The valid fold client performs one presented Pfaffian step. -/
@[simp] theorem presentedPfaffianFoldClient_run
    {d : ℕ} (P : Presentation d)
    (state : PresentedPfaffianState P)
    (marker : List P.K) :
    (presentedPfaffianFoldClient P).run
        (state, marker) =
      (presentedPfaffianStepProgram P).run state :=
  rfl

/-- Prefix-state bound on **valid** skew matrices. The typed host is free
of arbitrary malformed nested lists; the bound is a hypothesis. -/
def PresentedPfaffianIntermediateSizeBound
    {d : ℕ} (P : Presentation d)
    (budgetConstant exponent : ℕ) : Prop :=
  IntermediateStateSizeBound
    (presentedPfaffianStateEncoding P)
    (rowEncoding P)
    (presentedPfaffianFoldClient P).run
    (monomialMajorant budgetConstant exponent)

/-- Attach accumulator one to a valid matrix, preserving the exact word
of the underlying raw product. -/
noncomputable def presentedPfaffianInitialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PresentedSkewEvenRows P)
      (PresentedPfaffianState P)
      (presentedSkewEvenRowsEncoding P)
      (presentedPfaffianStateEncoding P) := by
  let rawEncoding := presentationNumericMatrixEncoding P
  let raw := (Program.identity rawEncoding).fanout
    (constant rawEncoding P.bitEncoding 1)
  let function : PresentedSkewEvenRows P →
      PresentedPfaffianState P :=
    fun rows => ⟨(rows.val, 1), rows.property⟩
  exact
    { run := function
      outputSize :=
        PolynomialOutputSize.transport_encoding
          Subtype.val function
          (fun _ => rfl)
          (fun rows => rfl)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          Subtype.val function
          (fun _ => rfl)
          (fun rows => rfl)
          raw.polytime }

/-- Running `presentedPfaffianInitialProgram` on `rows` returns `⟨(rows.val, 1), rows.property⟩`. -/
@[simp] theorem presentedPfaffianInitialProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : PresentedSkewEvenRows P) :
    (presentedPfaffianInitialProgram P).run rows =
      ⟨(rows.val, 1), rows.property⟩ :=
  rfl

/-- Erase a valid matrix proof while preserving the physical word. -/
noncomputable def presentedSkewEvenRowsValueProgram
    {d : ℕ} (P : Presentation d) :
    Program (PresentedSkewEvenRows P)
      (List (List P.K))
      (presentedSkewEvenRowsEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let raw := Program.identity
    (presentationNumericMatrixEncoding P)
  exact
    { run := Subtype.val
      outputSize :=
        PolynomialOutputSize.transport_encoding
          Subtype.val Subtype.val
          (fun _ => rfl) (fun _ => rfl)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          Subtype.val Subtype.val
          (fun _ => rfl) (fun _ => rfl)
          raw.polytime }

/-- Read the field accumulator from a valid state using the same raw
product projection machine. -/
noncomputable def presentedPfaffianAccumulatorProgram
    {d : ℕ} (P : Presentation d) :
    Program (PresentedPfaffianState P) P.K
      (presentedPfaffianStateEncoding P)
      P.bitEncoding := by
  let raw := projectSecond
    (presentationNumericMatrixEncoding P)
    P.bitEncoding
  exact
    { run := fun state => state.val.2
      outputSize :=
        PolynomialOutputSize.transport_encoding
          Subtype.val (fun state => state.val.2)
          (fun _ => rfl) (fun _ => rfl)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          Subtype.val (fun state => state.val.2)
          (fun _ => rfl) (fun _ => rfl)
          raw.polytime }

/-- Running `presentedPfaffianAccumulatorProgram` on `state` returns `state.val.2`. -/
@[simp] theorem presentedPfaffianAccumulatorProgram_run
    {d : ℕ} (P : Presentation d)
    (state : PresentedPfaffianState P) :
    (presentedPfaffianAccumulatorProgram P).run state =
      state.val.2 :=
  rfl

/-- Semantic finite fold over the valid-state transition. -/
noncomputable def presentedPfaffianFold
    {d : ℕ} (P : Presentation d)
    (rows : PresentedSkewEvenRows P) : P.K :=
  let initial :=
    (presentedPfaffianInitialProgram P).run rows
  let final := rows.val.foldl
    (fun state _ =>
      (presentedPfaffianStepProgram P).run state)
    initial
  final.val.2

/-- Standard TM2 Pfaffian evaluator, conditional only on the literal
valid-state intermediate-size bound. -/
noncomputable def presentedPfaffianFoldProgram
    {d : ℕ} (P : Presentation d)
    (budgetConstant exponent : ℕ)
    (hstate : PresentedPfaffianIntermediateSizeBound
      P budgetConstant exponent) :
    Program (PresentedSkewEvenRows P) P.K
      (presentedSkewEvenRowsEncoding P)
      P.bitEncoding := by
  let withMarkers :=
    (presentedPfaffianInitialProgram P).fanout
      (presentedSkewEvenRowsValueProgram P)
  let fold := threadedListFold
    (presentedPfaffianStateEncoding P)
    (rowEncoding P)
    (presentedPfaffianFoldClient P)
    budgetConstant exponent hstate
  exact ((presentedPfaffianAccumulatorProgram P).comp
    (fold.comp withMarkers)).transport
      (presentedPfaffianFold P)
      (by
        intro rows
        simp [presentedPfaffianFold, withMarkers,
          fold, foldWords,
          presentedPfaffianFoldClient,
          presentedSkewEvenRowsValueProgram,
          presentedPfaffianAccumulatorProgram])

/-- Running `presentedPfaffianFoldProgram` on `rows` returns `presentedPfaffianFold P rows`. -/
@[simp] theorem presentedPfaffianFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (budgetConstant exponent : ℕ)
    (hstate : PresentedPfaffianIntermediateSizeBound
      P budgetConstant exponent)
    (rows : PresentedSkewEvenRows P) :
    (presentedPfaffianFoldProgram
      P budgetConstant exponent hstate).run rows =
      presentedPfaffianFold P rows :=
  rfl

/-- Folding the presented step program over markers computes the numeric Pfaffian steps. -/
theorem foldl_presentedPfaffianStep_val
    {d : ℕ} (P : Presentation d)
    (markers : List (List P.K))
    (state : PresentedPfaffianState P) :
    (markers.foldl
      (fun state _ =>
        (presentedPfaffianStepProgram P).run state)
      state).val =
    markers.foldl
      (fun state _ => presentationNumericPfaffianStep P state)
      state.val := by
  induction markers generalizing state with
  | nil => rfl
  | cons marker markers ih =>
      simpa only [List.foldl_cons,
        presentedPfaffianStepProgram_run]
        using ih ((presentedPfaffianStepProgram P).run state)

/-- The valid-state semantic evaluator agrees with the
physical fold on the underlying nested matrix word. -/
theorem presentedPfaffianFold_eq_numericFold
    {d : ℕ} (P : Presentation d)
    (rows : PresentedSkewEvenRows P) :
    presentedPfaffianFold P rows =
      presentationNumericPfaffianFold P rows.val := by
  simp only [presentedPfaffianFold,
    presentationNumericPfaffianFold,
    presentedPfaffianInitialProgram_run]
  rw [foldl_presentedPfaffianStep_val]

end SymPlGH.Problem
