module

public import SymPlGH.Problem.PresentationPfaffianFoldCorrect
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Complexity.EncodingTransport

/-!
# Proof-carrying skew states for Pfaffian elimination

The generic threaded TM2 host quantifies over every initial state. An
unrestricted nested list includes malformed nonskew matrices, for which
the skew Schur recurrence has no known polynomial intermediate-size
bound. We therefore encode a subtype whose matrix is explicitly the row
enumeration of an even square skew matrix. The proof is erased by the
bit encoding: its word is exactly the original nested matrix word.

The certified physical pivot step preserves this subtype. Thus the
threaded-fold size bound only ranges over valid skew
matrices and arbitrary field accumulators. No runtime validity test is
assumed or needed for encoded valid inputs.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A nested list that is exactly the rows of an even square skew
matrix over the chosen fixed presentation. -/
def IsPresentedSkewEvenRows
    {d : ℕ} (P : Presentation d)
    (rows : List (List P.K)) : Prop :=
  ∃ m : ℕ,
    ∃ matrix : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K,
      rows = presentationMatrixRows matrix ∧
        ∀ i j, matrix j i = -matrix i j

/-- The empty matrix is a valid skew matrix. -/
theorem isPresentedSkewEvenRows_nil
    {d : ℕ} (P : Presentation d) :
    IsPresentedSkewEvenRows P [] := by
  refine ⟨0, (fun i j => Fin.elim0 i), ?_, ?_⟩
  · simp [presentationMatrixRows]
  · intro i j
    exact Fin.elim0 i

/-- The state predicate does not constrain the accumulator. -/
def IsPresentedPfaffianState
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K) : Prop :=
  IsPresentedSkewEvenRows P state.1

/-- The proof-carrying state has the same physical word as an ordinary
nested matrix paired with a field accumulator. -/
abbrev PresentedPfaffianState
    {d : ℕ} (P : Presentation d) :=
  {state : List (List P.K) × P.K //
    IsPresentedPfaffianState P state}

/-- The bit encoding of `PresentedPfaffianState P`. -/
noncomputable def presentedPfaffianStateEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PresentedPfaffianState P) :=
  BitEncoding.restrict
    (prodBitEncoding
      (presentationNumericMatrixEncoding P)
      P.bitEncoding)
    (IsPresentedPfaffianState P)

/-- Valid states are encoded as their underlying states. -/
@[simp] theorem presentedPfaffianStateEncoding_encode
    {d : ℕ} (P : Presentation d)
    (state : PresentedPfaffianState P) :
    (presentedPfaffianStateEncoding P).encode state =
      (prodBitEncoding
        (presentationNumericMatrixEncoding P)
        P.bitEncoding).encode state.val :=
  rfl

/-- The physical step preserves the even-square skew shape, including
the zero-Pfaffian branch, whose state is the empty matrix. -/
theorem presentationNumericPfaffianStep_preserves_valid
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K)
    (hvalid : IsPresentedPfaffianState P state) :
    IsPresentedPfaffianState P
      (presentationNumericPfaffianStep P state) := by
  obtain ⟨m, matrix, hrows, hskew⟩ := hvalid
  rcases state with ⟨rows, accumulator⟩
  dsimp only [IsPresentedPfaffianState] at *
  subst rows
  cases m with
  | zero =>
      have hnil : presentationMatrixRows matrix = [] := by
        simp [presentationMatrixRows]
      simp [presentationNumericPfaffianStep, hnil]
      exact isPresentedSkewEvenRows_nil P
  | succ m =>
      let pivotNumber := presentationNumericFirstPivotColumn P
        ((presentationMatrixRows matrix)[0]?.getD [])
      by_cases hpzero : pivotNumber = 0
      · rw [presentationNumericPfaffianStep_no_pivot
          P matrix accumulator hpzero]
        exact isPresentedSkewEvenRows_nil P
      · obtain ⟨pivot, hpivot0, hpivot, hpivotNZ⟩ :=
          presentationMatrixRows_pivot_valid
            P matrix hpzero
        let σ := Equiv.swap
          (1 : Fin (2 * (m + 1))) pivot
        let swapped := relabel matrix σ
        let tail : Matrix (Fin (2 * m))
            (Fin (2 * m)) P.K :=
          fun i j => pivotClear swapped
            (tailIndex m i) (tailIndex m j)
        have hswapped : ∀ i j,
            swapped j i = -swapped i j :=
          relabel_skew matrix hskew σ
        have htail : ∀ i j,
            tail j i = -tail i j := by
          intro i j
          exact pivotClear_skew swapped hswapped
            (tailIndex m i) (tailIndex m j)
        rw [show presentationNumericPfaffianStep P
            (presentationMatrixRows matrix,
              accumulator) =
            (presentationMatrixRows tail,
              if pivot = 1 then
                accumulator * swapped 0 1
              else -(accumulator * swapped 0 1)) from by
            simpa only [tail, σ, swapped] using
              presentationNumericPfaffianStep_pivot
                P matrix hskew accumulator pivot
                hpivot0 hpivot]
        exact ⟨m, tail, rfl, htail⟩

/-- The subtype transition uses the same physical nested-list and field
bits as the certified unrestricted step. -/
noncomputable def presentedPfaffianStepProgram
    {d : ℕ} (P : Presentation d) :
    Program (PresentedPfaffianState P)
      (PresentedPfaffianState P)
      (presentedPfaffianStateEncoding P)
      (presentedPfaffianStateEncoding P) := by
  let raw := presentationNumericPfaffianStepProgram P
  let function : PresentedPfaffianState P →
      PresentedPfaffianState P :=
    fun state =>
      ⟨presentationNumericPfaffianStep P state.val,
        presentationNumericPfaffianStep_preserves_valid
          P state.val state.property⟩
  exact
    { run := function
      outputSize :=
        PolynomialOutputSize.transport_encoding
          Subtype.val function
          (fun _ => rfl)
          (fun state => by
            simp [raw, function,
              presentedPfaffianStateEncoding])
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          Subtype.val function
          (fun _ => rfl)
          (fun state => by
            simp [raw, function,
              presentedPfaffianStateEncoding])
          raw.polytime }

/-- The presented step program computes one numeric Pfaffian step. -/
@[simp] theorem presentedPfaffianStepProgram_run
    {d : ℕ} (P : Presentation d)
    (state : PresentedPfaffianState P) :
    (presentedPfaffianStepProgram P).run state =
      ⟨presentationNumericPfaffianStep P state.val,
        presentationNumericPfaffianStep_preserves_valid
          P state.val state.property⟩ :=
  rfl

end SymPlGH.Problem
