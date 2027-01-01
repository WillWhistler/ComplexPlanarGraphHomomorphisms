module

public import SymPlGH.Problem.PresentationPfaffianStepCorrect

/-!
# Semantic correctness of the physical Pfaffian fold

For an even square skew matrix, exactly one pivot slot is needed per
vertex pair. The complete physical step either finds a nonzero pivot
and shrinks the matrix by two, or sets the accumulator to zero because
the Pfaffian is zero. The remaining physical row markers leave an empty
matrix state fixed. This proves the function computed by the conditional
TM2 fold is the exact algebraic Pfaffian on well-formed skew matrices.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian

/-- Repeat the certified physical pivot step a specified number
of times. -/
noncomputable def presentationNumericPfaffianSteps
    {d : ℕ} (P : Presentation d) :
    ℕ → (List (List P.K) × P.K) →
      (List (List P.K) × P.K)
  | 0, state => state
  | count + 1, state =>
      presentationNumericPfaffianSteps P count
        (presentationNumericPfaffianStep P state)

/-- Zero steps leave the state unchanged. -/
@[simp] theorem presentationNumericPfaffianSteps_zero
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K) :
    presentationNumericPfaffianSteps P 0 state = state :=
  rfl

/-- One more step applies the step first. -/
@[simp] theorem presentationNumericPfaffianSteps_succ
    {d : ℕ} (P : Presentation d)
    (count : ℕ)
    (state : List (List P.K) × P.K) :
    presentationNumericPfaffianSteps P (count + 1) state =
      presentationNumericPfaffianSteps P count
        (presentationNumericPfaffianStep P state) :=
  rfl

/-- Steps on the empty matrix keep the accumulator. -/
theorem presentationNumericPfaffianSteps_empty
    {d : ℕ} (P : Presentation d)
    (count : ℕ) (accumulator : P.K) :
    presentationNumericPfaffianSteps P count ([], accumulator) =
      ([], accumulator) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simpa [presentationNumericPfaffianSteps,
        presentationNumericPfaffianStep] using ih

/-- The result after exactly one slot per pair is an empty matrix and
the accumulator times the original Pfaffian. -/
theorem presentationNumericPfaffianSteps_eq_pfaffian
    {d : ℕ} (P : Presentation d) (m : ℕ) :
    ∀ (matrix : Matrix (Fin (2 * m))
        (Fin (2 * m)) P.K),
      (∀ i j, matrix j i = -matrix i j) →
      ∀ accumulator : P.K,
        presentationNumericPfaffianSteps P m
          (presentationMatrixRows matrix, accumulator) =
        ([], accumulator * pfaffian matrix) := by
  induction m with
  | zero =>
      intro matrix hskew accumulator
      simp [presentationNumericPfaffianSteps,
        presentationMatrixRows, pfaffian]
  | succ m ih =>
      intro matrix hskew accumulator
      let row :=
        (presentationMatrixRows matrix)[0]?.getD []
      let pivotNumber :=
        presentationNumericFirstPivotColumn P row
      by_cases hpzero : pivotNumber = 0
      · have hstep := presentationNumericPfaffianStep_no_pivot
          P matrix accumulator hpzero
        have hpf : pfaffian matrix = 0 :=
          pfaffian_eq_zero_of_numeric_no_pivot
            P matrix hskew hpzero
        rw [presentationNumericPfaffianSteps_succ,
          hstep, presentationNumericPfaffianSteps_empty,
          hpf]
        simp
      · obtain ⟨pivot, hpivot0, hpivot, hpivotNZ⟩ :=
          presentationMatrixRows_pivot_valid P matrix hpzero
        let σ := Equiv.swap
          (1 : Fin (2 * (m + 1))) pivot
        let swapped := relabel matrix σ
        let tail : Matrix (Fin (2 * m))
            (Fin (2 * m)) P.K :=
          fun i j => pivotClear swapped
            (tailIndex m i) (tailIndex m j)
        let nextAccumulator : P.K :=
          if pivot = 1 then
            accumulator * swapped 0 1
          else -(accumulator * swapped 0 1)
        have hswapped : ∀ i j,
            swapped j i = -swapped i j :=
          relabel_skew matrix hskew σ
        have htail : ∀ i j,
            tail j i = -tail i j := by
          intro i j
          exact pivotClear_skew swapped hswapped
            (tailIndex m i) (tailIndex m j)
        have hstep :
            presentationNumericPfaffianStep P
              (presentationMatrixRows matrix, accumulator) =
            (presentationMatrixRows tail,
              nextAccumulator) := by
          simpa only [tail, nextAccumulator, σ, swapped]
            using presentationNumericPfaffianStep_pivot
              P matrix hskew accumulator pivot
              hpivot0 hpivot
        have hinvariant :
            accumulator * pfaffian matrix =
              nextAccumulator * pfaffian tail := by
          have htailEq : tail =
              (fun i j : Fin (2 * m) =>
                pivotClear swapped i.succ.succ j.succ.succ) := by
            funext i j
            apply congrArg₂ (pivotClear swapped)
            · apply Fin.ext
              rfl
            · apply Fin.ext
              rfl
          rw [htailEq]
          simpa only [nextAccumulator, σ, swapped] using
            pfaffian_pivot_accumulator_invariant
              P matrix hskew accumulator pivot
              hpivot0 hpivotNZ
        rw [presentationNumericPfaffianSteps_succ,
          hstep, ih tail htail nextAccumulator,
          hinvariant]

/-- Steps compose additively. -/
theorem presentationNumericPfaffianSteps_add
    {d : ℕ} (P : Presentation d)
    (first second : ℕ)
    (state : List (List P.K) × P.K) :
    presentationNumericPfaffianSteps P (first + second) state =
      presentationNumericPfaffianSteps P second
        (presentationNumericPfaffianSteps P first state) := by
  induction first generalizing state with
  | zero => simp
  | succ first ih =>
      simpa [Nat.succ_add,
        presentationNumericPfaffianSteps_succ]
        using ih (presentationNumericPfaffianStep P state)

/-- Folding the step over markers performs one step per marker. -/
theorem foldl_presentationNumericPfaffianStep_eq_steps
    {d : ℕ} (P : Presentation d)
    (markers : List (List P.K))
    (state : List (List P.K) × P.K) :
    markers.foldl
        (fun state _ => presentationNumericPfaffianStep P state)
        state =
      presentationNumericPfaffianSteps P markers.length state := by
  induction markers generalizing state with
  | nil => rfl
  | cons marker markers ih =>
      simpa only [List.foldl_cons, List.length_cons,
        presentationNumericPfaffianSteps_succ]
        using ih (presentationNumericPfaffianStep P state)

/-- The Pfaffian fold is the accumulator after one step per row. -/
theorem presentationNumericPfaffianFold_eq_steps
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) :
    presentationNumericPfaffianFold P matrix =
      (presentationNumericPfaffianSteps P matrix.length
        (matrix, 1)).2 := by
  unfold presentationNumericPfaffianFold
  rw [foldl_presentationNumericPfaffianStep_eq_steps]

/-- The semantic function of the finite physical fold is the exact
Pfaffian on every even square skew matrix. -/
theorem presentationNumericPfaffianFold_eq_pfaffian
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    presentationNumericPfaffianFold P
      (presentationMatrixRows matrix) =
        pfaffian matrix := by
  rw [presentationNumericPfaffianFold_eq_steps]
  have hlen :
      (presentationMatrixRows matrix).length = 2 * m := by
    simp [presentationMatrixRows]
  rw [hlen]
  have hsteps :
      presentationNumericPfaffianSteps P (2 * m)
          (presentationMatrixRows matrix, 1) =
        presentationNumericPfaffianSteps P (m + m)
          (presentationMatrixRows matrix, 1) := by
    congr 1
    omega
  rw [hsteps, presentationNumericPfaffianSteps_add]
  rw [presentationNumericPfaffianSteps_eq_pfaffian
    P m matrix hskew 1]
  rw [presentationNumericPfaffianSteps_empty]
  simp

end SymPlGH.Problem
