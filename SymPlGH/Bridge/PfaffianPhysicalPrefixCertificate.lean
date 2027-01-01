module

public import SymPlGH.Bridge.PfaffianAccumulatorHistorySize
public import SymPlGH.Problem.PresentationPfaffianStepCorrect

/-!
# Every physical Pfaffian prefix has an original-matrix certificate

At a successful pivot the certificate carries the adaptive Schur
profile and exact accumulator factor history. An absent pivot makes the
physical step exactly `([], 0)`, which remains fixed thereafter.
Therefore every prefix of the actual physical fold has one of these
two certified forms.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian

/-- A certificate that a physical Pfaffian prefix comes from the original matrix. -/
inductive PfaffianPhysicalPrefixCertificate
    {d : ℕ} (P : Presentation d)
    (N : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K)
    (initial : P.K) :
    (List (List P.K) × P.K) → Prop where
  | active (k m : ℕ)
      (current : Matrix (Fin (2 * m))
        (Fin (2 * m)) P.K)
      (accumulator : P.K)
      (hskew : ∀ i j,
        current j i = -current i j)
      (history : PfaffianAccumulatorHistory
        P N k m original initial
          current accumulator) :
      PfaffianPhysicalPrefixCertificate P N
        original initial
          (presentationMatrixRows current,
            accumulator)
  | zero : PfaffianPhysicalPrefixCertificate
      P N original initial ([], 0)

/-- The initial state of the physical Pfaffian fold has a prefix certificate for the original
    matrix. -/
theorem PfaffianPhysicalPrefixCertificate.initial
    {d : ℕ} (P : Presentation d)
    (N : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K)
    (hskew : ∀ i j,
      original j i = -original i j)
    (initial : P.K) :
    PfaffianPhysicalPrefixCertificate P N
      original initial
        (presentationMatrixRows original,
          initial) :=
  .active 0 N original initial hskew
    (PfaffianAccumulatorHistory.initial
      P N original initial)

/-- One successful pivot step preserves the prefix certificate. -/
theorem PfaffianPhysicalPrefixCertificate.step
    {d : ℕ} (P : Presentation d)
    {N : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {initial : P.K}
    {state : List (List P.K) × P.K}
    (hstate : PfaffianPhysicalPrefixCertificate
      P N original initial state) :
    PfaffianPhysicalPrefixCertificate
      P N original initial
        (presentationNumericPfaffianStep P state) := by
  cases hstate with
  | zero =>
      simpa [presentationNumericPfaffianStep]
        using (PfaffianPhysicalPrefixCertificate.zero
          (P := P) (N := N)
          (original := original)
          (initial := initial))
  | active k m current accumulator hskew history =>
      cases m with
      | zero =>
          simpa [presentationMatrixRows,
            presentationNumericPfaffianStep] using
            (PfaffianPhysicalPrefixCertificate.active
              (P := P) (N := N)
              (original := original)
              (initial := initial)
              k 0 current accumulator
              hskew history)
      | succ m =>
          by_cases hpzero :
              presentationNumericFirstPivotColumn P
                ((presentationMatrixRows current)[0]?.getD []) = 0
          · rw [presentationNumericPfaffianStep_no_pivot
              P current accumulator hpzero]
            exact PfaffianPhysicalPrefixCertificate.zero
          · obtain ⟨pivot, hpivot0, hpivot,
                hpivotNZ⟩ :=
              presentationMatrixRows_pivot_valid
                P current hpzero
            let σ := Equiv.swap
              (1 : Fin (2 * (m + 1))) pivot
            let swapped := relabel current σ
            let tail : Matrix (Fin (2 * m))
                (Fin (2 * m)) P.K :=
              fun i j => pivotClear swapped
                (tailIndex m i) (tailIndex m j)
            let nextAccumulator : P.K :=
              if pivot = 1 then
                accumulator * swapped 0 1
              else -(accumulator * swapped 0 1)
            have hskewSwapped : ∀ i j,
                swapped j i = -swapped i j :=
              relabel_skew current hskew σ
            have htail : ∀ i j,
                tail j i = -tail i j := by
              intro i j
              exact pivotClear_skew
                swapped hskewSwapped
                  (tailIndex m i) (tailIndex m j)
            have hphysical :
                presentationNumericPfaffianStep P
                  (presentationMatrixRows current,
                    accumulator) =
                  (presentationMatrixRows tail,
                    nextAccumulator) := by
              simpa only [tail, nextAccumulator,
                σ, swapped] using
                (presentationNumericPfaffianStep_pivot
                  P current hskew accumulator
                    pivot hpivot0 hpivot)
            rw [hphysical]
            letI : CharZero P.K :=
              Algebra.charZero_of_charZero ℚ P.K
            exact PfaffianPhysicalPrefixCertificate.active
              (P := P) (N := N)
              (original := original)
              (initial := initial)
              (k + 1) m tail nextAccumulator
              htail
              (history.step P hskew pivot
                hpivot0 hpivotNZ)

/-- Every state reached by the pivot fold from a certified state is certified. -/
theorem PfaffianPhysicalPrefixCertificate.foldl
    {d : ℕ} (P : Presentation d)
    {N : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {initial : P.K}
    (markers : List (List P.K)) :
    ∀ state : List (List P.K) × P.K,
      PfaffianPhysicalPrefixCertificate
        P N original initial state →
      PfaffianPhysicalPrefixCertificate
        P N original initial
          (markers.foldl
            (fun state _ =>
              presentationNumericPfaffianStep P state)
            state) := by
  induction markers with
  | nil =>
      intro state hstate
      simpa using hstate
  | cons marker markers ih =>
      intro state hstate
      simpa only [List.foldl_cons] using
        ih (presentationNumericPfaffianStep P state)
          (hstate.step P)

/-- Every prefix of the physical Pfaffian fold has a certificate relating it to the original
    skew-symmetric matrix. -/
theorem PfaffianPhysicalPrefixCertificate.steps
    {d : ℕ} (P : Presentation d)
    {N : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    (hskew : ∀ i j,
      original j i = -original i j)
    (initial : P.K)
    (markers : List (List P.K)) :
    PfaffianPhysicalPrefixCertificate
      P N original initial
        (markers.foldl
          (fun state _ =>
            presentationNumericPfaffianStep P state)
          (presentationMatrixRows original,
            initial)) := by
  exact PfaffianPhysicalPrefixCertificate.foldl
    P markers
      (presentationMatrixRows original, initial)
      (PfaffianPhysicalPrefixCertificate.initial
        P N original hskew initial)

end SymPlGH.Bridge
