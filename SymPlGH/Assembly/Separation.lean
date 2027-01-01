module

public import SymPlGH.Assembly.Collapse
public import SymPlGH.Statement.GHDecision

/-!
# Consequences of the decidability statement under separation

See Theorem 39.5. Write `CountingCollapse` for the statement that every counting problem of the public model
is computable in polynomial time. If it fails, no planar GH problem is both hard and in polynomial time
(`collapse_of_hard_fp`), so a classifier of the decidability statement accepts exactly the problems in polynomial time
and rejects exactly the hard ones (`DecidabilityStatement.accept_iff`, `DecidabilityStatement.reject_iff`). If it
holds, every problem is hard (`hard_of_collapse`). By a classical case split the set of matrices whose problem is hard
has a total computable decider on matrix codes (`DecidabilityStatement.exists_hard_decider`); the proof does not
compute which case applies.
-/

@[expose] public section

namespace SymPlGH.Decision

open SymPlGH.GHStatement

variable {classify : MatrixCode → Bool}

/-- **Acceptance is polynomial time under separation.** -/
theorem accept_iff_of_sound
    (sound : ∀ (q : ℕ) (P : Presentation q),
      (classify (matrixCode P) = true → HasPolynomialTimeAlgorithm P) ∧
      (classify (matrixCode P) = false → IsTuringHard P))
    (sep : ¬ CountingCollapse) {q : ℕ} (P : Presentation q) :
    classify (matrixCode P) = true ↔ HasPolynomialTimeAlgorithm P := by
  refine ⟨(sound q P).1, fun fast => ?_⟩
  cases h : classify (matrixCode P) with
  | true => rfl
  | false => exact absurd (collapse_of_hard_fp P ((sound q P).2 h) fast) sep

/-- **Rejection is hardness under separation.** -/
theorem reject_iff_of_sound
    (sound : ∀ (q : ℕ) (P : Presentation q),
      (classify (matrixCode P) = true → HasPolynomialTimeAlgorithm P) ∧
      (classify (matrixCode P) = false → IsTuringHard P))
    (sep : ¬ CountingCollapse) {q : ℕ} (P : Presentation q) :
    classify (matrixCode P) = false ↔ IsTuringHard P := by
  refine ⟨(sound q P).2, fun hard => ?_⟩
  cases h : classify (matrixCode P) with
  | false => rfl
  | true => exact absurd (collapse_of_hard_fp P hard ((sound q P).1 h)) sep

/-- **Under separation the two classes are disjoint.** -/
theorem not_hard_and_fast (sep : ¬ CountingCollapse) {q : ℕ} (P : Presentation q) :
    ¬ (IsTuringHard P ∧ HasPolynomialTimeAlgorithm P) :=
  fun h => sep (collapse_of_hard_fp P h.1 h.2)

/-- **The classifier of the decidability statement under separation**: one computable classifier, constant on the
presentations of one matrix, accepting exactly the problems in polynomial time and rejecting exactly the hard ones. -/
theorem DecidabilityStatement.separation (h : DecidabilityStatement) (sep : ¬ CountingCollapse) :
    ∃ classify : MatrixCode → Bool, Computable classify ∧
      ∀ (q : ℕ) (P : Presentation q),
        (classify (matrixCode P) = true ↔ HasPolynomialTimeAlgorithm P) ∧
        (classify (matrixCode P) = false ↔ IsTuringHard P) := by
  obtain ⟨c, hc, -, sound⟩ := h
  exact ⟨c, hc, fun q P => ⟨accept_iff_of_sound sound sep P, reject_iff_of_sound sound sep P⟩⟩

/-- **A total computable decider of hardness on matrix codes.** Under `CountingCollapse` every problem is hard and
the constant decider serves; otherwise the classifier rejects exactly the hard problems. -/
theorem DecidabilityStatement.exists_hard_decider (h : DecidabilityStatement) :
    ∃ hardTest : MatrixCode → Bool, Computable hardTest ∧
      ∀ (q : ℕ) (P : Presentation q), hardTest (matrixCode P) = true ↔ IsTuringHard P := by
  classical
  by_cases collapse : CountingCollapse
  · exact ⟨fun _ => true, Computable.const true, fun q P => ⟨fun _ => hard_of_collapse P collapse, fun _ => rfl⟩⟩
  · obtain ⟨c, hc, -, sound⟩ := h
    refine ⟨fun x => !c x, Primrec.not.to_comp.comp hc, fun q P => ?_⟩
    rw [Bool.not_eq_true']
    exact reject_iff_of_sound sound collapse P

end SymPlGH.Decision
