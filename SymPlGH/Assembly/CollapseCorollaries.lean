module

public import SymPlGH.Assembly.Separation
public import SymPlGH.Problem.Counting.CountingPathEvaluator

/-!
# Consequences of the decidability statement under a collapse

See Theorem 39.5. Under `CountingCollapse` every planar GH problem is in polynomial time
(`hasPolynomialTimeAlgorithm_of_collapse`) and hard (`hard_of_collapse`). So the set of matrices whose problem is in
polynomial time has a total computable decider on matrix codes (`DecidabilityStatement.exists_fast_decider`), with no
separation premise: the constant decider under a collapse, the classifier otherwise. The proof does not compute which
case applies.
-/

@[expose] public section

namespace SymPlGH.Decision

open SymPlGH.GHStatement

/-- **Under `CountingCollapse` both properties hold for every presentation.** -/
theorem fast_and_hard_of_collapse (collapse : CountingCollapse) {q : ℕ} (P : Presentation q) :
    HasPolynomialTimeAlgorithm P ∧ IsTuringHard P :=
  ⟨CountingEvaluation.hasPolynomialTimeAlgorithm_of_collapse collapse P, hard_of_collapse P collapse⟩

/-- **A total computable decider of polynomial time on matrix codes.** -/
theorem DecidabilityStatement.exists_fast_decider (h : DecidabilityStatement) :
    ∃ fastTest : MatrixCode → Bool, Computable fastTest ∧
      ∀ (q : ℕ) (P : Presentation q), fastTest (matrixCode P) = true ↔ HasPolynomialTimeAlgorithm P := by
  classical
  by_cases collapse : CountingCollapse
  · exact ⟨fun _ => true, Computable.const true, fun q P =>
      ⟨fun _ => (fast_and_hard_of_collapse collapse P).1, fun _ => rfl⟩⟩
  · obtain ⟨c, hc, -, sound⟩ := h
    exact ⟨c, hc, fun q P => accept_iff_of_sound sound collapse P⟩

end SymPlGH.Decision
