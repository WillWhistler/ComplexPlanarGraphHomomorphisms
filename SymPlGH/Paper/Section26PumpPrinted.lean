module

public import SymPlGH.Paper.Section26NoPumpTorsion

/-!
# Theorem 26.7, Corollary 26.8 and "Pumps and projections", as printed

Section 26 of the paper, with the hypothesis on one-terminal values only in part (i) of the pump
theorem.

* `theorem_26_7_printed` (Theorem 26.7): (i) if every one-terminal value at a neutral terminal
  is torsion, every two-terminal value that is not torsion names a pump `Q_k`, `k ≤ m`; (ii) if
  the matrix has infinite type, it has a pump, and one that is a nonzero multiple of `F ∘ F̄`
  for a two-terminal value `F` which is a complex multiple of a positive semidefinite matrix.
  Part (ii) holds with no hypothesis: if a one-terminal value is not torsion, the step before
  the theorem (`pump_of_oneTerminal_nonTorsion`) gives the pump.
* `corollary_26_8_printed` (Corollary 26.8): infinite type implies a pump.
* `pumps_and_projections_printed` ("Pumps and projections"): for every twinned Hadamard matrix,
  a matrix with a pump has infinite type, and finite type, the projection test and the absence
  of a pump are equivalent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section26

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Paper.PumpType

/-- **Theorem 26.7** (the pump theorem). (i) If every one-terminal value at a neutral terminal is
torsion, then every two-terminal value that is not torsion names a pump `Q_k` with `k ≤ m`, a
complex multiple of a two-terminal value, and `U_k` is positive semidefinite and a complex
multiple of a two-terminal value. (ii) If the matrix has infinite type, then it has a pump; and it
has one that is a nonzero multiple of `F ∘ F̄` for a two-terminal value `F` which is a complex
multiple of a positive semidefinite matrix. -/
theorem theorem_26_7_printed (S : EdgeProblem) (h : S.IsSheet) :
    (S.NeutralUnaryTest h → S.ColumnPumps h) ∧
      (¬ S.FRT → S.HasPump ∧ S.SecondFormPumpOf h) := by
  refine ⟨S.columnPump_of_not_torsion h, fun infinite => ?_⟩
  by_cases neutral : S.NeutralUnaryTest h
  · have hs := S.secondFormPump_of_infinite h neutral infinite
    exact ⟨hasPump_of_secondFormPumpOf S h hs, hs⟩
  · have hs : S.SecondFormPumpOf h := by
      by_contra hn
      exact neutral (neutralUnaryTest_of_not_secondFormPump S h hn)
    exact ⟨hasPump_of_secondFormPumpOf S h hs, hs⟩

/-- **Corollary 26.8**: if the matrix has infinite type, then it has a pump. -/
theorem corollary_26_8_printed (S : EdgeProblem) (h : S.IsSheet) (infinite : ¬ S.FRT) :
    S.HasPump :=
  ((theorem_26_7_printed S h).2 infinite).1

/-- A matrix that passes the projection test has no pump. -/
theorem not_hasPump_of_edgeProjectionTest (S : EdgeProblem) (hP : S.ProjectionTest) :
    ¬ S.HasPump := by
  cases S with
  | ordinary P =>
    rintro ⟨L, hL⟩
    exact not_hasPump_of_projectionTest (hP L) hL
  | sorted F B =>
    rintro ⟨L, hL⟩
    exact not_hasPump_of_projectionTest (hP L) hL

/-- **Pumps and projections.** Let the matrix be a twinned Hadamard matrix, of the nonbipartite
or of the bipartite kind. If it has a pump, it has infinite type. The following are equivalent:
(a) it has finite type; (b) every positive semidefinite matrix that is a complex multiple of a
two-terminal value is a real multiple of an orthogonal projection; (c) it has no pump. -/
theorem pumps_and_projections_printed (S : EdgeProblem) (h : S.IsSheet) :
    (S.HasPump → ¬ S.FRT) ∧ (S.FRT ↔ S.ProjectionTest) ∧ (S.FRT ↔ ¬ S.HasPump) := by
  refine ⟨S.not_frt_of_hasPump, ?_, ?_⟩
  · by_cases unary : S.UnaryTest
    · exact S.frt_iff_projectionTest h unary
    · have pump := (pump_of_oneTerminal_nonTorsion S h unary).1
      exact ⟨fun frt => absurd frt (S.not_frt_of_hasPump pump),
        fun hP => absurd pump (not_hasPump_of_edgeProjectionTest S hP)⟩
  · exact ⟨fun frt hp => S.not_frt_of_hasPump hp frt, fun hp => by
      by_contra infinite
      exact hp (corollary_26_8_printed S h infinite)⟩

end SymPlGH.Paper.Section26
