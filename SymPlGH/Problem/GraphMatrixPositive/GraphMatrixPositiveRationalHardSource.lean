module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCompanionValueFiniteQuery
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveExactRationalization
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveAdaptiveHardSource

/-!
# Reduction of the positive source to rational tables

Logarithmic-lattice rationalization produces a positive rational
rank-two companion. The costed companion-value reduction transfers
adaptive hardness of that rational table, interpreted in the fixed
exact presentation, to the original positive algebraic table.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Statement

/-- Exact adaptive hardness for the rational positive rank-two tables
interpreted inside any fixed rational-coordinate presentation. -/
def BGPositiveRationalMatrixAdaptiveHardSource : Prop :=
  ∀ {d : ℕ} (P : Presentation d)
    (B : Matrix (Fin d) (Fin d) ℚ),
    (∀ i j, B i j = B j i) →
    (∀ i j, 0 < B i j) →
    2 ≤ B.rank →
    GraphMatrixStructuredTuringHard P
      (B.map (algebraMap ℚ P.K))

/-- A rational positive hard source suffices for the full positive
exact source, with exact TM2 graph and field encodings retained. -/
theorem BGPositiveRationalMatrixAdaptiveHardSource.to_exact
    (hsource : BGPositiveRationalMatrixAdaptiveHardSource) :
    BGPositiveMatrixAdaptiveHardSource := by
  intro d P M realize hinjective hsymm hpositive hrank
  obtain ⟨B, hsymmB, hpositiveB, hrankB, hrelation⟩ :=
    exists_positive_rational_relation_table_of_exact
      M realize hinjective hsymm hpositive hrank
  let Bexact : Matrix (Fin d) (Fin d) P.K :=
    B.map (algebraMap ℚ P.K)
  have hrelationExact : PreservesEntryProductRelations
      M Bexact := by
    intro left right hproduct
    have hrational := hrelation left right hproduct
    have hmapped := congrArg (algebraMap ℚ P.K) hrational
    simpa only [map_list_prod, List.map_map, Function.comp_def,
      Bexact, Matrix.map_apply] using hmapped
  have hBhard : GraphMatrixStructuredTuringHard P Bexact :=
    hsource P B hsymmB hpositiveB hrankB
  exact graphMatrixStructuredTuringHard_of_positive_companion
    P M Bexact realize hpositive hrelationExact hBhard

end SymPlGH.Problem.GraphMatrix
