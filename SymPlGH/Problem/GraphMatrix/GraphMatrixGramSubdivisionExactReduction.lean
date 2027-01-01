module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareExactReduction

/-!
# Exact-field row-Gram subdivision reduction

Each source edge gets one private center and two directed edges from
its endpoints into that center. The value is the source graph value
for `M * Mᵀ`, with source-paid query printing and exact one-answer
recovery. This is the subdivision in Cai–Chen Lemma 3.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Matrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

/-- One costed query exactly evaluates the row Gram of an arbitrary
fixed directed matrix, including loops and isolated vertices. -/
noncomputable def gramSubdivisionExactFiniteQuery
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (value (M * Mᵀ)) (value M) where
  queries source := [gramSubdivisionCode source]
  recover _ answers := answers[0]?.getD 0
  correct source := by
    have hmatrix :
        (gramSubdivisionMatrix M : Matrix (Fin d) (Fin d) P.K) =
          M * Mᵀ := by
      ext i j
      rfl
    simpa only [hmatrix, List.map_cons, List.map_nil,
      List.getElem?_cons_zero, Option.getD_some] using
      gramSubdivisionCode_value M source
  queryProgram := (singletonFramedList bitEncoding).comp
    gramSubdivisionQueryProgram
  recoveryProgram := seriesSquareExactRecoveryProgram P
  queryProgram_run source := by simp
  recoveryProgram_run input := by
    rcases input with ⟨source, answers⟩
    exact seriesSquareExactRecoveryProgram_run P source answers

end SymPlGH.Problem.GraphMatrix
