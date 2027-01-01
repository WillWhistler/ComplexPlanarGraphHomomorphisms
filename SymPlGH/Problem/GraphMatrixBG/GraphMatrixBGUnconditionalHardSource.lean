module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGDiagonalNormalizeFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixConnectedNonbipartiteSquareReduction
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveRationalHardSource
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveRationalTwoState
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalCastHardness
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQueryOneRound

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Bulatov–Grohe adaptive hard source

A positive rational matrix of rank at least two gives a normalized
row Gram with an attained maximum strict entry. The unpinned two-hub reduction
uses that entry to recover a positive two-state graph partition
function. Rationalization and the connected-component reductions
transport this hardness to the full realized nonnegative source.
-/

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Reduction.Exact
open scoped BigOperators Matrix

private theorem exists_bgHubClassChart_of_rationalGram
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (hrank : 2 ≤ M.rank) :
    ∃ chart : BGHubClassChart d,
      chart.B = diagonalNormalizedSquare (M * Mᵀ) ∧ ∃ p q, chart.B p q = chart.s := by
  obtain ⟨s, sPositive, sStrict, attained, threshold⟩ :=
    bgNormalizedGram_exists_max_strict_entry M hpositive hrank
  let chart : BGHubClassChart d :=
    { B := diagonalNormalizedSquare (M * Mᵀ)
      s := s
      positive := fun i j => (bgNormalizedGram_entry_bounds M hpositive i j).1
      atMostOne := fun i j => (bgNormalizedGram_entry_bounds M hpositive i j).2
      diagonal := fun i =>
        diagonalNormalizedSquare_self (M * Mᵀ) i (bgRowGram_positive M hpositive i i).ne'
      symmetric := diagonalNormalizedSquare_symm (M * Mᵀ) (by
        intro i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_comm])
      unitRows := bgNormalizedGram_row_eq_of_eq_one M hpositive
      strict_le := fun i j hij => threshold i j <|
        lt_of_le_of_ne (bgNormalizedGram_entry_bounds M hpositive i j).2 hij
      sPositive := sPositive
      sStrict := sStrict }
  exact ⟨chart, rfl, attained⟩

private theorem bgHubTwoSpin_hard {d : ℕ} (P : Presentation d)
    (chart : BGHubClassChart d) :
    GraphMatrixStructuredSharpPComplete (P.graphDomain 2)
      (fun i j => algebraMap ℚ P.K (if i = j then 1 else chart.s)) := by
  have hdet : (1 : ℚ) * 1 ≠ chart.s * chart.s := by
    have hlt : chart.s * chart.s < 1 := calc
      chart.s * chart.s < chart.s * 1 := mul_lt_mul_of_pos_left chart.sStrict chart.sPositive
      _ = chart.s := mul_one _
      _ < 1 := chart.sStrict
    simpa only [one_mul] using hlt.ne'
  have hhard := positiveRationalTwoStateStructuredSharpPComplete_exactField P
    1 chart.s 1 zero_lt_one chart.sPositive zero_lt_one hdet
  have htable (i j : Fin 2) :
      positiveRationalTwoStateMatrix 1 chart.s 1 i j = if i = j then 1 else chart.s := by
    fin_cases i <;> fin_cases j <;> simp [positiveRationalTwoStateMatrix]
  have hcast (x : ℚ) : (x : P.K) = algebraMap ℚ P.K x := by
    simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ P.K) x).symm
  simpa only [htable, hcast] using hhard

private theorem graphMatrixStructuredTuringHard_of_bgHubQuery
    {d : ℕ} (P : Presentation d) (chart : BGHubClassChart d)
    (query : StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
      (fun source => (algebraMap ℚ P.K)
        (value (fun i j : Fin 2 => if i = j then (1 : ℚ) else chart.s) source))
      (value (fun i j => (chart.B i j : P.K)))) :
    GraphMatrixStructuredTuringHard P (fun i j => algebraMap ℚ P.K (chart.B i j)) := by
  have exactCast (x : ℚ) : (x : P.K) = algebraMap ℚ P.K x := by
    simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ P.K) x).symm
  have sourceValue :
      (fun source => (algebraMap ℚ P.K)
        (value (fun i j : Fin 2 => if i = j then (1 : ℚ) else chart.s) source)) =
      value (fun i j : Fin 2 => algebraMap ℚ P.K (if i = j then 1 else chart.s)) := by
    funext source
    simpa only [exactCast] using
      (value_rational_cast P (fun i j : Fin 2 => if i = j then (1 : ℚ) else chart.s) source).symm
  have oracleTable : (fun i j => (chart.B i j : P.K)) =
      fun i j => algebraMap ℚ P.K (chart.B i j) := by
    funext i j
    exact exactCast _
  rw [sourceValue, oracleTable] at query
  intro problem
  obtain ⟨source⟩ := bgHubTwoSpin_hard P chart problem
  exact ⟨(query.comp source).toOneRoundAdaptive
    (graphMatrixValue_polynomialOutputSize P (fun i j => algebraMap ℚ P.K (chart.B i j)))⟩

private theorem bgPositiveRationalMatrixAdaptiveHardSource_of_hubQuery
    (produce : ∀ {d : ℕ} (P : Presentation d) (chart : BGHubClassChart d),
      (∃ p q, chart.B p q = chart.s) →
      Nonempty (StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
        (fun source => (algebraMap ℚ P.K)
          (value (fun i j : Fin 2 => if i = j then (1 : ℚ) else chart.s) source))
        (value (fun i j => (chart.B i j : P.K))))) :
    BGPositiveRationalMatrixAdaptiveHardSource := by
  intro d P M _ hpositive hrank
  obtain ⟨chart, chartMatrix, attained⟩ :=
    exists_bgHubClassChart_of_rationalGram M hpositive hrank
  obtain ⟨query⟩ := produce P chart attained
  let Mfield := M.map (algebraMap ℚ P.K)
  have gramMap :
      Mfield * Mfieldᵀ = (M * Mᵀ).map (algebraMap ℚ P.K) := by
    symm
    exact Matrix.map_mul
  have diagNonzero : ∀ i, (Mfield * Mfieldᵀ) i i ≠ 0 := by
    intro i
    rw [gramMap]
    simpa only [Matrix.map_apply, map_zero] using
      (algebraMap ℚ P.K).injective.ne (bgRowGram_positive M hpositive i i).ne'
  apply graphMatrixStructuredTuringHard_of_normalizedGram P Mfield diagNonzero
  rw [gramMap, diagonalNormalizedSquare_map, ← chartMatrix]
  exact graphMatrixStructuredTuringHard_of_bgHubQuery P chart query

/-- Every positive symmetric rational matrix of rank at least two
gives an adaptive hard source over any fixed exact presentation field. -/
theorem bg_positive_rational_matrix_adaptive_hard_source :
    BGPositiveRationalMatrixAdaptiveHardSource := by
  apply bgPositiveRationalMatrixAdaptiveHardSource_of_hubQuery
  intro d P chart attained
  classical
  obtain ⟨p, q, hit⟩ := attained
  exact ⟨chart.twoSpinFiniteQuery P p q hit⟩

/-- The realized Bulatov–Grohe hard source for connected nonnegative
matrices, with actual adaptive reductions and exact field answers. -/
theorem bgRealizedAdaptiveHardSource_core : BGRealizedAdaptiveHardSource :=
  BGRealizedAdaptiveHardSource.of_positive
    bg_positive_rational_matrix_adaptive_hard_source.to_exact

end SymPlGH.Problem.GraphMatrix
