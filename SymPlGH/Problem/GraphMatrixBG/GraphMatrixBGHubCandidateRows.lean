module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubMomentSampleAlignment
public import SymPlGH.Problem.FixedPaletteProductNodesProgram
public import Mathlib.Tactic

/-!
# Charged candidate rows for the three unpinned hub markers

Each row has fixed dimension determined by the fixed matrix. The
source vertex count is supplied in unary to the product-node printer.
The three rows cover every physical marker, including the empty
source graph, and all printed values are nonzero.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity.Structured

private theorem fixedProductNodes_nonzero
    {d m : ℕ} (P : Presentation d)
    (weight : Fin m → P.K) (hw : ∀ i, weight i ≠ 0)
    (bound : ℕ) (value : P.K)
    (hv : value ∈ (P.fixedPaletteProductNodesProgram weight).run bound) :
    value ≠ 0 := by
  rw [Presentation.fixedPaletteProductNodesProgram,
    Program.comp_run, mem_dedupFramedList_run,
    P.candidateProductsProgram_run] at hv
  obtain ⟨counts, hcounts, rfl⟩ := List.mem_map.mp hv
  have hlength := fixedCountVectorGrid_tuple_length
    (List.ofFn weight).length bound counts hcounts
  have hbound := fixedCountVectorGrid_tuple_bounded
    (List.ofFn weight).length bound counts hcounts
  rw [P.countVectorProductProgram_run_of_bounded
    (List.ofFn weight) counts bound hlength hbound]
  apply List.prod_ne_zero
  intro hzero
  obtain ⟨pair, hpair, hpow⟩ := List.mem_map.mp hzero
  have hwmem : pair.1 ∈ List.ofFn weight := by
    have hfirst : pair.1 ∈
        (((List.ofFn weight).zip counts).map Prod.fst) :=
      List.mem_map.mpr ⟨pair, hpair, rfl⟩
    simpa only [List.map_fst_zip (by omega :
      (List.ofFn weight).length ≤ counts.length)] using hfirst
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hwmem
  have hnonzero : pair.1 ≠ 0 := by
    rw [← hi]
    exact hw i
  exact (pow_ne_zero _ hnonzero) hpow

/-- Position `(p,q)` in the fixed pair row. -/
private def pairAddress {d : ℕ} (p q : Fin d) : Fin (d * d) :=
  finProdFinEquiv (p, q)

/-- Position `(x,p,q)` in the fixed triple row. -/
private def tripleAddress {d : ℕ} (x p q : Fin d) : Fin (d * (d * d)) :=
  finProdFinEquiv (x, pairAddress p q)

/-- The entries of the first hub marker. -/
noncomputable def BGHubClassChart.firstEntries
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e) :
    Fin (d * d) → P.K :=
  fun index => algebraMap ℚ P.K
    (chart.B (finProdFinEquiv.symm index).1
      (finProdFinEquiv.symm index).2)

/-- The entries of the second hub marker. -/
noncomputable def BGHubClassChart.secondEntries
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e) :
    Fin (d * (d * d)) → P.K :=
  fun index =>
    let x := (finProdFinEquiv.symm index).1
    let pair := finProdFinEquiv.symm (finProdFinEquiv.symm index).2
    algebraMap ℚ P.K (chart.B x pair.1 * chart.B x pair.2)

/-- The entries of the third hub marker. -/
noncomputable def BGHubClassChart.thirdEntries
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e) :
    Fin (d * d) → P.K :=
  fun index => algebraMap ℚ P.K
    (chart.B (finProdFinEquiv.symm index).1
      (finProdFinEquiv.symm index).2)

/-- The interpolation nodes of the first hub marker. -/
noncomputable def BGHubClassChart.firstNodes
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e) :
    List P.K :=
  (P.fixedPaletteProductNodesProgram (chart.firstEntries P)).run 1

/-- The interpolation nodes of the second hub marker. -/
noncomputable def BGHubClassChart.secondNodes
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e)
    (n : ℕ) : List P.K :=
  (P.fixedPaletteProductNodesProgram (chart.secondEntries P)).run n

/-- The interpolation nodes of the third hub marker. -/
noncomputable def BGHubClassChart.thirdNodes
    {d e : ℕ} (chart : BGHubClassChart d) (P : Presentation e)
    (n : ℕ) : List P.K :=
  (P.fixedPaletteProductNodesProgram (chart.thirdEntries P)).run n

/-- For every configuration, the image of its first hub moment lies among the first hub nodes. -/
theorem BGHubClassChart.firstNodes_cover
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) :
    algebraMap ℚ P.K (chart.hubMomentFirst config) ∈
      chart.firstNodes P := by
  let entry := pairAddress config.2.1 config.2.2
  have hcandidate :
      algebraMap ℚ P.K (chart.hubMomentFirst config) ∈
        candidateProductValues (chart.firstEntries P) 1 := by
    have h := listMap_prod_mem_candidateProductValues
      (chart.firstEntries P) 1 [entry] (by simp)
    simpa [entry, pairAddress, BGHubClassChart.firstEntries,
      BGHubClassChart.hubMomentFirst] using h
  exact P.mem_fixedPaletteProductNodesProgram
    (chart.firstEntries P) 1 _ hcandidate

/-- The first hub nodes are distinct. -/
theorem BGHubClassChart.firstNodes_nodup
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) :
    (chart.firstNodes P).Nodup :=
  P.fixedPaletteProductNodesProgram_nodup (chart.firstEntries P) 1

/-- The first hub nodes are nonzero. -/
theorem BGHubClassChart.firstNodes_nonzero
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (value : P.K)
    (hv : value ∈ chart.firstNodes P) : value ≠ 0 := by
  apply fixedProductNodes_nonzero P (chart.firstEntries P)
    (fun index => ?_) 1 value hv
  have hpositive := chart.positive
    (finProdFinEquiv.symm index).1
    (finProdFinEquiv.symm index).2
  simpa [BGHubClassChart.firstEntries] using
    (algebraMap ℚ P.K).injective.ne (ne_of_gt hpositive)

/-- For every configuration, the image of its second hub moment lies among the second hub nodes. -/
theorem BGHubClassChart.secondNodes_cover
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) :
    algebraMap ℚ P.K (chart.hubMomentSecond config) ∈
      chart.secondNodes P n := by
  let indices : List (Fin (d * (d * d))) :=
    List.ofFn fun v : Fin n =>
      tripleAddress (config.1 v) config.2.1 config.2.2
  have hcandidate :
      algebraMap ℚ P.K (chart.hubMomentSecond config) ∈
        candidateProductValues (chart.secondEntries P) n := by
    have h := listMap_prod_mem_candidateProductValues
      (chart.secondEntries P) n indices (by simp [indices])
    simpa [indices, tripleAddress, pairAddress,
      BGHubClassChart.secondEntries,
      BGHubClassChart.hubMomentSecond,
      List.map_ofFn, List.prod_ofFn, map_prod] using h
  exact P.mem_fixedPaletteProductNodesProgram
    (chart.secondEntries P) n _ hcandidate

/-- For every configuration, the image of its third hub moment lies among the third hub nodes. -/
theorem BGHubClassChart.thirdNodes_cover
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) :
    algebraMap ℚ P.K (chart.hubMomentThird config) ∈
      chart.thirdNodes P n := by
  let indices : List (Fin (d * d)) :=
    List.ofFn fun v : Fin n =>
      pairAddress (config.1 v) config.2.1
  have hcandidate :
      algebraMap ℚ P.K (chart.hubMomentThird config) ∈
        candidateProductValues (chart.thirdEntries P) n := by
    have h := listMap_prod_mem_candidateProductValues
      (chart.thirdEntries P) n indices (by simp [indices])
    simpa [indices, pairAddress,
      BGHubClassChart.thirdEntries,
      BGHubClassChart.hubMomentThird,
      List.map_ofFn, List.prod_ofFn, map_prod] using h
  exact P.mem_fixedPaletteProductNodesProgram
    (chart.thirdEntries P) n _ hcandidate

/-- The second hub nodes are distinct. -/
theorem BGHubClassChart.secondNodes_nodup
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n : ℕ) :
    (chart.secondNodes P n).Nodup :=
  P.fixedPaletteProductNodesProgram_nodup (chart.secondEntries P) n

/-- The third hub nodes are distinct. -/
theorem BGHubClassChart.thirdNodes_nodup
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n : ℕ) :
    (chart.thirdNodes P n).Nodup :=
  P.fixedPaletteProductNodesProgram_nodup (chart.thirdEntries P) n

/-- The second hub nodes are nonzero. -/
theorem BGHubClassChart.secondNodes_nonzero
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n : ℕ) (value : P.K)
    (hv : value ∈ chart.secondNodes P n) : value ≠ 0 := by
  apply fixedProductNodes_nonzero P (chart.secondEntries P)
    (fun index => ?_) n value hv
  let x := (finProdFinEquiv.symm index).1
  let pair := finProdFinEquiv.symm (finProdFinEquiv.symm index).2
  have hpositive : 0 < chart.B x pair.1 * chart.B x pair.2 :=
    mul_pos (chart.positive x pair.1) (chart.positive x pair.2)
  simpa [BGHubClassChart.secondEntries, x, pair] using
    (algebraMap ℚ P.K).injective.ne (ne_of_gt hpositive)

/-- The third hub nodes are nonzero. -/
theorem BGHubClassChart.thirdNodes_nonzero
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n : ℕ) (value : P.K)
    (hv : value ∈ chart.thirdNodes P n) : value ≠ 0 := by
  apply fixedProductNodes_nonzero P (chart.thirdEntries P)
    (fun index => ?_) n value hv
  have hpositive := chart.positive
    (finProdFinEquiv.symm index).1
    (finProdFinEquiv.symm index).2
  simpa [BGHubClassChart.thirdEntries] using
    (algebraMap ℚ P.K).injective.ne (ne_of_gt hpositive)

/-- Any pair attaining the maximal strict entry supplies the first
selected node, regardless of the source size. -/
theorem BGHubClassChart.firstNodes_selected
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (p q : Fin d)
    (hpq : chart.B p q = chart.s) :
    algebraMap ℚ P.K chart.s ∈ chart.firstNodes P := by
  have h := chart.firstNodes_cover P
    (config := ((fun _ : Fin 0 => p), (p, q)))
  simpa [BGHubClassChart.hubMomentFirst, hpq] using h

/-- The second hub nodes are selected. -/
theorem BGHubClassChart.secondNodes_selected
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n : ℕ) (p q : Fin d)
    (hpq : chart.B p q = chart.s) :
    algebraMap ℚ P.K (chart.s ^ n) ∈ chart.secondNodes P n := by
  have h := chart.secondNodes_cover P
    (config := ((fun _ : Fin n => p), (p, q)))
  simpa [BGHubClassChart.hubMomentSecond,
    chart.diagonal p, hpq] using h

/-- The third hub nodes are selected. -/
theorem BGHubClassChart.thirdNodes_selected
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (n k : ℕ) (hk : k ≤ n)
    (p q : Fin d) (hpq : chart.B p q = chart.s) :
    algebraMap ℚ P.K (chart.s ^ k) ∈ chart.thirdNodes P n := by
  have hcandidate :
      algebraMap ℚ P.K (chart.s ^ k) ∈
        candidateProductValues (chart.thirdEntries P) n := by
    have h := listMap_prod_mem_candidateProductValues
      (chart.thirdEntries P) n
      (List.replicate k (pairAddress q p)) (by simpa using hk)
    simpa [BGHubClassChart.thirdEntries,
      pairAddress, chart.symmetric q p, hpq,
      map_pow] using h
  exact P.mem_fixedPaletteProductNodesProgram
    (chart.thirdEntries P) n _ hcandidate

end SymPlGH.Problem.GraphMatrix
