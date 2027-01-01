module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivCandidateProductsProgram
public import SymPlGH.Core.Finite.FinitePaletteProductClasses

/-!
# Source-paid candidate products for a fixed exact field row

The unary source bound pays for a fixed-dimensional count-vector grid.
Exact field arithmetic evaluates each row, and physical deduplication
prints distinct nodes. Every product of at most that many entries is
present; printed nodes may include products with larger total counts.
-/

@[expose] public section

namespace SymPlGH.Statement
open scoped Classical BigOperators
open SymPlGH.Core
open SymPlGH.Complexity.Structured

private theorem list_zip_ofFn_map_pow
    {n : ℕ} {K : Type} [CommMonoid K]
    (f : Fin n → K) (counts : Fin n → ℕ) :
    (((List.ofFn f).zip (List.ofFn counts)).map
      (fun pair => pair.1 ^ pair.2)).prod =
      ∏ i : Fin n, f i ^ counts i := by
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Print distinct exact products of a fixed row, using unary source
input for the coordinatewise count bound. -/
noncomputable def Presentation.fixedPaletteProductNodesProgram
    {d n : ℕ} (P : Presentation d) (weight : Fin n → P.K) :
    Program ℕ (List P.K)
      unaryNatBitEncoding (listBitEncoding P.bitEncoding) := by
  classical
  exact (dedupFramedList P.bitEncoding).comp
    (P.candidateProductsProgram (List.ofFn weight))

/-- Every bounded-length palette product occurs in the printed list. -/
theorem Presentation.mem_fixedPaletteProductNodesProgram
    {d n : ℕ} (P : Presentation d) (weight : Fin n → P.K)
    (bound : ℕ) (value : P.K)
    (hvalue : value ∈ candidateProductValues weight bound) :
    value ∈ (P.fixedPaletteProductNodesProgram weight).run bound := by
  classical
  rw [Presentation.fixedPaletteProductNodesProgram,
    Program.comp_run, mem_dedupFramedList_run,
    P.candidateProductsProgram_run]
  obtain ⟨counts, _, rfl⟩ := Finset.mem_image.mp hvalue
  apply List.mem_map.mpr
  let row : List ℕ := List.ofFn (fun i : Fin n => (counts i).val)
  refine ⟨row, ?_, ?_⟩
  · apply fixedCountVectorGrid_mem_of_bounded
      (List.ofFn weight).length bound row
    · simp [row]
    · intro count hcount
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcount
      exact Nat.le_of_lt_succ (counts i).isLt
  · rw [P.countVectorProductProgram_run_of_bounded]
    · rw [list_zip_ofFn_map_pow]
      rfl
    · simp [row]
    · intro count hcount
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcount
      exact Nat.le_of_lt_succ (counts i).isLt

/-- The physical printer removes equal field values. -/
theorem Presentation.fixedPaletteProductNodesProgram_nodup
    {d n : ℕ} (P : Presentation d) (weight : Fin n → P.K)
    (bound : ℕ) :
    ((P.fixedPaletteProductNodesProgram weight).run bound).Nodup := by
  classical
  exact dedupFramedList_run_nodup P.bitEncoding _

end SymPlGH.Statement
