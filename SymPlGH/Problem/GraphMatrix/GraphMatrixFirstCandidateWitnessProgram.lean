module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivCandidateProductsProgram
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# Source-paid first count witness for an exact candidate product

The fixed-dimensional count grid and its entry-product row are printed
from the same unary source cap. The audited framed-list first-occurrence
scanner chooses the first matching product, and the aligned selector
returns its count row. An absent target returns the empty row.
Multiplicative-basis injectivity is not used.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]

/-- First grid count row whose exact product is the requested field
value. The source cap is unary, and the fixed entry row determines the
grid dimension; every stage is a physically compiled `Program`. -/
noncomputable def Presentation.firstCandidateCountWitnessProgram
    (entries : List P.K) :
    Program (ℕ × P.K) (List ℕ)
      (prodBitEncoding unaryNatBitEncoding P.bitEncoding)
      (listBitEncoding natBitEncoding) := by
  let U := unaryNatBitEncoding
  let V := P.bitEncoding
  let input := prodBitEncoding U V
  let cap : Program (ℕ × P.K) ℕ input U :=
    projectFirst U V
  let value : Program (ℕ × P.K) P.K input V :=
    projectSecond U V
  let products := (P.candidateProductsProgram entries).comp cap
  let grid := (fixedCountVectorGrid entries.length).comp cap
  exact (firstValueForKey V (listBitEncoding natBitEncoding) []).comp
    (value.fanout (products.fanout grid))

/-- The witness program searches the fixed count vector grid for the first match. -/
@[simp] theorem Presentation.firstCandidateCountWitnessProgram_run
    (entries : List P.K) (cap : ℕ) (value : P.K) :
    (P.firstCandidateCountWitnessProgram entries).run (cap, value) =
      ((fixedCountVectorGrid entries.length).run cap)[
        ((P.candidateProductsProgram entries).run cap).idxOf value]?.getD [] := by
  simp [Presentation.firstCandidateCountWitnessProgram]

/-- A present candidate yields an actual row of the physically printed
grid whose product is exactly the requested field value. -/
theorem Presentation.firstCandidateCountWitnessProgram_correct
    (entries : List P.K) (cap : ℕ) (value : P.K)
    (hvalue : value ∈ (P.candidateProductsProgram entries).run cap) :
    let row := (P.firstCandidateCountWitnessProgram entries).run (cap, value)
    row ∈ (fixedCountVectorGrid entries.length).run cap ∧
      (P.countVectorProductProgram entries).run (row, cap) = value := by
  let grid := (fixedCountVectorGrid entries.length).run cap
  let productOf : List ℕ → P.K := fun row =>
    (P.countVectorProductProgram entries).run (row, cap)
  let products := (P.candidateProductsProgram entries).run cap
  have hproducts : products = grid.map productOf := by
    simp [products, grid, productOf]
  let index := products.idxOf value
  have hindexProducts : index < products.length := by
    exact List.idxOf_lt_length_iff.mpr hvalue
  have hindex : index < grid.length := by
    simpa only [hproducts, List.length_map] using hindexProducts
  have hselected :
      (P.firstCandidateCountWitnessProgram entries).run (cap, value) =
        grid[index] := by
    rw [P.firstCandidateCountWitnessProgram_run]
    change grid[products.idxOf value]?.getD [] = grid[index]
    simp [index, hindex]
  have hproduct : productOf grid[index] = value := by
    have hget : (grid.map productOf)[index]? = some value := by
      rw [← hproducts]
      exact List.getElem?_idxOf hvalue
    simpa [List.getElem?_map, hindex] using hget
  rw [hselected]
  exact ⟨List.getElem_mem hindex, hproduct⟩

/-- Every node retained by the nonzero deduplicated candidate printer
has a bounded first count witness. The bound is on the physically
returned row, not on an abstract existential choice. -/
theorem Presentation.firstCandidateCountWitnessProgram_of_nonzero_node
    [DecidableEq P.K]
    (entries : List P.K) (cap : ℕ) (value : P.K)
    (hnode : value ∈
      (P.distinctNonzeroCandidateProductsProgram entries).run cap) :
    let row := (P.firstCandidateCountWitnessProgram entries).run (cap, value)
    row.length = entries.length ∧
      (∀ count ∈ row, count ≤ cap) ∧
      (P.countVectorProductProgram entries).run (row, cap) = value := by
  have hcandidate : value ∈ (P.candidateProductsProgram entries).run cap := by
    obtain ⟨_, counts, hgrid, hvalue⟩ :=
      (P.mem_distinctNonzeroCandidateProducts_iff entries cap value).mp hnode
    rw [P.candidateProductsProgram_run]
    exact List.mem_map.mpr ⟨counts, hgrid, hvalue⟩
  have hcorrect := P.firstCandidateCountWitnessProgram_correct
    entries cap value hcandidate
  exact ⟨fixedCountVectorGrid_tuple_length entries.length cap _ hcorrect.1,
    fixedCountVectorGrid_tuple_bounded entries.length cap _ hcorrect.1,
    hcorrect.2⟩

end SymPlGH.Statement
