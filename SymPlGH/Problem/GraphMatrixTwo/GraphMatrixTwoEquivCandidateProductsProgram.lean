module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivUniformMomentQueryRow
public import SymPlGH.Complexity.Structured.FixedCountVectorGrid
public import SymPlGH.Complexity.Structured.BoundedExponentMarkerBlocks
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram

/-!
# Candidate weight products from a fixed presented field row

For a fixed matrix-entry row, the source variable count is unary.
The count-vector grid has fixed dimension and polynomial length.
Each bounded count is converted to physical unary markers before
field exponentiation. Exact field equality deduplicates collisions;
zero products are removed before positive-moment inversion.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivCandidateProductsProgram.N := natBitEncoding
open GraphMatrixTwoEquivCandidateProductsProgram
abbrev GraphMatrixTwoEquivCandidateProductsProgram.U := unaryNatBitEncoding

variable {d : ℕ} (P : Presentation d)

/-- A count vector and unary cap produce the product of a fixed
matrix-entry row raised to those bounded counts. The printer still
has a total value on malformed rows of the wrong length. -/
noncomputable def Presentation.countVectorProductProgram
    (entries : List P.K) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding N) U)
      P.bitEncoding := by
  let input := prodBitEncoding (listBitEncoding N) U
  let blocks := boundedExponentMarkerBlocksProgram
  let bases := constant input (listBitEncoding P.bitEncoding) entries
  let paired := (zipFramedListsWithDefault P.bitEncoding
    (listBitEncoding unitBitEncoding) []).comp
      (bases.fanout blocks)
  let powers := (mapFramedList P.fieldPowerMarkersProgram).comp
    paired
  exact P.fieldListProduct.comp powers

/-- Exact physical output of the count-vector product client. -/
theorem Presentation.countVectorProductProgram_run
    (entries : List P.K) (counts : List ℕ) (bound : ℕ) :
    (P.countVectorProductProgram entries).run
        (counts, bound) =
      (((zipFramedListsWithDefault P.bitEncoding
          (listBitEncoding unitBitEncoding) []).run
        (entries, boundedExponentMarkerBlocksProgram.run
          (counts, bound))).map
        (fun pair => pair.1 ^ pair.2.length)).prod := by
  simp [Presentation.countVectorProductProgram]
  apply congrArg List.prod
  apply List.map_congr_left
  intro pair _
  exact P.fieldPowerMarkersProgram_run pair.1 pair.2

/-- On a correctly sized count row bounded by the unary source
count, the total client computes the ordinary positional product. -/
theorem Presentation.countVectorProductProgram_run_of_bounded
    (entries : List P.K) (counts : List ℕ) (bound : ℕ)
    (hlength : counts.length = entries.length)
    (hbound : ∀ count ∈ counts, count ≤ bound) :
    (P.countVectorProductProgram entries).run
        (counts, bound) =
      ((entries.zip counts).map
        (fun pair => pair.1 ^ pair.2)).prod := by
  rw [P.countVectorProductProgram_run,
    boundedExponentMarkerBlocksProgram_run]
  have hblocks : entries.length =
      (counts.map fun count =>
        List.replicate (min count bound) ()).length := by
    simp [hlength]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    P.bitEncoding (listBitEncoding unitBitEncoding) []
    entries _ hblocks]
  induction entries generalizing counts with
  | nil =>
      cases counts with
      | nil => simp
      | cons count rest => simp at hlength
  | cons entry rest ih =>
      cases counts with
      | nil => simp at hlength
      | cons count counts =>
          have hcount : count ≤ bound :=
            hbound count (by simp)
          have hrest : ∀ c ∈ counts, c ≤ bound := by
            intro c hc
            exact hbound c (by simp [hc])
          have hlengthRest : counts.length = rest.length := by
            simpa using hlength
          have hblocksRest : rest.length =
              (counts.map fun c =>
                List.replicate (min c bound) ()).length := by
            simp [hlengthRest]
          simp only [List.map_cons, List.zip_cons_cons,
            List.prod_cons, List.length_replicate,
            Nat.min_eq_left hcount]
          rw [ih counts hlengthRest hrest hblocksRest]

/-- The fixed-dimensional grid is paid for by the unary source
variable count. Each candidate is evaluated by the field program. -/
noncomputable def Presentation.candidateProductsProgram
    (entries : List P.K) :
    Program ℕ (List P.K)
      U (listBitEncoding P.bitEncoding) := by
  let grid := fixedCountVectorGrid entries.length
  let client := (P.countVectorProductProgram entries).comp
    (swapProduct U (listBitEncoding N))
  exact (retainedWordRow client).comp
    ((Program.identity U).fanout grid)

/-- The candidate products program lists the products of the entries over the count vectors up to
    the bound. -/
@[simp] theorem Presentation.candidateProductsProgram_run
    (entries : List P.K) (bound : ℕ) :
    (P.candidateProductsProgram entries).run bound =
      ((fixedCountVectorGrid entries.length).run bound).map
        (fun counts =>
          (P.countVectorProductProgram entries).run
            (counts, bound)) := by
  simp [Presentation.candidateProductsProgram]

section Filter

variable [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]

/-- Nonzero testing is a physical encoded comparison with zero. -/
noncomputable def Presentation.candidateNonzeroProgram :
    Program P.K Bool P.bitEncoding boolBitEncoding := by
  let one := constant P.bitEncoding N 1
  exact equal.comp
    ((P.fieldNonzeroFlagProgram).fanout one)

/-- `candidateNonzeroProgram` decides whether the value is nonzero. -/
@[simp] theorem Presentation.candidateNonzeroProgram_run
    (value : P.K) :
    P.candidateNonzeroProgram.run value =
      decide (value ≠ 0) := by
  by_cases h : value = 0
  · simp [Presentation.candidateNonzeroProgram, h]
  · simp [Presentation.candidateNonzeroProgram, h]

/-- Distinct nonzero candidate products in first-occurrence order.
Their source-paid word length is polynomial for fixed `entries`. -/
noncomputable def Presentation.distinctNonzeroCandidateProductsProgram
    (entries : List P.K) :
    Program ℕ (List P.K)
      U (listBitEncoding P.bitEncoding) :=
  (dedupFramedList P.bitEncoding).comp
    ((filterFramedList P.candidateNonzeroProgram).comp
      (P.candidateProductsProgram entries))

/-- A value lies among the distinct nonzero candidate products exactly when it is a nonzero
    candidate product. -/
theorem Presentation.mem_distinctNonzeroCandidateProducts_iff
    (entries : List P.K) (bound : ℕ)
    (value : P.K) :
    value ∈ (P.distinctNonzeroCandidateProductsProgram
        entries).run bound ↔
      value ≠ 0 ∧
        ∃ counts ∈ (fixedCountVectorGrid
          entries.length).run bound,
          (P.countVectorProductProgram entries).run
            (counts, bound) = value := by
  rw [Presentation.distinctNonzeroCandidateProductsProgram,
    Program.comp_run, mem_dedupFramedList_run,
    Program.comp_run, filterFramedList_run,
    List.mem_filter, P.candidateProductsProgram_run]
  simp only [P.candidateNonzeroProgram_run,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨⟨counts, hcounts, rfl⟩, hnonzero⟩
    exact ⟨hnonzero, counts, hcounts, rfl⟩
  · rintro ⟨hnonzero, counts, hcounts, rfl⟩
    exact ⟨⟨counts, hcounts, rfl⟩, hnonzero⟩

/-- The candidate list is precisely the nonzero set of bounded
positional products. This form has no implementation artifacts from
the grid printer. -/
theorem Presentation.mem_distinctNonzeroCandidateProducts_iff_bounded
    (entries : List P.K) (bound : ℕ) (value : P.K) :
    value ∈ (P.distinctNonzeroCandidateProductsProgram
        entries).run bound ↔
      value ≠ 0 ∧
        ∃ counts : List ℕ,
          counts.length = entries.length ∧
          (∀ count ∈ counts, count ≤ bound) ∧
          ((entries.zip counts).map
            (fun pair => pair.1 ^ pair.2)).prod = value := by
  rw [P.mem_distinctNonzeroCandidateProducts_iff]
  constructor
  · rintro ⟨hnonzero, counts, hgrid, hvalue⟩
    have hlength := fixedCountVectorGrid_tuple_length
      entries.length bound counts hgrid
    have hbound := fixedCountVectorGrid_tuple_bounded
      entries.length bound counts hgrid
    exact ⟨hnonzero, counts, hlength, hbound,
      (P.countVectorProductProgram_run_of_bounded entries counts
        bound hlength hbound).symm.trans hvalue⟩
  · rintro ⟨hnonzero, counts, hlength, hbound, hvalue⟩
    refine ⟨hnonzero, counts, ?_, ?_⟩
    · exact fixedCountVectorGrid_mem_of_bounded
        entries.length bound counts hlength hbound
    · exact (P.countVectorProductProgram_run_of_bounded
        entries counts bound hlength hbound).trans hvalue

/-- The distinct nonzero candidate products have no repetitions. -/
theorem Presentation.distinctNonzeroCandidateProducts_nodup
    (entries : List P.K) (bound : ℕ) :
    ((P.distinctNonzeroCandidateProductsProgram
      entries).run bound).Nodup := by
  exact dedupFramedList_run_nodup P.bitEncoding _

end Filter

end SymPlGH.Statement
