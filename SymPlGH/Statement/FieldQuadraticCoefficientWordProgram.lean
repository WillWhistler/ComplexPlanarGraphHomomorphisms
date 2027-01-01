module

public import SymPlGH.Statement.FieldQuadraticWordPacketCompiler

/-!
# Costed fixed-modulus quadratic coefficient-word phase

The source-paid packet compiler and the fixed-field bounded term
evaluator compose into one standard-TM2 program. One coefficient
word, one normalized generator-phase row, and one polarization square
determine its exact field phase when all coefficient residues are
canonical for the construction-time fixed modulus.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FieldQuadraticCoefficientWordProgram.N := natBitEncoding
open FieldQuadraticCoefficientWordProgram
abbrev FieldQuadraticCoefficientWordProgram.NRow := listBitEncoding N
noncomputable abbrev FieldQuadraticCoefficientWordProgram.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev FieldQuadraticCoefficientWordProgram.FRow (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev FieldQuadraticCoefficientWordProgram.FRows (P : Presentation d) :=
  listBitEncoding (FRow P)
noncomputable abbrev FieldQuadraticCoefficientWordProgram.Source (P : Presentation d) :=
  prodBitEncoding NRow
    (prodBitEncoding (FRow P) (FRows P))

/-- Physical indexed coefficients retain their original canonical
residue bound. -/
theorem quadraticIndexedCoefficients_bound
    (modulus : ℕ) (coefficients : List ℕ)
    (hcoefficients : ∀ value ∈ coefficients,
      value < modulus)
    (entry : ℕ × ℕ)
    (hentry : entry ∈
      quadraticIndexedCoefficients coefficients) :
    entry.2 < modulus := by
  rw [quadraticIndexedCoefficients,
    List.mapIdx_eq_ofFn] at hentry
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hentry
  exact hcoefficients _
    (List.getElem_mem index.isLt)

/-- Every self packet uses one original coefficient unchanged. -/
theorem quadraticWordSelfPackets_bound
    {K : Type*} [One K]
    (modulus : ℕ)
    (coefficients : List ℕ)
    (phases : List K) (polarRows : List (List K))
    (hcoefficients : ∀ value ∈ coefficients,
      value < modulus)
    (entry : (K × K) × ℕ)
    (hentry : entry ∈ quadraticWordSelfPackets
      coefficients phases polarRows) :
    entry.2 < modulus := by
  obtain ⟨indexed, hindexed, rfl⟩ :=
    List.mem_map.mp hentry
  exact quadraticIndexedCoefficients_bound
    modulus coefficients hcoefficients indexed hindexed

/-- Both coordinates of every cross packet come from original
canonical coefficients. Filtering the upper triangle cannot invent
a new residue. -/
theorem quadraticWordCrossPackets_bound
    {K : Type*} [One K]
    (modulus : ℕ)
    (coefficients : List ℕ)
    (polarRows : List (List K))
    (hcoefficients : ∀ value ∈ coefficients,
      value < modulus)
    (entry : K × (ℕ × ℕ))
    (hentry : entry ∈ quadraticWordCrossPackets
      coefficients polarRows) :
    entry.2.1 < modulus ∧
      entry.2.2 < modulus := by
  obtain ⟨pair, hpair, rfl⟩ :=
    List.mem_map.mp hentry
  have hcartesian := (List.mem_filter.mp hpair).1
  obtain ⟨left, hleft, hright⟩ :=
    List.mem_flatMap.mp hcartesian
  obtain ⟨right, hrightIndexed, heq⟩ :=
    List.mem_map.mp hright
  cases heq
  exact ⟨quadraticIndexedCoefficients_bound
    modulus coefficients hcoefficients left hleft,
    quadraticIndexedCoefficients_bound
      modulus coefficients hcoefficients right hrightIndexed⟩

/-- Complete standard-TM2 field evaluator for one canonical
coefficient word over a fixed modulus. -/
noncomputable def Presentation.fieldQuadraticCoefficientWordProgram
    (modulus : ℕ) :
    Program
      (List ℕ × (List P.K × List (List P.K)))
      P.K (Source P) (E P) :=
  (P.fieldBoundedQuadraticWordProgram modulus).comp
    P.fieldQuadraticWordPacketProgram

/-- The coefficient word program runs the bounded quadratic word program on the self packets and
    the cross packets of the coefficients. -/
@[simp] theorem Presentation.fieldQuadraticCoefficientWordProgram_run
    (modulus : ℕ)
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K)) :
    (P.fieldQuadraticCoefficientWordProgram modulus).run
        (coefficients, (phases, polarRows)) =
      (P.fieldBoundedQuadraticWordProgram modulus).run
        (quadraticWordSelfPackets
            coefficients phases polarRows,
          quadraticWordCrossPackets
            coefficients polarRows) := by
  simp [fieldQuadraticCoefficientWordProgram]

/-- Exact field formula on every canonical coefficient word. The
fallback table value one is harmless on a verified official square,
whose source index bounds are proved separately. -/
theorem Presentation.fieldQuadraticCoefficientWordProgram_exact
    (modulus : ℕ)
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K))
    (hcoefficients : ∀ value ∈ coefficients,
      value < modulus) :
    (P.fieldQuadraticCoefficientWordProgram modulus).run
        (coefficients, (phases, polarRows)) =
      ((quadraticWordSelfPackets
          coefficients phases polarRows).map
        fun entry => quadraticCyclicFieldValue
          P entry.1 entry.2).prod *
      ((quadraticWordCrossPackets
          coefficients polarRows).map
        fun entry =>
          entry.1 ^ (entry.2.1 * entry.2.2)).prod := by
  rw [P.fieldQuadraticCoefficientWordProgram_run]
  exact P.fieldBoundedQuadraticWordProgram_exact modulus
    (quadraticWordSelfPackets
      coefficients phases polarRows)
    (quadraticWordCrossPackets
      coefficients polarRows)
    (quadraticWordSelfPackets_bound
      modulus coefficients phases polarRows
      hcoefficients)
    (quadraticWordCrossPackets_bound
      modulus coefficients polarRows
      hcoefficients)

end SymPlGH.Statement
