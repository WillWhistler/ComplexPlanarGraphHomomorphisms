module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFieldMap

/-!
# Quadratic source values through a fixed field embedding

The field-valued word printer uses only multiplication, fixed powers,
and the unit default for absent table cells. These operations commute
with the fixed algebra embedding on canonical coefficient words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open FiniteNetworkCyclicSmith
open scoped BigOperators Classical

variable {d : ℕ} (P Q : Presentation d)
  (old : P.K →ₐ[ℚ] Q.K)

private theorem mappedOption_read
    (values : List P.K) (index : ℕ) :
    (Option.map old values[index]?).getD 1 =
      old (values[index]?.getD 1) := by
  cases values[index]? <;> simp

private theorem mappedTable_read
    (rows : List (List P.K)) (first second : ℕ) :
    ((((Option.map (List.map old) rows[first]?).getD [])[second]?).getD 1) =
      old (((rows[first]?.getD [])[second]?).getD 1) := by
  cases rows[first]? with
  | none => simp
  | some row =>
      simp only [Option.map_some, Option.getD_some]
      simp [mappedOption_read]

/-- Exact field transport of the physical quadratic coefficient-word
program on its canonical fixed-modulus input domain. -/
theorem fieldQuadraticCoefficientWordProgram_map
    (modulus : ℕ)
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K))
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus) :
    old ((P.fieldQuadraticCoefficientWordProgram modulus).run
      (coefficients, (phases, polarRows))) =
    (Q.fieldQuadraticCoefficientWordProgram modulus).run
      (coefficients,
        (phases.map old, polarRows.map (List.map old))) := by
  rw [P.fieldQuadraticCoefficientWordProgram_exact
      modulus coefficients phases polarRows hcanonical,
    Q.fieldQuadraticCoefficientWordProgram_exact
      modulus coefficients (phases.map old)
      (polarRows.map (List.map old)) hcanonical]
  simp [quadraticWordSelfPackets,
    quadraticWordCrossPackets,
    quadraticCyclicFieldValue,
    mappedTable_read, mappedOption_read, map_list_prod,
    List.map_map, Function.comp_def, map_mul, map_pow]

/-- The coefficient sum maps through the field embedding term by term. -/
theorem fixedCyclicQuadraticNetworkValue_map
    (modulus : ℕ) (positive : 0 < modulus)
    (input : FixedCyclicQuadraticNetworkWord P) :
    old (fixedCyclicQuadraticNetworkValue P modulus positive input) =
      fixedCyclicQuadraticNetworkValue Q modulus positive
        (fixedCyclicQuadraticFieldMap P Q old input) := by
  let : NeZero modulus := ⟨positive.ne'⟩
  unfold fixedCyclicQuadraticNetworkValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  let word := List.ofFn fun i => (assignment i).val
  have canonical : ∀ value ∈ word, value < modulus := by
    intro value mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact (assignment i).val_lt
  change old (if SystemSolution modulus input.1 word then
      input.2.1 * (P.fieldQuadraticCoefficientWordProgram modulus).run (word, input.2.2)
      else 0) =
    if SystemSolution modulus input.1 word then
      old input.2.1 * (Q.fieldQuadraticCoefficientWordProgram modulus).run
        (word, (input.2.2.1.map old, input.2.2.2.map (List.map old))) else 0
  by_cases supported : SystemSolution modulus input.1 word
  · rw [ite_eq_left supported, ite_eq_left supported, map_mul,
      fieldQuadraticCoefficientWordProgram_map P Q old modulus word
        input.2.2.1 input.2.2.2 canonical]
  · rw [ite_eq_right supported, ite_eq_right supported, map_zero]

/-- A field embedding leaves the supported coset and its normalized
complex quadratic phase unchanged. -/
theorem fixedCyclicQuadraticNetworkEasy_map
    (modulus : ℕ) (positive : 0 < modulus)
    (embeddingP : P.K →+* ℂ)
    (embeddingQ : Q.K →+* ℂ)
    (hcomplex : ∀ x : P.K, embeddingQ (old x) = embeddingP x)
    (input : FixedCyclicQuadraticNetworkWord P)
    (heasy : FixedCyclicQuadraticNetworkEasy P modulus positive embeddingP input) :
    FixedCyclicQuadraticNetworkEasy Q modulus positive embeddingQ
      (fixedCyclicQuadraticFieldMap P Q old input) := by
  intro coset hsolveQ
  have hsolveP :
      (fixedCyclicQuadraticSupportProgram P modulus positive).run input = some coset := by
    exact hsolveQ
  obtain ⟨phase, hnormalized, hquad⟩ :=
    heasy coset hsolveP
  refine ⟨phase, ?_, hquad⟩
  have hcoset :=
    fixedCyclicQuadraticSupportProgram_some_exact
      P modulus positive
      input coset hsolveP
  have : NeZero modulus :=
    ⟨Nat.ne_of_gt positive⟩
  have hoffset : ∀ value ∈ coset.2.1,
      value < modulus := hcoset.2.1.2.2.1
  intro kernel
  let shifted : List ℕ :=
    List.ofFn fun i : Fin coset.1 =>
      (cosetTypedVector modulus coset.1
        coset.2.1 i + kernel.val i).val
  have hshift : ∀ value ∈ shifted,
      value < modulus := by
    intro value hvalue
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ZMod.val_lt _
  have hmapShift :=
    fieldQuadraticCoefficientWordProgram_map P Q old
      modulus shifted input.2.2.1
        input.2.2.2 hshift
  have hmapOffset :=
    fieldQuadraticCoefficientWordProgram_map P Q old
      modulus coset.2.1 input.2.2.1
        input.2.2.2 hoffset
  change embeddingQ
      ((Q.fieldQuadraticCoefficientWordProgram
        modulus).run
        (shifted,
          (input.2.2.1.map old,
            input.2.2.2.map (List.map old)))) =
    embeddingQ
      ((Q.fieldQuadraticCoefficientWordProgram
        modulus).run
        (coset.2.1,
          (input.2.2.1.map old,
            input.2.2.2.map (List.map old)))) *
      phase kernel
  rw [← hmapShift, ← hmapOffset, hcomplex, hcomplex]
  exact hnormalized kernel

end SymPlGH.Bridge
