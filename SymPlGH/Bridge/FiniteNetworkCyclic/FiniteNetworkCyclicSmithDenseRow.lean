module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithPivotColumn
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid dense normalization of one cyclic equation

The unary dimension supplies exactly one output frame per variable.
Each frame aggregates all sparse coefficients with that index modulo
the fixed modulus, preserving repeated-term cancellation. The target
residue is copied unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev FiniteNetworkCyclicSmithDenseRow.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseRow
abbrev FiniteNetworkCyclicSmithDenseRow.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseRow.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithDenseRow.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithDenseRow.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithDenseRow.DenseRow := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseRow.Input := prodBitEncoding unaryNatBitEncoding Row

/-- Exactly `count` canonical residues, one for each variable index. -/
def denseCyclicCoefficients
    (modulus count : ℕ) (terms : List (ℕ × ℕ)) : List ℕ :=
  (List.range count).map fun column =>
    rowCoefficientAt modulus column terms

/-- The dense form of a cyclic equation: its coefficient vector and right-hand side. -/
def denseCyclicRow
    (modulus count : ℕ) (row : NumericRow) : List ℕ × ℕ :=
  (denseCyclicCoefficients modulus count row.1, row.2)

/-- The dense coefficients of a sparse row have the variable count as length. -/
@[simp] theorem denseCyclicCoefficients_length
    (modulus count : ℕ) (terms : List (ℕ × ℕ)) :
    (denseCyclicCoefficients modulus count terms).length = count := by
  simp [denseCyclicCoefficients]

/-- The dense coefficients of a sparse row are below the modulus. -/
theorem denseCyclicCoefficients_bound
    (modulus count : ℕ) (terms : List (ℕ × ℕ))
    (hpositive : 0 < modulus) :
    ∀ coefficient ∈ denseCyclicCoefficients modulus count terms,
      coefficient < modulus := by
  intro coefficient hcoefficient
  obtain ⟨column, _, rfl⟩ := List.mem_map.mp hcoefficient
  exact rowCoefficientAt_lt modulus column terms hpositive

/-- Standard TM2: a unary-paid dimension drives the dense output
frames; each frame scans the complete sparse source row. -/
noncomputable def denseCyclicRowProgram
    (modulus : ℕ) :
    Program (ℕ × NumericRow) (List ℕ × ℕ)
      Input DenseRow := by
  let count : Program _ ℕ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Row
  let row : Program _ NumericRow Input Row :=
    projectSecond unaryNatBitEncoding Row
  let terms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp row
  let target : Program _ ℕ Input N :=
    (projectSecond Terms N).comp row
  let columns : Program _ (List ℕ) Input NL :=
    unaryRange.comp count
  let coefficientClient : Program _ ℕ
      (prodBitEncoding Terms N) N :=
    (cyclicRowCoefficientAtProgram modulus).comp
      (swapProduct Terms N)
  let coefficients : Program _ (List ℕ) Input NL :=
    (retainedWordRow coefficientClient).comp
      (terms.fanout columns)
  exact coefficients.fanout target

/-- The dense row program computes the dense form of a row. -/
@[simp] theorem denseCyclicRowProgram_run
    (modulus count : ℕ) (row : NumericRow) :
    (denseCyclicRowProgram modulus).run (count, row) =
      denseCyclicRow modulus count row := by
  simp [denseCyclicRowProgram, denseCyclicRow,
    denseCyclicCoefficients]

/-- Evaluate a dense printed coefficient row against the same
defaulted numeric labels used by `linearRowValue`. -/
def denseCyclicRowValue
    (modulus count : ℕ) (coefficients labels : List ℕ) :
    ZMod modulus :=
  ∑ column : Fin count,
    (((coefficients[column.val]?.getD 0 : ℕ) : ZMod modulus) *
      ((labels[column.val]?.getD 0 : ℕ) : ZMod modulus))

private theorem oneSparseTerm_sum
    (modulus count : ℕ) (term : ℕ × ℕ)
    (hindex : term.1 < count)
    (values : Fin count → ZMod modulus)
    (lookup : ℕ → ZMod modulus)
    (hlookup : ∀ index : Fin count,
      lookup index.val = values index) :
    (∑ index : Fin count,
      (if term.1 = index.val then
        (term.2 : ZMod modulus) else 0) * values index) =
      (term.2 : ZMod modulus) * lookup term.1 := by
  let chosen : Fin count := ⟨term.1, hindex⟩
  calc
    (∑ index : Fin count,
      (if term.1 = index.val then
        (term.2 : ZMod modulus) else 0) * values index) =
        ∑ index : Fin count,
          if index = chosen then
            (term.2 : ZMod modulus) * values index else 0 := by
              apply Finset.sum_congr rfl
              intro index _
              by_cases h : index = chosen
              · subst index
                simp [chosen]
              · have hneq : term.1 ≠ index.val := by
                  intro heq
                  apply h
                  apply Fin.ext
                  exact heq.symm
                simp [h, hneq]
    _ = (term.2 : ZMod modulus) * values chosen := by simp
    _ = (term.2 : ZMod modulus) * lookup term.1 := by
      rw [hlookup chosen]

private theorem sparseColumn_sum_dot
    (modulus count : ℕ) (terms : List (ℕ × ℕ))
    (values : Fin count → ZMod modulus)
    (lookup : ℕ → ZMod modulus)
    (hlookup : ∀ index : Fin count,
      lookup index.val = values index)
    (hindices : ∀ term ∈ terms, term.1 < count) :
    (∑ index : Fin count,
      ((terms.map fun term =>
        if term.1 = index.val then
          (term.2 : ZMod modulus) else 0).sum) *
        values index) =
      (terms.map fun term =>
        (term.2 : ZMod modulus) * lookup term.1).sum := by
  induction terms with
  | nil => simp
  | cons term tail ih =>
      have hindex : term.1 < count :=
        hindices term (by simp)
      have htail : ∀ next ∈ tail, next.1 < count := by
        intro next hmem
        exact hindices next (by simp [hmem])
      simp only [List.map_cons, List.sum_cons,
        add_mul, Finset.sum_add_distrib]
      rw [oneSparseTerm_sum modulus count term hindex
        values lookup hlookup, ih htail]

/-- Dense normalization preserves the exact cyclic row value when
every sparse variable reference lies within the unary-paid width.
Canonical label bounds are not needed for this equality. -/
theorem denseCyclicRowValue_eq_sparse
    (modulus count : ℕ)
    (row : NumericRow) (labels : List ℕ)
    (hindices : ∀ term ∈ row.1, term.1 < count) :
    denseCyclicRowValue modulus count
        (denseCyclicRow modulus count row).1 labels =
      linearRowValue modulus labels row.1 := by
  have hcoefficient (index : Fin count) :
      (((denseCyclicCoefficients modulus count row.1)[index.val]?.getD 0 : ℕ) :
        ZMod modulus) =
      (row.1.map fun term =>
        if term.1 = index.val then
          (term.2 : ZMod modulus) else 0).sum := by
    have hposition : index.val <
        (denseCyclicCoefficients modulus count row.1).length := by
      rw [denseCyclicCoefficients_length]
      exact index.isLt
    rw [List.getElem?_eq_getElem hposition]
    simp [denseCyclicCoefficients,
      List.getElem_map, List.getElem_range,
      rowCoefficientAt_cast]
  simp only [denseCyclicRowValue, denseCyclicRow]
  simp_rw [hcoefficient]
  exact sparseColumn_sum_dot modulus count row.1
    (fun index =>
      ((labels[index.val]?.getD 0 : ℕ) : ZMod modulus))
    (fun index =>
      ((labels[index]?.getD 0 : ℕ) : ZMod modulus))
    (by intro index; rfl) hindices

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
