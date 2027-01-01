module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParityRowsProgram
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge

/-!
# Meaning of printed product-type parity equations

For checked endpoints, the printed Boolean dot-product equation says
exactly that the two source colours are equal or unequal as directed
by the original product factor. The coefficient XOR is essential for
self-edges: an unequal self-edge becomes `0 = 1`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian

private theorem productTypeBoolDot_endpointIndicator
    {n : ℕ} (first second : Fin n)
    (values : Fin n → Bool) :
    boolDot
      (List.ofFn fun vertex : Fin n =>
        decide (first = vertex) ^^ decide (second = vertex))
      (List.ofFn values) = (values first ^^ values second) := by
  apply boolParityValue_injective
  rw [boolParityValue_boolDot_ofFn, boolParityValue_xor]
  have hcoeff (vertex : Fin n) :
      boolParityValue
        (decide (first = vertex) ^^ decide (second = vertex)) =
      (if vertex = first then 1 else 0) +
        (if vertex = second then 1 else 0) := by
    by_cases hfirst : first = vertex
    · by_cases hsecond : second = vertex
      · simp [hfirst, hsecond, boolParityValue, CharTwo.add_self_eq_zero]
      · simp [hfirst, hsecond, boolParityValue, eq_comm]
    · by_cases hsecond : second = vertex
      · simp [hfirst, hsecond, boolParityValue, eq_comm]
      · simp [hfirst, hsecond, boolParityValue, eq_comm]
  simp_rw [hcoeff, add_mul]
  rw [Finset.sum_add_distrib]
  simp

private theorem productTypeRangeIndicator_eq_ofFn
    {n : ℕ} (first second : Fin n) :
    (List.range n).map (fun column =>
      decide (column = first.val) ^^ decide (column = second.val)) =
      List.ofFn (fun vertex : Fin n =>
        decide (first = vertex) ^^ decide (second = vertex)) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn, Fin.ext_iff]
    rw [decide_eq_decide.mpr
        (eq_comm (a := index) (b := first.val)),
      decide_eq_decide.mpr
        (eq_comm (a := index) (b := second.val))]

def productTypeFinBit (colour : Fin 2) : Bool :=
  decide (colour = 1)

private theorem productTypeFinBit_xor_iff
    (first second : Fin 2) (unequal : Bool) :
    ((productTypeFinBit first ^^ productTypeFinBit second) = unequal) ↔
      if unequal then first ≠ second else first = second := by
  fin_cases first <;> fin_cases second <;> cases unequal <;>
    decide

/-- A printed width-`n` parity row on checked endpoint IDs is
satisfied precisely when the corresponding numeric edge holds. -/
theorem productTypeParityRow_satisfied_iff
    {n : ℕ} (assignment : Fin n → Fin 2)
    (first second : Fin n) (unequal : Bool) :
    BoolParityRow.Satisfied
      (productTypeParityRowProgram.run
        (List.range n, (first.val, (second.val, unequal))))
      (List.ofFn fun vertex =>
        productTypeFinBit (assignment vertex)) ↔
      NumericProductTypeEdgeHolds assignment
        (first.val, (second.val, unequal)) := by
  rw [productTypeParityRowProgram_run,
    productTypeRangeIndicator_eq_ofFn]
  simp only [BoolParityRow.Satisfied,
    productTypeBoolDot_endpointIndicator]
  have hnumeric :
      NumericProductTypeEdgeHolds assignment
        (first.val, (second.val, unequal)) ↔
      (if unequal then assignment first ≠ assignment second
        else assignment first = assignment second) := by
    simp [NumericProductTypeEdgeHolds]
  rw [hnumeric]
  exact productTypeFinBit_xor_iff
    (assignment first) (assignment second) unequal

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- Every edge printed from a checked numeric CSP has two genuine
source variable IDs. -/
private theorem fixedProductTypePrintedEdge_valid
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (edge : ℕ × (ℕ × Bool))
    (hedge : edge ∈
      (fixedProductTypeAllEdgesProgram P language data).run code) :
    edge.1 < code.variableCount ∧ edge.2.1 < code.variableCount := by
  rw [fixedProductTypeAllEdgesProgram_checked
    P language data code hwell] at hedge
  obtain ⟨row, hrow, hedge⟩ := List.mem_flatten.mp hedge
  obtain ⟨constraint, rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨relation, _, rfl⟩ := List.mem_map.mp hedge
  exact ⟨(code.variableAt hwell constraint relation.left).isLt,
    (code.variableAt hwell constraint relation.right).isLt⟩

/-- Satisfaction of the source-paid complete Boolean equation row
list is equivalent to the original binary parity constraints. -/
theorem fixedProductTypeParityRowsSatisfied_iff_consistent
    (assignment : Fin code.variableCount → Fin 2) :
    (∀ row ∈ (fixedProductTypeParityRowsProgram
      P language data).run code,
      BoolParityRow.Satisfied row
        (List.ofFn fun vertex =>
          productTypeFinBit (assignment vertex))) ↔
      (data.instanceFactorization P language code hwell).Consistent
        (code.denoteWeighted language hwell) assignment := by
  rw [fixedProductTypeParityRowsProgram_run]
  let edges := (fixedProductTypeAllEdgesProgram P language data).run code
  let values := List.ofFn fun vertex : Fin code.variableCount =>
    productTypeFinBit (assignment vertex)
  have hpoint (edge : ℕ × (ℕ × Bool)) (hedge : edge ∈ edges) :
      BoolParityRow.Satisfied
        (((List.range code.variableCount).map fun column =>
          (decide (column = edge.1) ^^
            decide (column = edge.2.1)), edge.2.2)) values ↔
        NumericProductTypeEdgeHolds assignment edge := by
    obtain ⟨hleft, hright⟩ :=
      fixedProductTypePrintedEdge_valid
        P language data code hwell edge hedge
    let first : Fin code.variableCount := ⟨edge.1, hleft⟩
    let second : Fin code.variableCount := ⟨edge.2.1, hright⟩
    simpa only [productTypeParityRowProgram_run] using
      (productTypeParityRow_satisfied_iff
        assignment first second edge.2.2)
  simp only [List.forall_mem_map]
  constructor
  · intro h
    apply (fixedProductTypeConsistent_iff_printedEdges
      P language data code hwell assignment).2
    intro edge hedge
    exact (hpoint edge hedge).1 (h edge hedge)
  · intro h edge hedge
    exact (hpoint edge hedge).2
      ((fixedProductTypeConsistent_iff_printedEdges
        P language data code hwell assignment).1 h edge hedge)

end SymPlGH.Bridge
