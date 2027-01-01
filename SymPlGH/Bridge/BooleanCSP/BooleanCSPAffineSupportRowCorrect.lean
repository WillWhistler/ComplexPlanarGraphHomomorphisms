module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportRowProgram
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge

/-!
# Meaning of source-paid affine-support equations

The global coefficient at a source variable is the parity of its
local-port coefficients. This file identifies the printed global row
with the original local parity equation on every checked numeric CSP
instance. The proof includes repeated variables and zero-arity rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian

private theorem boolDot_projected_finite
    {n m : ℕ} (coeff : Fin m → Bool)
    (scope : Fin m → Fin n) (assignment : Fin n → Bool) :
    boolDot
      (List.ofFn fun vertex : Fin n =>
        boolDot (List.ofFn coeff)
          (List.ofFn fun port : Fin m =>
            decide (vertex = scope port)))
      (List.ofFn assignment) =
    boolDot (List.ofFn coeff)
      (List.ofFn fun port : Fin m => assignment (scope port)) := by
  apply boolParityValue_injective
  rw [boolParityValue_boolDot_ofFn,
    boolParityValue_boolDot_ofFn]
  simp_rw [boolParityValue_boolDot_ofFn]
  have hindicator (port : Fin m) (vertex : Fin n) :
      boolParityValue (decide (vertex = scope port)) =
        if vertex = scope port then 1 else 0 := by
    by_cases h : vertex = scope port <;>
      simp [h, boolParityValue]
  simp_rw [hindicator]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  congr 1
  ext port
  simp

private theorem range_map_eq_ofFn {α : Type*}
    (n : ℕ) (f : ℕ → α) :
    (List.range n).map f =
      List.ofFn fun index : Fin n => f index.val := by
  calc
    (List.range n).map f =
        ((List.finRange n).map fun index : Fin n => index.val).map f := by
          rw [List.map_coe_finRange_eq_range]
    _ = List.ofFn (fun index : Fin n => f index.val) := by
      simp only [List.map_map, List.ofFn_eq_map, Function.comp_def]

private theorem boolDot_projected_list
    {n : ℕ} (scope : List ℕ) (coeff : List Bool)
    (hcoeff : coeff.length = scope.length)
    (hscope : ∀ source ∈ scope, source < n)
    (assignment : Fin n → Bool) :
    boolDot
      ((List.range n).map fun vertex =>
        boolDot coeff
          (scope.map fun source => decide (vertex = source)))
      (List.ofFn assignment) =
    boolDot coeff
      (List.ofFn fun port : Fin scope.length =>
        assignment ⟨scope[port.val],
          hscope scope[port.val] (List.getElem_mem port.isLt)⟩) := by
  let scopeFin : Fin scope.length → Fin n := fun port =>
    ⟨scope[port.val],
      hscope scope[port.val] (List.getElem_mem port.isLt)⟩
  let coeffFin : Fin scope.length → Bool := fun port =>
    coeff[port.val]'(by omega)
  have hcoeffList : List.ofFn coeffFin = coeff := by
    apply List.ext_getElem
    · simp [hcoeff]
    · intro index hleft hright
      simp [coeffFin]
  have hscopeMarks (vertex : Fin n) :
      List.ofFn (fun port : Fin scope.length =>
        decide (vertex = scopeFin port)) =
      scope.map (fun source => decide (vertex.val = source)) := by
    rw [← List.ofFn_getElem_eq_map]
    congr 1
  rw [range_map_eq_ofFn]
  simp_rw [← hcoeffList]
  simp_rw [← hscopeMarks]
  exact boolDot_projected_finite coeffFin scopeFin assignment

private theorem boolDot_projected_ofFn
    {n m : ℕ} (scope : Fin m → Fin n)
    (coeff : List Bool) (hcoeff : coeff.length = m)
    (assignment : Fin n → Bool) :
    boolDot
      ((List.range n).map fun vertex =>
        boolDot coeff
          ((List.ofFn fun port : Fin m => (scope port).val).map
            fun source => decide (vertex = source)))
      (List.ofFn assignment) =
    boolDot coeff
      (List.ofFn fun port : Fin m => assignment (scope port)) := by
  have hbounded :
      ∀ source ∈ (List.ofFn fun port : Fin m =>
        (scope port).val), source < n := by
    intro source hsource
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hsource
    exact (scope port).isLt
  have hgeneral := boolDot_projected_list
    (List.ofFn fun port : Fin m => (scope port).val)
    coeff (by simpa using hcoeff) hbounded assignment
  convert hgeneral using 1
  simp

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

/-- At one checked source occurrence, a printed global parity row is
satisfied exactly when its original local support equation is. -/
theorem fixedAffineSupportConstraintRow_satisfied_iff
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (constraint : Fin code.constraints.length)
    (row : BoolParityRow)
    (hrow : row ∈ tables.supportRows
      (code.labelAt hwell constraint))
    (assignment : Fin code.variableCount → Fin 2) :
    BoolParityRow.Satisfied
      (fixedAffineSupportProjectedRowProgram.run
        (((code.constraintAt constraint).scope,
          List.range code.variableCount), row))
      (List.ofFn fun vertex => decide (assignment vertex = 1)) ↔
    BoolParityRow.Satisfied row
      (List.ofFn fun port =>
        decide (assignment
          (code.variableAt hwell constraint port) = 1)) := by
  have hcoeff : row.1.length =
      language.arity (code.labelAt hwell constraint) :=
    tables.supportWidth _ row hrow
  have hscope := code.constraintAt_scope_eq_ofFn_variableAt
    hwell constraint
  have hdot := boolDot_projected_ofFn
    (code.variableAt hwell constraint) row.1 hcoeff
    (fun vertex => decide (assignment vertex = 1))
  rw [← hscope] at hdot
  rw [fixedAffineSupportProjectedRowProgram_run]
  simp only [BoolParityRow.Satisfied, hdot]

/-- The complete printed parity system has precisely the same
satisfying assignments as all local affine supports of the checked
numeric CSP instance. -/
theorem fixedAffineSupportAllRows_satisfied_iff
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin 2) :
    (∀ row ∈
      (fixedAffineSupportAllRowsProgram P language tables).run code,
        BoolParityRow.Satisfied row
          (List.ofFn fun vertex => decide (assignment vertex = 1))) ↔
    ∀ constraint : Fin code.constraints.length,
      ∀ row ∈ tables.supportRows (code.labelAt hwell constraint),
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide
            (assignment (code.variableAt hwell constraint port) = 1)) := by
  rw [fixedAffineSupportAllRowsProgram_run]
  constructor
  · intro hall constraint row hrow
    have hlookup :
        (tables.supportRowTable P language).getD
          (code.constraintAt constraint).label [] =
        tables.supportRows (code.labelAt hwell constraint) := by
      simpa only [fixedAffineSupportRowsLookupProgram_run,
        RawInstance.labelAt] using
        fixedAffineSupportRowsLookupProgram_valid P language tables
          (code.labelAt hwell constraint)
    have hprinted :
        ((List.range code.variableCount).map fun vertex =>
          boolDot row.1
            ((code.constraintAt constraint).scope.map fun source =>
              decide (vertex = source)), row.2) ∈
          code.constraints.flatMap fun item =>
            ((tables.supportRowTable P language).getD item.label []).map
              fun localRow =>
                ((List.range code.variableCount).map fun vertex =>
                  boolDot localRow.1
                    (item.scope.map fun source =>
                      decide (vertex = source)), localRow.2) := by
      apply List.mem_flatMap.mpr
      refine ⟨code.constraintAt constraint,
        code.constraintAt_mem constraint, ?_⟩
      apply List.mem_map.mpr
      exact ⟨row, by simpa only [hlookup] using hrow, rfl⟩
    have hphysical := hall _ hprinted
    exact (fixedAffineSupportConstraintRow_satisfied_iff
      P language tables code hwell constraint row hrow assignment).mp
        (by simpa only [fixedAffineSupportProjectedRowProgram_run]
          using hphysical)
  · intro hall printed hprinted
    obtain ⟨item, hitem, hitemRow⟩ :=
      List.mem_flatMap.mp hprinted
    rw [code.constraints_eq_ofFn_constraintAt] at hitem
    obtain ⟨constraint, rfl⟩ := List.mem_ofFn.mp hitem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hitemRow
    have hlookup :
        (tables.supportRowTable P language).getD
          (code.constraintAt constraint).label [] =
        tables.supportRows (code.labelAt hwell constraint) := by
      simpa only [fixedAffineSupportRowsLookupProgram_run,
        RawInstance.labelAt] using
        fixedAffineSupportRowsLookupProgram_valid P language tables
          (code.labelAt hwell constraint)
    have hrow' :
        row ∈ tables.supportRows (code.labelAt hwell constraint) := by
      simpa only [hlookup] using hrow
    exact (fixedAffineSupportConstraintRow_satisfied_iff
      P language tables code hwell constraint row hrow' assignment).mpr
        (hall constraint row hrow')

end SymPlGH.Bridge
