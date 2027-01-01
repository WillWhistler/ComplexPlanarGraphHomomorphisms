module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroGlobalProgram

/-!
# Exact zero-variable weighted-CSP semantics

A well-formed zero-variable code has one assignment and only nullary
constraint occurrences. The fixed-field lookup/product machine returns
its exact partition function, even when the domain is empty or the
constraint list is empty.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

/-- The zero global value program computes the partition function of an instance with no variables. -/
theorem publicCSPZeroGlobalValueProgram_correct
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : RawInstance)
    (hzero : code.variableCount = 0)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (publicCSPZeroGlobalValueProgram P L).run code =
      (code.denoteWeighted L hwell).partitionFunction := by
  have hfactor (index : Fin code.constraints.length)
      (assignment : Fin code.variableCount → Domain d) :
      (publicCSPNullaryValueProgram P L).run
          (code.constraintAt index).label =
        (code.denoteWeighted L hwell).signature index
          ((code.denoteWeighted L hwell).localAssignment
            assignment index) := by
    let item := code.constraintAt index
    have hitem := code.constraint_at_well_formed hwell index
    have hkey : item.label < L.signatureCount := hitem.label_lt
    have hscope : item.scope = [] := by
      apply RawConstraint.scope_nil_of_zeroGlobal item
      simpa only [hzero] using hitem.variables_lt
    have harity : L.arity ⟨item.label, hkey⟩ = 0 := by
      calc
        L.arity ⟨item.label, hkey⟩ = item.scope.length := by
          simpa [item] using hitem.scopeLength.symm
        _ = 0 := by simp [hscope]
    rw [publicCSPNullaryValueProgram_run_valid P L _ hkey]
    simp only [publicCSPNullaryValueAt, dite_eq_left hkey, dite_eq_left harity]
    change L.signature ⟨item.label, hkey⟩
        (fun port => Fin.elim0 (Fin.cast harity port)) =
      L.signature ⟨item.label, hkey⟩
        (fun port => assignment (code.variableAt hwell index port))
    congr 1
    funext port
    exact Fin.elim0 (Fin.cast harity port)
  haveI : Unique (Fin code.variableCount → Domain d) := by
    haveI : IsEmpty (Fin code.variableCount) := by
      rw [hzero]
      infer_instance
    infer_instance
  rw [publicCSPZeroGlobalValueProgram_run]
  change (code.constraints.map fun item =>
      (publicCSPNullaryValueProgram P L).run item.label).prod =
    ∑ assignment : Fin code.variableCount → Domain d,
      ∏ index : Fin code.constraints.length,
        (code.denoteWeighted L hwell).signature index
          ((code.denoteWeighted L hwell).localAssignment
            assignment index)
  rw [Fintype.sum_unique]
  simp_rw [← hfactor]
  rw [← List.prod_ofFn]
  have hlist := congrArg
    (List.map fun item : RawConstraint =>
      (publicCSPNullaryValueProgram P L).run item.label)
    code.constraints_eq_ofFn_constraintAt
  rw [List.map_ofFn] at hlist
  exact congrArg List.prod hlist

end SymPlGH.Bridge
