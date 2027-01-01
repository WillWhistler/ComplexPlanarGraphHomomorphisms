module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyNumericDegreeProgram
public import SymPlGH.Encoding.FiniteSigmaEnumeration
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyTensor

/-!
# Numeric copy degrees agree with semantic occurrence fibres

The physical source count retains repeated scope positions. The
comparison uses the row-major enumeration of every constraint port
and its validated variable selector.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Encoding
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram.OrderedGadget

private theorem filteredSigmaPortList_length
    {n : ℕ} (arity : Fin n → ℕ)
    (predicate : (Σ row : Fin n, Fin (arity row)) → Prop)
    [DecidablePred predicate] :
    ((sigmaPortList n arity).filter
      fun position => decide (predicate position)).length =
      Fintype.card {position // predicate position} := by
  let positions := sigmaPortList n arity
  have hnodup := sigmaPortList_nodup n arity
  have hcomplete : positions.toFinset = Finset.univ := by
    ext position
    simp [positions, mem_sigmaPortList]
  calc
    (positions.filter fun position => decide (predicate position)).length =
        ((positions.filter
          fun position => decide (predicate position)).toFinset).card := by
      exact (List.toFinset_card_of_nodup
        (hnodup.filter _)).symm
    _ = (Finset.univ.filter predicate).card := by
      rw [List.toFinset_filter, hcomplete]
      simp
    _ = Fintype.card {position // predicate position} := by
      simp [Fintype.card_subtype]

/-- The flattened physical scopes are the validated variable indices
at every ordered constraint port. -/
private theorem numericScopeRow_eq_sigmaMap
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    code.scopeOccurrenceRow =
      (sigmaPortList code.constraints.length
        (fun index => language.arity (code.labelAt hwell index))).map
        (fun position =>
          (code.variableAt hwell position.1 position.2).val) := by
  rw [map_sigmaPortList_eq_flatten]
  unfold RawInstance.scopeOccurrenceRow
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  simp only [List.flatMap_def, List.map_ofFn]
  congr 1
  refine congrArg
    (fun f : Fin code.constraints.length → List ℕ => List.ofFn f) ?_
  funext index
  exact code.constraintAt_scope_eq_ofFn_variableAt hwell index

private theorem length_filter_map
    {α β : Type} (f : α → β) (predicate : β → Bool)
    (values : List α) :
    ((values.map f).filter predicate).length =
      (values.filter fun value => predicate (f value)).length := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases predicate (f value) <;> simp [ih]

/-- At a validated numeric CSP variable, counting physical scope
entries equals the semantic occurrence-fibre cardinality. -/
theorem numericOccurrenceDegree_eq_booleanCopyDegree
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (v : Fin code.variableCount) :
    (code.scopeOccurrenceRow.filter fun entry => entry = v.val).length =
      booleanCopyDegree (code.denoteWeighted language hwell) v := by
  rw [numericScopeRow_eq_sigmaMap language code hwell]
  rw [length_filter_map]
  have hpred :
      (fun position : Σ index : Fin code.constraints.length,
          Fin (language.arity (code.labelAt hwell index)) =>
        decide ((code.variableAt hwell position.1 position.2).val = v.val)) =
      (fun position =>
        decide (code.variableAt hwell position.1 position.2 = v)) := by
    funext position
    congr 1
    exact propext Fin.ext_iff.symm
  rw [hpred]
  rw [filteredSigmaPortList_length]
  rfl

/-- The source-paid degree-list machine emits precisely the native
Boolean copy degrees for every validated source variable. -/
theorem rawInstanceCopyDegreesProgram_run_semantic
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    rawInstanceCopyDegreesProgram.run code =
      List.ofFn fun v : Fin code.variableCount =>
        booleanCopyDegree (code.denoteWeighted language hwell) v := by
  rw [rawInstanceCopyDegreesProgram_run]
  rw [List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext value
  exact numericOccurrenceDegree_eq_booleanCopyDegree
    language code hwell ⟨value, by omega⟩

end SymPlGH.Bridge
