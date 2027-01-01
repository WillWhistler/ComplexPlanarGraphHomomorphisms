module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedSourceCodeProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourcePortAlignment

/-!
# Scope alignment for selectively appended unary leaves

The physical selected edges and appended numeric unary scopes have
the same occurrence order. The source incidence certificate then
identifies every new leaf's variable with its old attachment edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem caiFuMixedSelectedRows_scopeAlignment
    (source : RawInstance) (base : RawCode)
    (items : List RawConstraint) (right : List (Row base.edgeCount))
    (exceptionalLabel : ℕ)
    (halign : List.Forall₂
      (List.Forall₂
        (fun value edge : ℕ =>
          source.scopeOccurrenceRow[edge]? = some value))
      (items.map RawConstraint.scope)
      (right.map fun row => row.ports.map Fin.val)) :
    List.Forall₂
      (fun value edge : ℕ =>
        source.scopeOccurrenceRow[edge]? = some value)
      ((items.filter fun item => item.label = exceptionalLabel).flatMap
        RawConstraint.scope)
      (((items.zip right).flatMap fun pair =>
        if pair.1.label = exceptionalLabel then
          pair.2.ports else []).map Fin.val) := by
  induction items generalizing right with
  | nil => simp
  | cons item rest ih =>
      cases right with
      | nil => cases halign
      | cons head tail =>
          cases halign with
          | cons hhead htail =>
              have hremaining := ih tail htail
              by_cases h : item.label = exceptionalLabel
              · simpa [h, List.zip_cons_cons,
                  List.flatMap_cons, List.map_append] using
                    List.rel_append hhead hremaining
              · simpa [h, List.zip_cons_cons,
                  List.flatMap_cons, List.map_append] using hremaining

/-- The selected edge list is pointwise aligned with appended unary
scope values, even when two ports name the same source variable. -/
theorem caiFuMixedSelectedLeafSites_scopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    List.Forall₂
      (fun value edge : ℕ =>
        input.val.1.scopeOccurrenceRow[edge]? = some value)
      ((input.val.1.constraints.filter fun item =>
        item.label = P.palette.right.length).flatMap
          RawConstraint.scope)
      ((caiFuMixedSelectedLeafSites input.val.1 input.val.2
        P.palette.right.length).map Fin.val) := by
  exact caiFuMixedSelectedRows_scopeAlignment
    input.val.1 input.val.2 input.val.1.constraints
    input.val.2.right P.palette.right.length
    (input.source_port_scope_alignment P
      (caiFuCor76MixedLanguage P table))

/-- The new numeric scope at edge `E+i` is exactly the source scope
at the old selected edge `sites[i]`. -/
theorem caiFuMixedSelectedLeaf_newScopeAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ)
    (index : Fin (caiFuMixedSelectedLeafSites input.val.1 input.val.2
      P.palette.right.length).length) :
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1).scopeOccurrenceRow[
        input.val.2.edgeCount + index.val]? =
      input.val.1.scopeOccurrenceRow[
        (caiFuMixedSelectedLeafSites input.val.1 input.val.2
          P.palette.right.length)[index.val].val]? := by
  let source := input.val.1
  let base := input.val.2
  let extra := ((source.constraints.filter fun item =>
    item.label = P.palette.right.length).flatMap
      RawConstraint.scope)
  let sites := caiFuMixedSelectedLeafSites source base
    P.palette.right.length
  have halign := caiFuMixedSelectedLeafSites_scopeAlignment
    P table input
  have hlength : extra.length = sites.length := by
    simpa [extra, sites] using halign.length_eq
  have hbase : source.scopeOccurrenceRow.length = base.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      input.scopeEntryCount_eq_edgeCount P
        (caiFuCor76MixedLanguage P table)
  have hextraBound : index.val < extra.length := by
    rw [hlength]
    exact index.isLt
  have hget := halign.get hextraBound
    (by simp)
  rw [caiFuMixedSelectedRawRewrite_scopeOccurrenceRow
    P.palette.right.length replacementLabel unaryLabels source
    (fun item hmem hlabel =>
      caiFuMixedSelected_sourceExceptionalArity
        P table input item hmem hlabel)]
  have hge : source.scopeOccurrenceRow.length ≤
      base.edgeCount + index.val := by
    rw [hbase]
    omega
  rw [List.getElem?_append_right hge]
  simp only [hbase, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hextraBound]
  simpa [extra, sites, List.get_eq_getElem] using hget.symm

end SymPlGH.Bridge
