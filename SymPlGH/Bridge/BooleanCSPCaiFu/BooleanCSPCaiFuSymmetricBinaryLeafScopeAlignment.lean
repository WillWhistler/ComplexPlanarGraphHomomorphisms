module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafGeometry
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourcePortAlignment

/-!
# Scope alignment for a selected unary-leaf pass

The selected physical edge list is pointwise paired with the numeric
scope entries of the selected constraints. This identifies the variable
carried by each new leaf with its old attachment edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem caiFuBinarySelectedRows_scopeAlignment
    (source : RawInstance) (base : RawCode)
    (items : List RawConstraint) (right : List (Row base.edgeCount))
    (selectedLabel : ℕ)
    (halign : List.Forall₂
      (List.Forall₂
        (fun value edge : ℕ =>
          source.scopeOccurrenceRow[edge]? = some value))
      (items.map RawConstraint.scope)
      (right.map fun row => row.ports.map Fin.val)) :
    List.Forall₂
      (fun value edge : ℕ =>
        source.scopeOccurrenceRow[edge]? = some value)
      ((items.filter fun item => item.label = selectedLabel).flatMap
        RawConstraint.scope)
      (((items.zip right).flatMap fun pair =>
        if pair.1.label = selectedLabel then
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
              by_cases h : item.label = selectedLabel
              · simpa [h, List.zip_cons_cons,
                  List.flatMap_cons, List.map_append] using
                    List.rel_append hhead hremaining
              · simpa [h, List.zip_cons_cons,
                  List.flatMap_cons, List.map_append] using hremaining

/-- Physical selected sites and numeric appended scope values agree
pointwise for an arbitrary full-incidence planar source. -/
theorem caiFuBinarySelectedLeafSites_scopeAlignment
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    List.Forall₂
      (fun value edge : ℕ =>
        input.val.1.scopeOccurrenceRow[edge]? = some value)
      ((input.val.1.constraints.filter fun item =>
        item.label = selectedLabel).flatMap RawConstraint.scope)
      ((caiFuMixedSelectedLeafSites input.val.1 input.val.2
        selectedLabel).map Fin.val) := by
  exact caiFuBinarySelectedRows_scopeAlignment
    input.val.1 input.val.2 input.val.1.constraints
    input.val.2.right selectedLabel
    (input.source_port_scope_alignment P language)

/-- The new numeric scope at physical edge `E+i` is the variable at
the old selected attachment edge `sites[i]`. -/
theorem caiFuBinarySelectedLeaf_newScopeAt
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel newLabel : ℕ)
    (index : Fin (caiFuMixedSelectedLeafSites input.val.1 input.val.2
      selectedLabel).length) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).scopeOccurrenceRow[
        input.val.2.edgeCount + index.val]? =
      input.val.1.scopeOccurrenceRow[
        (caiFuMixedSelectedLeafSites input.val.1 input.val.2
          selectedLabel)[index.val].val]? := by
  let source := input.val.1
  let base := input.val.2
  let extra := ((source.constraints.filter fun item =>
    item.label = selectedLabel).flatMap RawConstraint.scope)
  let sites := caiFuMixedSelectedLeafSites source base selectedLabel
  have halign := caiFuBinarySelectedLeafSites_scopeAlignment
    P language input selectedLabel
  have hlength : extra.length = sites.length := by
    simpa [extra, sites] using halign.length_eq
  have hbase : source.scopeOccurrenceRow.length = base.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      input.scopeEntryCount_eq_edgeCount P language
  have hextraBound : index.val < extra.length := by
    rw [hlength]
    exact index.isLt
  have hget := halign.get hextraBound (by simp)
  rw [caiFuBinarySelectedUnaryRawStep_scopeOccurrenceRow]
  have hge : source.scopeOccurrenceRow.length ≤
      base.edgeCount + index.val := by
    rw [hbase]
    omega
  rw [List.getElem?_append_right hge]
  simp only [hbase, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hextraBound]
  simpa [extra, sites, List.get_eq_getElem] using hget.symm

end SymPlGH.Bridge
