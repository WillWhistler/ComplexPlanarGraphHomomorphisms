module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafLeftIncidence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourcePortAlignment

/-!
# Pointwise scope alignment for repeated fourth-root unary leaves

The new CSP scope values and the new physical leaf edge IDs have
identical order. Each new edge points back to the old source scope
occurrence at its attachment site. This is the input for the physical
rotation-validity scan.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

private theorem cai_fu_cor76_replicate_alignment
    {A B : Type*} {R : A → B → Prop}
    (a : A) (b : B) (h : R a b) (count : ℕ) :
    List.Forall₂ R (List.replicate count a)
      (List.replicate count b) := by
  induction count with
  | zero => exact .nil
  | succ count ih => exact .cons h ih

private theorem cai_fu_cor76_flat_replicate_singleton
    {A : Type*} (a : A) (count : ℕ) :
    (List.replicate count [a]).flatten =
      List.replicate count a := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [List.replicate_succ, ih]

private theorem caiFuCor76PowerRow_scopeAlignment
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (source : RawInstance) (base : RawCode)
    (row : RawConstraint) (right : Row base.edgeCount)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      source.variableCount)
    (halign : List.Forall₂
      (fun value edge : ℕ =>
        source.scopeOccurrenceRow[edge]? = some value)
      row.scope (right.ports.map Fin.val)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin base.edgeCount) =>
        source.scopeOccurrenceRow[edge.val]? = some value)
      ((caiFuCor76PowerExtraRows row).flatMap RawConstraint.scope)
      ((right.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76PowerCountOfLabel row.label - 1) edge) := by
  by_cases hzero : row.label = 0
  · simp [caiFuCor76PowerExtraRows,
      hzero, caiFuCor76PowerCountOfLabel]
  · have hscope := caiFuCor76PowerUnaryRow_scopeLength
      table ω source.variableCount row hrow hzero
    have hright : right.ports.length = 1 := by
      have hlength := halign.length_eq
      simpa using hlength.symm.trans hscope
    obtain ⟨site, hsite⟩ := List.length_eq_one_iff.mp hscope
    obtain ⟨edge, hedge⟩ := List.length_eq_one_iff.mp hright
    cases row with
    | mk label scope =>
      cases right with
      | mk geometryLabel ports =>
        dsimp at hsite hedge
        subst scope
        subst ports
        have hvalue : source.scopeOccurrenceRow[edge.val]? =
            some site := by
          cases halign with
          | cons hfirst _ => exact hfirst
        let count := caiFuCor76PowerCountOfLabel label - 1
        have hrep := cai_fu_cor76_replicate_alignment
          (R := fun (value : ℕ) (edge : Fin base.edgeCount) =>
            source.scopeOccurrenceRow[edge.val]? = some value)
          site edge hvalue count
        simpa [caiFuCor76PowerExtraRows,
          List.flatMap_def, List.map_replicate,
          cai_fu_cor76_flat_replicate_singleton] using hrep

private theorem caiFuCor76PowerRows_scopeAlignment
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (source : RawInstance) (base : RawCode)
    (items : List RawConstraint) (right : List (Row base.edgeCount))
    (hwell : ∀ row ∈ items,
      row.WellFormed
        (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
        source.variableCount)
    (halign : List.Forall₂
      (List.Forall₂
        (fun value edge : ℕ =>
          source.scopeOccurrenceRow[edge]? = some value))
      (items.map RawConstraint.scope)
      (right.map fun row => row.ports.map Fin.val)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin base.edgeCount) =>
        source.scopeOccurrenceRow[edge.val]? = some value)
      ((items.flatMap caiFuCor76PowerExtraRows).flatMap
        RawConstraint.scope)
      ((items.zip right).flatMap fun pair =>
        (pair.2.ports.take 1).flatMap fun edge =>
          List.replicate
            (caiFuCor76PowerCountOfLabel pair.1.label - 1) edge) := by
  induction items generalizing right with
  | nil =>
      simp
  | cons item rest ih =>
      cases right with
      | nil => cases halign
      | cons head tail =>
          cases halign with
          | cons hhead htail =>
              have hitem := hwell item (by simp)
              have hrest : ∀ row ∈ rest,
                  row.WellFormed
                    (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
                    source.variableCount := by
                intro row hmem
                exact hwell row (by simp [hmem])
              have hfirst := caiFuCor76PowerRow_scopeAlignment
                table ω source base item head hitem hhead
              have hremaining := ih tail hrest htail
              simpa [List.flatMap_cons, List.flatMap_append,
                List.zip_cons_cons] using
                List.rel_append hfirst hremaining

/-- The source-paid leaf-site list is paired pointwise with the
additional CSP scope occurrences. -/
theorem caiFuCor76OneUnaryLeafSites_scopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin input.val.2.edgeCount) =>
        input.val.1.scopeOccurrenceRow[edge.val]? = some value)
      ((input.val.1.constraints.flatMap caiFuCor76PowerExtraRows).flatMap
        RawConstraint.scope)
      (caiFuCor76OneUnaryLeafSites input.val.1 input.val.2) := by
  exact caiFuCor76PowerRows_scopeAlignment
    table ω input.val.1 input.val.2 input.val.1.constraints
    input.val.2.right
    input.property.wellFormed.constraintWellFormed
    (input.source_port_scope_alignment P
      (caiFuCor76TargetLanguage table ω))

/-- The output occurrence word is the original occurrence word followed
by exactly the appended unary leaf scopes. -/
theorem caiFuCor76OneUnaryRawRewrite_scopeOccurrenceRow
    (code : RawInstance) :
    (caiFuCor76OneUnaryRawRewrite code).scopeOccurrenceRow =
      code.scopeOccurrenceRow ++
        (code.constraints.flatMap caiFuCor76PowerExtraRows).flatMap
          RawConstraint.scope := by
  simp only [RawInstance.scopeOccurrenceRow,
    caiFuCor76OneUnaryRawRewrite, List.flatMap_append,
    List.flatMap_map]
  simp [caiFuCor76PowerOldRow]

/-- Source scope alignment gives exactly one appended numeric scope
entry for every requested physical leaf edge. -/
theorem caiFuCor76OneUnaryRawRewrite_scopeCount_source
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (caiFuCor76OneUnaryRawRewrite input.val.1).scopeOccurrenceRow.length =
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).edgeCount := by
  rw [caiFuCor76OneUnaryRawRewrite_scopeOccurrenceRow,
    List.length_append]
  have halign := caiFuCor76OneUnaryLeafSites_scopeAlignment
    P table ω input
  have hextra := halign.length_eq
  have hbase := input.scopeEntryCount_eq_edgeCount P
    (caiFuCor76TargetLanguage table ω)
  have hsize : input.val.1.scopeOccurrenceRow.length =
      input.val.2.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using hbase
  change input.val.1.scopeOccurrenceRow.length +
      (input.val.1.constraints.flatMap caiFuCor76PowerExtraRows |>.flatMap
        RawConstraint.scope).length =
    input.val.2.edgeCount +
      (caiFuCor76OneUnaryLeafSites input.val.1 input.val.2).length
  omega

/-- The new CSP scope entry at physical edge `E+i` equals the scope
entry at the old edge site recorded for leaf `i`. -/
theorem caiFuCor76OneUnaryLeaf_newScopeAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω))
    (index : Fin
      (caiFuCor76OneUnaryLeafSites input.val.1 input.val.2).length) :
    ((caiFuCor76OneUnaryRawRewrite input.val.1).scopeOccurrenceRow)[input.val.2.edgeCount + index.val]? =
      input.val.1.scopeOccurrenceRow[(caiFuCor76OneUnaryLeafSites
        input.val.1 input.val.2)[index.val].val]? := by
  let source := input.val.1
  let base := input.val.2
  let extra := (source.constraints.flatMap
    caiFuCor76PowerExtraRows).flatMap RawConstraint.scope
  let sites := caiFuCor76OneUnaryLeafSites source base
  have halign := caiFuCor76OneUnaryLeafSites_scopeAlignment
    P table ω input
  have hlength : extra.length = sites.length := halign.length_eq
  have hbase : source.scopeOccurrenceRow.length = base.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      input.scopeEntryCount_eq_edgeCount P
        (caiFuCor76TargetLanguage table ω)
  have hextraBound : index.val < extra.length := by
    rw [hlength]
    exact index.isLt
  have hget := halign.get hextraBound index.isLt
  rw [caiFuCor76OneUnaryRawRewrite_scopeOccurrenceRow]
  have hge : source.scopeOccurrenceRow.length ≤
      base.edgeCount + index.val := by
    rw [hbase]
    omega
  rw [List.getElem?_append_right hge]
  simp only [hbase, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hextraBound]
  exact hget.symm

end SymPlGH.Bridge
