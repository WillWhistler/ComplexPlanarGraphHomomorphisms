module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerShadowGeometry
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafScopeAlignment

/-!
# Scope alignment for mixed virtual fourth-root leaves

Each extra numeric unary scope entry and its physical new edge have
the same source row and occurrence order. The new scope value is the
old variable at the selected attachment edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem mixed_replicate_alignment
    {A B : Type*} {R : A → B → Prop}
    (a : A) (b : B) (h : R a b) (count : ℕ) :
    List.Forall₂ R (List.replicate count a)
      (List.replicate count b) := by
  induction count with
  | zero => exact .nil
  | succ count ih => exact .cons h ih

private theorem mixed_flat_replicate_singleton
    {A : Type*} (a : A) (count : ℕ) :
    (List.replicate count [a]).flatten =
      List.replicate count a := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, ih]

private theorem caiFuCor76MixedPowerRow_scopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (source : RawInstance) (base : RawCode)
    (row : RawConstraint) (right : Row base.edgeCount)
    (hrow : row.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily source.variableCount)
    (halign : List.Forall₂
      (fun value edge : ℕ =>
        source.scopeOccurrenceRow[edge]? = some value)
      row.scope (right.ports.map Fin.val)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin base.edgeCount) =>
        source.scopeOccurrenceRow[edge.val]? = some value)
      ((caiFuCor76MixedPowerExtraRows
        P.palette.right.length namedUnaryLabel row).flatMap RawConstraint.scope)
      ((right.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76MixedPowerCount P.palette.right.length
            row.label - 1) edge) := by
  by_cases hgt : P.palette.right.length < row.label
  · have hscope := caiFuCor76MixedVirtual_arity_one_of_gt
      P table ω ⟨row.label, hrow.label_lt⟩ hgt
    have hone : row.scope.length = 1 :=
      hrow.scopeLength.trans hscope
    have hright : right.ports.length = 1 := by
      have hlength := halign.length_eq
      simpa using hlength.symm.trans hone
    obtain ⟨site, hsite⟩ := List.length_eq_one_iff.mp hone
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
        let count :=
          caiFuCor76MixedPowerCount P.palette.right.length label - 1
        have hrep := mixed_replicate_alignment
          (R := fun (value : ℕ) (edge : Fin base.edgeCount) =>
            source.scopeOccurrenceRow[edge.val]? = some value)
          site edge hvalue count
        simpa [caiFuCor76MixedPowerExtraRows,
          List.flatMap_def, List.map_replicate,
          mixed_flat_replicate_singleton] using hrep
  · have hle := Nat.not_lt.mp hgt
    simp [caiFuCor76MixedPowerExtraRows,
      caiFuCor76MixedPowerCount_original
        P.palette.right.length row.label hle]

private theorem caiFuCor76MixedPowerRows_scopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (source : RawInstance) (base : RawCode)
    (items : List RawConstraint) (right : List (Row base.edgeCount))
    (hwell : ∀ row ∈ items,
      row.WellFormed
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right
          ).toIndexedArityFamily source.variableCount)
    (halign : List.Forall₂
      (List.Forall₂
        (fun value edge : ℕ =>
          source.scopeOccurrenceRow[edge]? = some value))
      (items.map RawConstraint.scope)
      (right.map fun row => row.ports.map Fin.val)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin base.edgeCount) =>
        source.scopeOccurrenceRow[edge.val]? = some value)
      ((items.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel)).flatMap RawConstraint.scope)
      ((items.zip right).flatMap fun pair =>
        (pair.2.ports.take 1).flatMap fun edge =>
          List.replicate
            (caiFuCor76MixedPowerCount P.palette.right.length
              pair.1.label - 1) edge) := by
  induction items generalizing right with
  | nil => simp
  | cons item rest ih =>
      cases right with
      | nil => cases halign
      | cons head tail =>
          cases halign with
          | cons hhead htail =>
              have hitem := hwell item (by simp)
              have hrest : ∀ row ∈ rest,
                  row.WellFormed
                    (languageOfList
                      (caiFuCor76MixedVirtualPresentation P table ω
                        ).palette.right).toIndexedArityFamily
                    source.variableCount := by
                intro row hmem
                exact hwell row (by simp [hmem])
              have hfirst := caiFuCor76MixedPowerRow_scopeAlignment
                P table ω namedUnaryLabel source base item head hitem hhead
              have hremaining := ih tail hrest htail
              simpa [List.flatMap_cons, List.flatMap_append,
                List.zip_cons_cons] using
                List.rel_append hfirst hremaining

/-- Source-paid extra scope entries and physical leaf sites are
pointwise paired with the same original source variable. -/
theorem caiFuCor76MixedPowerLeafSites_scopeAlignment
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    List.Forall₂
      (fun (value : ℕ) (edge : Fin input.val.2.edgeCount) =>
        input.val.1.scopeOccurrenceRow[edge.val]? = some value)
      ((input.val.1.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel)).flatMap RawConstraint.scope)
      (caiFuCor76MixedPowerLeafSites P.palette.right.length
        input.val.1 input.val.2) := by
  exact caiFuCor76MixedPowerRows_scopeAlignment
    P table ω namedUnaryLabel input.val.1 input.val.2 input.val.1.constraints
    input.val.2.right
    input.property.wellFormed.constraintWellFormed
    (input.source_port_scope_alignment P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right))

/-- The mixed numeric scope word is the unchanged original scope word
followed by the extra copied unary scopes. -/
theorem caiFuCor76MixedVirtualPowerRewrite_scopeOccurrenceRow
    (baseCount namedUnaryLabel : ℕ) (code : RawInstance) :
    (caiFuCor76MixedVirtualPowerRewrite
      baseCount namedUnaryLabel code).scopeOccurrenceRow =
      code.scopeOccurrenceRow ++
        (code.constraints.flatMap
          (caiFuCor76MixedPowerExtraRows
            baseCount namedUnaryLabel)).flatMap RawConstraint.scope := by
  simp only [RawInstance.scopeOccurrenceRow,
    caiFuCor76MixedVirtualPowerRewrite, List.flatMap_append,
    List.flatMap_map]
  apply congrArg (fun rows => rows ++ _)
  apply List.flatMap_congr
  intro row _
  exact congrArg id (caiFuCor76MixedPowerOldRow_scope
    baseCount namedUnaryLabel row)

/-- The new numeric scope-entry count equals the exact enlarged
physical edge count. -/
theorem caiFuCor76MixedVirtualPowerRewrite_scopeCount_source
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length namedUnaryLabel
      input.val.1).scopeOccurrenceRow.length =
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).edgeCount := by
  rw [caiFuCor76MixedVirtualPowerRewrite_scopeOccurrenceRow,
    List.length_append]
  have halign := caiFuCor76MixedPowerLeafSites_scopeAlignment
    P table ω namedUnaryLabel input
  have hextra := halign.length_eq
  have hbase := input.scopeEntryCount_eq_edgeCount P
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right)
  have hsize : input.val.1.scopeOccurrenceRow.length =
      input.val.2.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using hbase
  change input.val.1.scopeOccurrenceRow.length +
      (input.val.1.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel) |>.flatMap
        RawConstraint.scope).length =
    input.val.2.edgeCount +
      (caiFuCor76MixedPowerLeafSites P.palette.right.length
        input.val.1 input.val.2).length
  omega

/-- At edge `E+i`, the new unary scope names the old source variable
at the `i`-th physical leaf attachment site. -/
theorem caiFuCor76MixedPowerLeaf_newScopeAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
    (index : Fin
      (caiFuCor76MixedPowerLeafSites P.palette.right.length
        input.val.1 input.val.2).length) :
    ((caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length namedUnaryLabel
      input.val.1).scopeOccurrenceRow)[input.val.2.edgeCount +
        index.val]? =
      input.val.1.scopeOccurrenceRow[
        (caiFuCor76MixedPowerLeafSites P.palette.right.length
          input.val.1 input.val.2)[index.val].val]? := by
  let source := input.val.1
  let base := input.val.2
  let extra := (source.constraints.flatMap
    (caiFuCor76MixedPowerExtraRows
      P.palette.right.length namedUnaryLabel)).flatMap
        RawConstraint.scope
  let sites := caiFuCor76MixedPowerLeafSites
    P.palette.right.length source base
  have halign := caiFuCor76MixedPowerLeafSites_scopeAlignment
    P table ω namedUnaryLabel input
  have hlength : extra.length = sites.length := halign.length_eq
  have hbase : source.scopeOccurrenceRow.length = base.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      input.scopeEntryCount_eq_edgeCount P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right)
  have hextraBound : index.val < extra.length := by
    rw [hlength]
    exact index.isLt
  have hget := halign.get hextraBound index.isLt
  rw [caiFuCor76MixedVirtualPowerRewrite_scopeOccurrenceRow]
  have hge : source.scopeOccurrenceRow.length ≤
      base.edgeCount + index.val := by
    rw [hbase]
    omega
  rw [List.getElem?_append_right hge]
  simp only [hbase, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hextraBound]
  exact hget.symm

end SymPlGH.Bridge
