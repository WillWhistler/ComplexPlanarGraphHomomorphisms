module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint

/-!
# Ordered source scope and right-port alignment

The physical right rows enumerate CSP scope occurrences in order. The
alignment is rowwise as well as flat, so a common row filter can retain
the matching scope and port subsequences together.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Splitting two related flat words at identical frame lengths keeps
their element relation at every corresponding frame. -/
theorem forall₂_splitLengths
    {α β : Type*} {R : α → β → Prop}
    (lengths : List ℕ) {first : List α} {second : List β}
    (h : List.Forall₂ R first second) :
    List.Forall₂ (List.Forall₂ R)
      (lengths.splitLengths first)
      (lengths.splitLengths second) := by
  induction lengths generalizing first second with
  | nil => exact List.Forall₂.nil
  | cons count counts ih =>
      simp only [List.splitLengths_cons]
      exact List.Forall₂.cons
        (List.forall₂_take count h)
        (ih (List.forall₂_drop count h))

private theorem splitLengths_flatten_rows
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- At every source constraint and port, the right-shore edge ID names
that exact entry of the source's flat scope occurrence word. -/
theorem FixedLanguageRawPlanarIncidenceSource.source_port_scope_alignment
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    let source := input.val.1
    List.Forall₂
      (List.Forall₂ (fun value edge =>
        source.scopeOccurrenceRow[edge]? = some value))
      (source.constraints.map RawConstraint.scope)
      (input.val.2.right.map
        (fun row => row.ports.map Fin.val)) := by
  intro source
  let scopes := source.constraints.map RawConstraint.scope
  let lengths := scopes.map List.length
  have hflat : List.Forall₂
      (fun value edge =>
        source.scopeOccurrenceRow[edge]? = some value)
      source.scopeOccurrenceRow
      (List.range source.scopeOccurrenceRow.length) := by
    apply List.forall₂_of_length_eq_of_get
    · simp
    · intro i hi hj
      simp only [List.get_eq_getElem, List.getElem_range]
      exact List.getElem?_eq_getElem hi
  have hsplit := forall₂_splitLengths lengths hflat
  have hscopes : lengths.splitLengths
      source.scopeOccurrenceRow = scopes := by
    simpa only [lengths, scopes, RawInstance.scopeOccurrenceRow,
      List.flatMap_def] using splitLengths_flatten_rows scopes
  have hright : lengths.splitLengths
      (List.range source.scopeOccurrenceRow.length) =
        input.val.2.right.map
          (fun row => row.ports.map Fin.val) := by
    rw [input.rightRows_scopeIDs P language]
    simp [lengths, scopes, RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount, List.map_map,
      Function.comp_def]
    rfl
  rw [hscopes, hright] at hsplit
  exact hsplit

end SymPlGH.Bridge
