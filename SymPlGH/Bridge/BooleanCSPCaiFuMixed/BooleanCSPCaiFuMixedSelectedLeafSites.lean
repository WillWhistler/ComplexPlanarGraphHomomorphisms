module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSelectedLeafSchedule
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawChecked

/-!
# Physical leaf sites of exceptional mixed rows

The numeric row label selects the exceptional constraint, while its
paired right incidence row supplies the ordered old edge IDs. The
ordinary rows contribute no leaf sites. This selection keeps each
exceptional row's physical port order, including repeated CSP
variables, whose occurrence edges are still distinct.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The original edge IDs at the exceptional mixed constraints. -/
def caiFuMixedSelectedLeafSites
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) : List (Fin base.edgeCount) :=
  (code.constraints.zip base.right).flatMap fun pair =>
    if pair.1.label = exceptionalLabel then pair.2.ports else []

private theorem caiFuMixedSelectedLeafSites_sublist_aux {n : ℕ}
    (items : List RawConstraint) (right : List (Row n))
    (exceptionalLabel : ℕ) :
    List.Sublist
      ((items.zip right).flatMap fun pair =>
        if pair.1.label = exceptionalLabel then pair.2.ports else [])
      (right.flatMap Row.ports) := by
  induction items generalizing right with
  | nil => simp
  | cons item tail ih =>
      cases right with
      | nil => simp
      | cons row rest =>
          simp only [List.zip_cons_cons, List.flatMap_cons]
          by_cases h : item.label = exceptionalLabel
          · simp only [ite_eq_left h]
            exact (List.Sublist.refl row.ports).append (ih rest)
          · simp only [ite_eq_right h, List.nil_append]
            exact (List.nil_sublist row.ports).append (ih rest)

/-- Selected occurrence edges are an ordered sublist of all physical
right-shore edges, independently of any numeric well-formedness. -/
theorem caiFuMixedSelectedLeafSites_sublist
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    List.Sublist (caiFuMixedSelectedLeafSites code base exceptionalLabel)
      (sidePorts base.right) := by
  exact caiFuMixedSelectedLeafSites_sublist_aux
    code.constraints base.right exceptionalLabel

/-- Complete physical right incidence implies every selected leaf
site is distinct, even if the exceptional CSP scopes repeat a
variable. -/
theorem caiFuMixedSelectedLeafSites_nodup
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    (caiFuMixedSelectedLeafSites code base exceptionalLabel).Nodup := by
  have hall : (sidePorts base.right).Nodup :=
    List.nodup_iff_count_le_one.mpr (fun edge => by
      rw [hright edge])
  exact hall.sublist
    (caiFuMixedSelectedLeafSites_sublist code base exceptionalLabel)

private theorem caiFuMixedSelectedLeafSites_length_aux {n : ℕ}
    (items : List RawConstraint) (right : List (Row n))
    (exceptionalLabel : ℕ)
    (harities : right.map (fun row => row.ports.length) =
      items.map (fun row => row.scope.length)) :
    ((items.zip right).flatMap fun pair =>
      if pair.1.label = exceptionalLabel then pair.2.ports else []).length =
    ((items.filter fun row => row.label = exceptionalLabel).flatMap
      RawConstraint.scope).length := by
  induction items generalizing right with
  | nil => simp
  | cons item tail ih =>
      cases right with
      | nil => simp at harities
      | cons row rest =>
          have hhead : row.ports.length = item.scope.length :=
            (List.cons.inj harities).1
          have htail : rest.map (fun row => row.ports.length) =
              tail.map (fun row => row.scope.length) :=
            (List.cons.inj harities).2
          simp only [List.zip_cons_cons, List.flatMap_cons,
            List.filter_cons]
          by_cases h : item.label = exceptionalLabel
          · simp [h, hhead, ih rest htail]
          · simpa [h] using ih rest htail

/-- On an encoded mixed source, the number of selected old edges is
the exact number of exceptional scope occurrences in the checked
one-table source. This includes nullary ordinary rows and repeated
variables within an exceptional scope. -/
theorem caiFuMixedSelectedLeafSites_sourceLength
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedLeafSites input.val.1 input.val.2
      P.palette.right.length).length =
    (caiFuMixedRawSelectedCode P table
      ⟨input.val.1, input.property.wellFormed⟩).val.scopeEntryCount := by
  have harities := input.rightPortCounts_eq_scopeLengths P
    (caiFuCor76MixedLanguage P table)
  have hlength := caiFuMixedSelectedLeafSites_length_aux
    input.val.1.constraints input.val.2.right P.palette.right.length
    harities
  simpa [caiFuMixedSelectedLeafSites, RawInstance.scopeEntryCount,
    caiFuMixedRawSelectedCode_val, List.flatMap_map,
    Function.comp_def] using hlength

end SymPlGH.Bridge
