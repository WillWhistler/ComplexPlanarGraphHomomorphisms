module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedExtendedSourceCast
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedExceptionalCount

/-!
# Physical foreign-occurrence count of a mixed CSP source

The physical gadget-elimination clock counts foreign right vertices.
The numeric scalar correction counts exceptional CSP constraints.
The forward-copy host preserves the complete right-row order, so
these are the same multiplicity, including repeated labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem filter_finRange_get_length
    {α : Type*} (items : List α) (predicate : α → Bool) :
    ((List.finRange items.length).filter fun index =>
      predicate (items.get index)).length =
      (items.filter predicate).length := by
  rw [← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  change List.countP (predicate ∘ fun index => items.get index)
      (List.finRange items.length) = List.countP predicate items
  rw [← List.countP_map]
  simp only [← List.ofFn_eq_map, List.ofFn_get]

/-- The physical host's right-label word is exactly the original
numeric constraint-label word, index by index. -/
theorem caiFuMixedForwardCopy_rightLabels
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedForwardCopyExtendedPlaneInput P table input).val.right.map
        Row.label = input.val.1.constraints.map RawConstraint.label := by
  apply List.ext_getElem
  · simp [caiFuMixedForwardCopyExtendedPlaneInput_right_length]
  · intro index hleft hright
    let occ : Fin input.val.1.constraints.length :=
      ⟨index, by simpa only [List.length_map] using hright⟩
    have hrow : index <
        (caiFuMixedForwardCopyExtendedPlaneInput P table input).val.right.length := by
      simpa only [List.length_map] using hleft
    have h := caiFuMixedForwardCopyExtendedPlaneInput_right_label
      P table input occ
    rw [List.getElem?_eq_getElem hrow] at h
    simpa [occ, RawInstance.constraintAt, Encoding.Table.entry,
      Encoding.Table.boundedEntry] using h

/-- The physical foreign scanner and the mixed CSP's exceptional
subtype count the same source records. The only structural assumptions
are equality of the ordered right-label words and of the two base
right-palette lengths. -/
theorem caiFuMixedPhysical_foreignCount_eq_exceptional
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbase : Q.palette.right.length = P.palette.right.length) :
    foreignVertexCount Q.palette
      (canonicalExtendedHost Q [] [hsig] source).code =
      Fintype.card (CaiFuMixedRawExceptional P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)) := by
  rw [canonicalExtendedHost_foreignCount_eq_indices_length]
  change ((List.finRange source.val.right.length).filter
      (fun index => decide (Q.palette.right.length ≤
        (source.val.right.get index).label))).length = _
  have hfilter := filter_finRange_get_length source.val.right
    (fun row => decide (Q.palette.right.length ≤ row.label))
  rw [hfilter]
  rw [caiFuMixedRawExceptional_card_eq_filter_length]
  rw [caiFuMixedPlanarSourceCheckedProgram_run_val]
  change (source.val.right.filter
      (fun row => decide (Q.palette.right.length ≤ row.label))).length =
    (input.val.1.constraints.filter
      (fun item => item.label = P.palette.right.length)).length
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  change List.countP
      ((fun label => decide (Q.palette.right.length ≤ label)) ∘ Row.label)
        source.val.right =
    List.countP
      ((fun label => decide (label = P.palette.right.length)) ∘
        RawConstraint.label) input.val.1.constraints
  rw [← List.countP_map, hlabels, List.countP_map, hbase]
  apply List.countP_congr
  intro item hitem
  have hwell := input.property.wellFormed.constraintWellFormed item hitem
  have hupper : item.label < P.palette.right.length + 1 := by
    simpa [caiFuCor76MixedLanguage, caiFuCor710NamedAmbientLanguage,
      languageOfList] using hwell.label_lt
  simp only [Function.comp_apply]
  have heq : P.palette.right.length ≤ item.label ↔
      item.label = P.palette.right.length := by omega
  simp only [heq]

end SymPlGH.Bridge
