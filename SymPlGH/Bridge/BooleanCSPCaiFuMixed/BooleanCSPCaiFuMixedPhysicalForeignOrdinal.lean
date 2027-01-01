module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryRank

/-!
# Indexed filter roster for exceptional CSP occurrences

The physical foreign-label scanner and the mixed CSP writer both
select a subsequence of original constraint occurrences. This module
keeps the original zero-based index in that subsequence, so equal
constraint labels and repeated scopes remain separate occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Original position of every item accepted by a Boolean filter. -/
def filteredFinIndices {α : Type*}
    (items : List α) (predicate : α → Bool) :
    List (Fin items.length) :=
  (List.finRange items.length).filter
    (fun index => predicate (items.get index))

/-- Re-reading at those original positions gives the filtered list
exactly, with duplicates in the source kept at distinct indices. -/
theorem filteredFinIndices_map_get
    {α : Type*} (items : List α) (predicate : α → Bool) :
    (filteredFinIndices items predicate).map items.get =
      items.filter predicate := by
  unfold filteredFinIndices
  change List.map items.get
      (List.filter (predicate ∘ items.get)
        (List.finRange items.length)) = items.filter predicate
  rw [← List.filter_map]
  simp only [← List.ofFn_eq_map, List.ofFn_get]

/-- The two filtered rosters have the same length. -/
theorem filteredFinIndices_length
    {α : Type*} (items : List α) (predicate : α → Bool) :
    (filteredFinIndices items predicate).length =
      (items.filter predicate).length := by
  have h := congrArg List.length
    (filteredFinIndices_map_get items predicate)
  simpa only [List.length_map] using h

/-- The filtered row at one selected ordinal is the original row at
the printed original-position index. -/
theorem filteredFinIndices_get
    {α : Type*} (items : List α) (predicate : α → Bool)
    (ordinal : Fin (filteredFinIndices items predicate).length) :
    (items.filter predicate).get
        (Fin.cast (filteredFinIndices_length items predicate) ordinal) =
      items.get ((filteredFinIndices items predicate).get ordinal) := by
  have h := congrArg (fun rows : List α => rows[ordinal.val]?)
    (filteredFinIndices_map_get items predicate)
  have hleft : ordinal.val <
      ((filteredFinIndices items predicate).map items.get).length := by
    simpa only [List.length_map] using ordinal.isLt
  have hright : ordinal.val < (items.filter predicate).length := by
    rw [← filteredFinIndices_length]
    exact ordinal.isLt
  rw [List.getElem?_eq_getElem hleft,
    List.getElem?_eq_getElem hright] at h
  have h' := Option.some.inj h.symm
  simpa only [List.getElem_map, List.get_eq_getElem,
    Fin.val_cast] using h'

/-- Pointwise equal acceptance tests on two equally long lists yield
the same zero-based original-position word after filtering. -/
theorem filteredFinIndices_val_eq_of_pointwise
    {α β : Type*} (left : List α) (right : List β)
    (predicateLeft : α → Bool) (predicateRight : β → Bool)
    (hlength : left.length = right.length)
    (hpredicate : ∀ index : Fin left.length,
      predicateLeft (left.get index) =
        predicateRight (right.get (Fin.cast hlength index))) :
    (filteredFinIndices left predicateLeft).map Fin.val =
      (filteredFinIndices right predicateRight).map Fin.val := by
  have hfin :
      (List.finRange left.length).map (Fin.cast hlength) =
        List.finRange right.length := by
    apply List.ext_getElem
    · simp [hlength]
    · intro position hleft hright
      apply Fin.ext
      simp
  have hfiltered :
      (filteredFinIndices left predicateLeft).map (Fin.cast hlength) =
        filteredFinIndices right predicateRight := by
    unfold filteredFinIndices
    rw [← hfin, List.filter_map]
    congr 1
    apply List.filter_congr
    intro index hindex
    exact hpredicate index
  have hvals := congrArg (List.map Fin.val) hfiltered
  simpa only [List.map_map, Function.comp_def, Fin.val_cast] using hvals

/-- The physical scanner and the mixed CSP selector retain the exact
same original occurrence-position word. The bound ensures a foreign
physical label is precisely the appended ternary label. -/
theorem caiFuMixed_foreignIndexVals_eq_selected
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbaseLength : Q.palette.right.length = P.palette.right.length)
    (hbound : ∀ item ∈ input.val.1.constraints,
      item.label < P.palette.right.length + 1) :
    (canonicalForeignRightIndices Q [hsig] source).map Fin.val =
      (filteredFinIndices input.val.1.constraints
        (fun item => item.label = P.palette.right.length)).map Fin.val := by
  have hlength : source.val.right.length =
      input.val.1.constraints.length := by
    have h := congrArg List.length hlabels
    simpa only [List.length_map] using h
  have hpredicate : ∀ index : Fin source.val.right.length,
      decide (Q.palette.right.length ≤
        (source.val.right.get index).label) =
      decide ((input.val.1.constraints.get
        (Fin.cast hlength index)).label = P.palette.right.length) := by
    intro index
    have hlabelsAt := congrArg
      (fun labels : List ℕ => labels[index.val]?) hlabels
    have htarget : index.val < input.val.1.constraints.length := by
      rw [← hlength]
      exact index.isLt
    simp only [List.getElem?_map] at hlabelsAt
    rw [List.getElem?_eq_getElem index.isLt,
      List.getElem?_eq_getElem htarget] at hlabelsAt
    simp only [Option.map_some, Option.some.injEq] at hlabelsAt
    have hlabel : (source.val.right.get index).label =
        (input.val.1.constraints.get (Fin.cast hlength index)).label := by
      simpa only [List.get_eq_getElem, Fin.val_cast] using hlabelsAt
    have hmax := hbound
      (input.val.1.constraints.get (Fin.cast hlength index))
      (List.get_mem _ _)
    rw [hlabel, hbaseLength]
    simp only [decide_eq_decide]
    omega
  have h := filteredFinIndices_val_eq_of_pointwise
    source.val.right input.val.1.constraints
    (fun row => decide (Q.palette.right.length ≤ row.label))
    (fun item => item.label = P.palette.right.length)
    hlength hpredicate
  exact h

/-- A named physical gadget origin and the mixed CSP's selected
constraint word have the same zero-based exceptional ordinal and the
same original source occurrence index. -/
theorem caiFuMixed_origin_selectedOrdinalVal
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbaseLength : Q.palette.right.length = P.palette.right.length)
    (hbound : ∀ item ∈ input.val.1.constraints,
      item.label < P.palette.right.length + 1)
    (family : FixedPaletteSubstitution Q [] [hsig])
    (origin : PhysicalInsertedOrigin Q [] [hsig] family
      (canonicalExtendedHost Q [] [hsig] source)) :
    ∃ selected : Fin (filteredFinIndices input.val.1.constraints
        (fun item => item.label = P.palette.right.length)).length,
      selected.val = origin.depth ∧
      ((filteredFinIndices input.val.1.constraints
        (fun item => item.label = P.palette.right.length)).get selected).val =
        (origin.canonicalSourceRightIndex Q [hsig] source family).val := by
  let physical := canonicalForeignRightIndices Q [hsig] source
  let selected := filteredFinIndices input.val.1.constraints
    (fun item => item.label = P.palette.right.length)
  have hvals : physical.map Fin.val = selected.map Fin.val :=
    caiFuMixed_foreignIndexVals_eq_selected P Q table hsig
      input source hlabels hbaseLength hbound
  have hlength : physical.length = selected.length := by
    have h := congrArg List.length hvals
    simpa only [List.length_map] using h
  have hphysical : origin.depth < physical.length := by
    rw [← canonicalExtendedHost_foreignCount_eq_indices_length
      Q [hsig] source]
    exact origin.depth_lt_foreignCount
  let selectedOrdinal : Fin selected.length :=
    ⟨origin.depth, by omega⟩
  refine ⟨selectedOrdinal, rfl, ?_⟩
  have hget := congrArg (fun values : List ℕ => values[origin.depth]?) hvals
  have hselected : origin.depth < selected.length := by omega
  have hphysicalMap : origin.depth < (physical.map Fin.val).length := by
    simpa only [List.length_map] using hphysical
  have hselectedMap : origin.depth < (selected.map Fin.val).length := by
    simpa only [List.length_map] using hselected
  rw [List.getElem?_eq_getElem hphysicalMap,
    List.getElem?_eq_getElem hselectedMap] at hget
  have hget' := Option.some.inj hget
  have hindex :
      (physical.get ⟨origin.depth, hphysical⟩).val =
        (selected.get selectedOrdinal).val := by
    simpa only [List.getElem_map, List.get_eq_getElem] using hget'
  exact hindex.symm

/-- The mixed writer's checked selected-code word has exactly one
constraint per indexed exceptional source occurrence. -/
theorem caiFuMixed_selectedCode_length
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)).val.constraints.length =
      (filteredFinIndices input.val.1.constraints
        (fun item => item.label = P.palette.right.length)).length := by
  simp [caiFuMixedRawSelectedCode_val,
    caiFuMixedPlanarSourceCheckedProgram_run_val,
    filteredFinIndices_length]

/-- Each physical gadget origin selects the exact checked CSP
constraint at the same exceptional ordinal. Its scope is the original
source occurrence's full ordered scope, including repeated variables;
only the exceptional label is changed to zero. -/
theorem caiFuMixed_origin_selectedConstraint
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbaseLength : Q.palette.right.length = P.palette.right.length)
    (hbound : ∀ item ∈ input.val.1.constraints,
      item.label < P.palette.right.length + 1)
    (family : FixedPaletteSubstitution Q [] [hsig])
    (origin : PhysicalInsertedOrigin Q [] [hsig] family
      (canonicalExtendedHost Q [] [hsig] source)) :
    ∃ selected : Fin (caiFuMixedRawSelectedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)).val.constraints.length,
      selected.val = origin.depth ∧
      (caiFuMixedRawSelectedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)).val.constraints.get
          selected =
        { input.val.1.constraints.get
            (Fin.cast (by
              have h := congrArg List.length hlabels
              simpa only [List.length_map] using h)
              (origin.canonicalSourceRightIndex Q [hsig] source family))
          with label := 0 } := by
  let chosen := filteredFinIndices input.val.1.constraints
    (fun item => item.label = P.palette.right.length)
  obtain ⟨ordinal, hdepth, hsource⟩ :=
    caiFuMixed_origin_selectedOrdinalVal P Q table hsig
      input source hlabels hbaseLength hbound family origin
  have hlength := caiFuMixed_selectedCode_length P table input
  let selected : Fin (caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)).val.constraints.length :=
    Fin.cast hlength.symm ordinal
  refine ⟨selected, hdepth, ?_⟩
  have hsourceLength : source.val.right.length =
      input.val.1.constraints.length := by
    have h := congrArg List.length hlabels
    simpa only [List.length_map] using h
  let original : Fin input.val.1.constraints.length :=
    Fin.cast hsourceLength
      (origin.canonicalSourceRightIndex Q [hsig] source family)
  have hchosen : chosen.get ordinal = original := by
    apply Fin.ext
    simpa only [chosen, original, Fin.val_cast] using hsource
  have hrow := filteredFinIndices_get input.val.1.constraints
    (fun item => item.label = P.palette.right.length) ordinal
  rw [hchosen] at hrow
  have hrow' := congrArg (fun item : RawConstraint =>
    { item with label := 0 }) hrow
  simpa [selected, original, caiFuMixedRawSelectedCode_val,
    caiFuMixedPlanarSourceCheckedProgram_run_val,
    List.get_eq_getElem, List.getElem_map,
    Fin.cast, filteredFinIndices_length] using hrow'

end SymPlGH.Bridge
