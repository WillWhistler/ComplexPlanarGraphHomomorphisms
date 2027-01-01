module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFilteredRank
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedForeignCount

/-!
# Ordinary physical row ranks versus the mixed CSP numeric writer

The physical host keeps every source right row at its literal original
index. The mixed CSP writer filters exceptional rows, then prints its
ordinary prefix. This file compares the two exact filter counts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Under ordered label agreement, the physical ordinary-row prefix
count is the target mixed writer's ordinary-constraint prefix count.
The source bound says that the only non-base label is the one appended
ternary label. -/
theorem caiFuMixed_sourceOrdinaryPrefixCount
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
    (occ : Fin input.val.1.constraints.length) :
    ((source.val.right.take occ.val).filter
      (fun row => decide (row.label < Q.palette.right.length))).length =
    ((input.val.1.constraints.take occ.val).filter
      (fun item => item.label ≠ P.palette.right.length)).length := by
  let sourcePrefix := source.val.right.take occ.val
  let targetPrefix := input.val.1.constraints.take occ.val
  have hlabelsPrefix : sourcePrefix.map Row.label =
      targetPrefix.map RawConstraint.label := by
    simpa [sourcePrefix, targetPrefix, List.map_take] using
      congrArg (List.take occ.val) hlabels
  calc
    (sourcePrefix.filter
        (fun row => decide (row.label < Q.palette.right.length))).length =
        List.countP (fun row => decide (row.label < Q.palette.right.length))
          sourcePrefix := List.countP_eq_length_filter.symm
    _ = List.countP (fun label => decide (label < Q.palette.right.length))
          (sourcePrefix.map Row.label) := by
        rw [List.countP_map]
        rfl
    _ = List.countP (fun label => decide (label ≠ P.palette.right.length))
          (targetPrefix.map RawConstraint.label) := by
        rw [hlabelsPrefix]
        apply List.countP_congr
        intro label hmem
        obtain ⟨item, hitem, hlabel⟩ := List.mem_map.mp hmem
        have hmax := hbound item (List.mem_of_mem_take hitem)
        simp only [decide_eq_true_eq]
        rw [← hbaseLength, ← hlabel]
        omega
    _ = List.countP (fun item => item.label ≠ P.palette.right.length)
          targetPrefix := by
        rw [List.countP_map]
        rfl
    _ = (targetPrefix.filter
          (fun item => item.label ≠ P.palette.right.length)).length :=
        List.countP_eq_length_filter

/-- Every checked mixed source label lies in the original base
language or is the one appended ternary label. -/
theorem caiFuMixed_constraint_label_lt_succ
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (item : RawConstraint)
    (hmem : item ∈ input.val.1.constraints) :
    item.label < P.palette.right.length + 1 := by
  obtain ⟨occ, hocc⟩ := List.mem_iff_get.mp hmem
  have hbound := (input.val.1.labelAt input.property.wellFormed occ).isLt
  have hrow : (input.val.1.constraintAt occ).label <
      P.palette.right.length + 1 := by
    change (input.val.1.labelAt input.property.wellFormed occ).val <
      P.palette.right.length + 1
    simpa [caiFuCor76MixedLanguage,
      caiFuCor710NamedAmbientLanguage, languageOfList] using hbound
  have hrow' : (input.val.1.constraints.get occ).label <
      P.palette.right.length + 1 := by
    simpa [RawInstance.constraintAt, Encoding.Table.entry,
      Encoding.Table.boundedEntry] using hrow
  rw [hocc] at hrow'
  exact hrow'

/-- Each ordinary CSP occurrence has a complete physical row-rank
witness whose numeric address is the exact filtered-prefix index used
by the mixed writer. -/
theorem caiFuMixedOrdinary_physicalRank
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
    (occ : Fin input.val.1.constraints.length)
    (hordinary : (input.val.1.constraintAt occ).label <
      P.palette.right.length) :
    ∃ index : CanonicalBaseRightIndex Q [hsig] source,
      index.1.val = occ.val ∧
      (canonicalFinalRightRowEquiv Q [hsig] source family
        (.inl index)).val =
        ((input.val.1.constraints.take occ.val).filter
          (fun item => item.label ≠ P.palette.right.length)).length := by
  obtain ⟨row, hindex, hlabel⟩ :=
    caiFuMixedOrdinary_sourceRightIndex P Q table hsig
      input source hlabels occ
  have hbase : (source.val.right.get row).label <
      Q.palette.right.length := by
    rw [hlabel, hbaseLength]
    exact hordinary
  let index : CanonicalBaseRightIndex Q [hsig] source := ⟨row, hbase⟩
  refine ⟨index, hindex, ?_⟩
  rw [canonicalFinalRightRowEquiv_base_filter_rank]
  change ((source.val.right.take row.val).filter
      (fun entry => decide (entry.label < Q.palette.right.length))).length = _
  rw [hindex]
  exact caiFuMixed_sourceOrdinaryPrefixCount P Q table hsig
    input source hlabels hbaseLength hbound occ

end SymPlGH.Bridge
