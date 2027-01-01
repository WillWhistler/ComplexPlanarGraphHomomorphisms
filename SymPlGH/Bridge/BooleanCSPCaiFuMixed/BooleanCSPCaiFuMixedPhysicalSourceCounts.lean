module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightPerm
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryRank
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRightSlots

/-!
# Mixed source counts for the physical right-row permutation

The source-paid mixed CSP writer retains ordinary constraints and
selects exactly the exceptional records. The physical elimination
scanner uses the same ordered right-label word, so both block counts
agree with its base-vertex and insertion rosters.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

private theorem list_filter_length_eq_fin_card
    {α : Type} (items : List α) (predicate : α → Bool) :
    (items.filter predicate).length =
      ((Finset.univ : Finset (Fin items.length)).filter
        (fun index => predicate items[index] = true)).card := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      simp only [List.length_cons]
      rw [Fin.card_filter_univ_succ]
      by_cases hhead : predicate head = true <;>
        simp [hhead] <;>
        simpa only [Fin.getElem_fin] using ih

/-- The ordinary physical base-right subtype has the literal length
of the source right-row filter. -/
theorem canonicalBaseRightIndex_card_filter
    (Q : Presentation 2)
    (hsig : Statement.Signature Q.K 2)
    (source : PlaneInput (Q.extend [] [hsig])) :
    Fintype.card (CanonicalBaseRightIndex Q [hsig] source) =
      (source.val.right.filter
        (fun row => decide (row.label < Q.palette.right.length))).length := by
  rw [Fintype.card_subtype]
  rw [list_filter_length_eq_fin_card]
  apply congrArg Finset.card
  ext index
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [decide_eq_true_eq, List.get_eq_getElem,
    Fin.getElem_fin]

/-- Under exact ordered label agreement, the ordinary physical-row
filter has the same count as the mixed CSP writer's ordinary prefix. -/
theorem caiFuMixedPhysical_ordinaryFilterCount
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
    (source.val.right.filter
      (fun row => decide (row.label < Q.palette.right.length))).length =
      caiFuMixedOrdinaryRightCount P input.val.1 := by
  unfold caiFuMixedOrdinaryRightCount
  rw [← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  change List.countP
      ((fun label => decide (label < Q.palette.right.length)) ∘ Row.label)
        source.val.right =
    List.countP
      ((fun label => decide (label ≠ P.palette.right.length)) ∘
        RawConstraint.label) input.val.1.constraints
  rw [← List.countP_map, hlabels, List.countP_map,
    hbaseLength]
  apply List.countP_congr
  intro item hitem
  have hmax := hbound item hitem
  simp only [Function.comp_apply]
  have hiff : item.label < P.palette.right.length ↔
      item.label ≠ P.palette.right.length := by omega
  simp only [hiff]

/-- The physical ordinary base-right roster is exactly the first
numeric right-row block of the public mixed writer. -/
theorem caiFuMixedPhysical_ordinaryCount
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
    Fintype.card (CanonicalBaseRightIndex Q [hsig] source) =
      caiFuMixedOrdinaryRightCount P input.val.1 := by
  rw [canonicalBaseRightIndex_card_filter]
  exact caiFuMixedPhysical_ordinaryFilterCount P Q table hsig
    input source hlabels hbaseLength hbound

/-- The physical elimination clock equals the actual length of the
mixed writer's checked selected exceptional code. -/
theorem caiFuMixedPhysical_selectedCount
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbaseLength : Q.palette.right.length = P.palette.right.length) :
    foreignVertexCount Q.palette
      (canonicalExtendedHost Q [] [hsig] source).code =
      (caiFuMixedRawSelectedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        ).val.constraints.length := by
  rw [caiFuMixedPhysical_foreignCount_eq_exceptional P Q table
    hsig input source hlabels hbaseLength]
  rw [caiFuMixedRawExceptional_card_eq_filter_length]
  simp [caiFuMixedRawSelectedCode_val,
    caiFuMixedPlanarSourceCheckedProgram_run_val]

end SymPlGH.Bridge
