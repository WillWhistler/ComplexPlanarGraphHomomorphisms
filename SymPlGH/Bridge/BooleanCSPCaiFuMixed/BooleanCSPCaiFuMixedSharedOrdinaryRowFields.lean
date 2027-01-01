module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedOrdinaryPortPrefix

/-!
# Original ordinary row fields at the shared copy bound

The forward-copy source changes only the left copy labels. Its
original right rows still occur at the public CSP constraint indices
with the same label and ordered number of ports, including nullary
constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Every right row of the shared forward copy plane input has the label and the number of ports of
    the input constraint at the same index. -/
theorem caiFuMixedForwardCopyShared_ordinarySourceFields
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    ∀ row : Fin source.val.right.length,
      ∃ occurrence : Fin input.val.1.constraints.length,
        occurrence.val = row.val ∧
        (source.val.right.get row).label =
          (input.val.1.constraints.get occurrence).label ∧
        (source.val.right.get row).ports.length =
          (input.val.1.constraints.get occurrence).scope.length := by
  dsimp only
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  intro row
  have hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label := by
    simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightLabels P table input
  have hports : source.val.right.map
        (fun right => right.ports.length) =
      input.val.1.constraints.map
        (fun item => item.scope.length) := by
    simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightPortLengths P table input
  have hlength : source.val.right.length =
      input.val.1.constraints.length := by
    simpa only [List.length_map] using congrArg List.length hlabels
  let occurrence : Fin input.val.1.constraints.length :=
    Fin.cast hlength row
  have hvalidLabels : row.val <
      (source.val.right.map Row.label).length := by
    simpa only [List.length_map, source] using row.isLt
  have hvalidPorts : row.val <
      (source.val.right.map (fun right => right.ports.length)).length := by
    simpa only [List.length_map, source] using row.isLt
  have hvalidInput : row.val < input.val.1.constraints.length := by
    simpa only [occurrence, Fin.val_cast] using occurrence.isLt
  have hvalidInputLabels : row.val <
      (input.val.1.constraints.map RawConstraint.label).length := by
    simpa only [List.length_map] using hvalidInput
  have hvalidInputPorts : row.val <
      (input.val.1.constraints.map
        (fun item => item.scope.length)).length := by
    simpa only [List.length_map] using hvalidInput
  have hlabelAt :
      (source.val.right.map Row.label)[row.val]'hvalidLabels =
        (input.val.1.constraints.map RawConstraint.label)[row.val]'hvalidInputLabels :=
    getElem_congr hlabels rfl hvalidLabels
  have hportsAt :
      (source.val.right.map
        (fun right => right.ports.length))[row.val]'hvalidPorts =
        (input.val.1.constraints.map
          (fun item => item.scope.length))[row.val]'hvalidInputPorts :=
    getElem_congr hports rfl hvalidPorts
  refine ⟨occurrence, rfl, ?_, ?_⟩
  · simpa only [List.get_eq_getElem, List.getElem_map,
      occurrence, Fin.val_cast] using hlabelAt
  · simpa only [List.get_eq_getElem, List.getElem_map,
      occurrence, Fin.val_cast] using hportsAt

end SymPlGH.Bridge
