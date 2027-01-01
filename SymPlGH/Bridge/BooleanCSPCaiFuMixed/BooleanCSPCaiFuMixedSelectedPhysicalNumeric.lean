module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedRawRows
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalWriter

/-!
# Numeric view of the selective planar leaf code

The generic physical CSP serializer reconstructs the exact explicit
RawCode from the selective numeric rows and enlarged variable rows.
This is the byte-level equation needed by the later TM2 compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem splitLengths_flatten_map_length_mixedSelected
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The public physical serializer's numeric output is exactly the
explicit selected-leaf RawCode, for any fixed replacement and unary
label choices. -/
theorem caiFuMixedSelectedPhysicalNumeric_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length
    physicalBooleanCSPBaseNumericProgram.run
      (caiFuMixedSelectedRawRewrite P.palette.right.length
        replacementLabel unaryLabels input.val.1,
        target.left.map (fun row => row.ports.map Fin.val)) =
      target.toNumeric := by
  dsimp only
  let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
    P.palette.right.length
  let printed := caiFuMixedSelectedRawRewrite P.palette.right.length
    replacementLabel unaryLabels input.val.1
  let leftRows := target.left.map
    (fun row => row.ports.map Fin.val)
  let rightRows := target.right.map
    (fun row => row.ports.map Fin.val)
  have hmajor := (caiFuMixedSelectedLeafCode_sourceIncidence
    P table input).2.2
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuMixedSelected_sourceRightPortLengths
    P table input replacementLabel unaryLabels
  change target.right.map (fun row => row.ports.length) =
    printed.constraints.map (fun row => row.scope.length) at harities
  have hcount : printed.scopeEntryCount = target.edgeCount :=
    caiFuMixedSelected_sourceScopeEntryCount
      P table input replacementLabel unaryLabels
  have hsplit :
      (printed.constraints.map (fun row => row.scope.length)).splitLengths
        (List.range printed.scopeEntryCount) = rightRows := by
    calc
      _ = (rightRows.map List.length).splitLengths
          rightRows.flatten := by
            rw [hcount, ← hflat, ← harities]
            simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows :=
        splitLengths_flatten_map_length_mixedSelected rightRows
  have hzero := caiFuMixedSelectedLeafCode_sourceZeroLabels
    P table input
  have hleftNumeric : target.left.map Row.toNumeric =
      leftRows.map (fun ports => (0, ports)) := by
    simp only [leftRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.1 row hrow]
  have hrightNumeric : target.right.map Row.toNumeric =
      rightRows.map (fun ports => (0, ports)) := by
    simp only [rightRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.2 row hrow]
  rw [physicalBooleanCSPBaseNumericProgram_run]
  change (printed.scopeEntryCount,
      (leftRows.map (fun ports => (0, ports)),
        ((printed.constraints.map (fun row => row.scope.length)).splitLengths
          (List.range printed.scopeEntryCount)).map
            (fun ports => (0, ports)))) = target.toNumeric
  rw [hsplit, hcount]
  change (target.edgeCount,
      (leftRows.map (fun ports => (0, ports)),
        rightRows.map (fun ports => (0, ports)))) =
    (target.edgeCount,
      (target.left.map Row.toNumeric,
        target.right.map Row.toNumeric))
  rw [hleftNumeric, hrightNumeric]

end SymPlGH.Bridge
