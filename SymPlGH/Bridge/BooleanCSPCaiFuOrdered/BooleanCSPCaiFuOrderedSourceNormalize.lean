module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedStructuralSize
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcLabelPrinter

/-!
# Normalize the ignored EQc source labels

The unrestricted even-parity source ignores its left labels. Setting
each to the physically printed arity makes every label bounded by
the edge count while preserving the right occurrence order, the
planar incidence, and the partition value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The same actual raw EQc source after its paid left arity
relabeling. The right shore is literally unchanged. -/
def CaiFuEQcRawSource.arityNormalized
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    CaiFuEQcRawSource right := by
  refine ⟨caiFuLeftArityRelabel input.val, ?_⟩
  constructor
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    simpa [caiFuLeftArityRelabel, RawCode.mapRowLabels,
      Row.mapLabel] using input.property.rightValid old hold
  · intro edge
    change (sidePorts (input.val.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).left).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_left]
    exact input.property.leftOnce edge
  · intro edge
    change (sidePorts (input.val.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).right).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_right]
    exact input.property.rightOnce edge
  · exact caiFuLeftArityRelabel_isPlane
      input.val input.property.plane

/-- Arity normalization does not change the right rows. -/
@[simp] theorem CaiFuEQcRawSource.arityNormalized_right
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    (input.arityNormalized right).val.right = input.val.right := by
  simp [CaiFuEQcRawSource.arityNormalized,
    caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.map_map, Row.mapLabel]

/-- The left labels of the arity-normalized source are bounded by the edge count. -/
theorem CaiFuEQcRawSource.arityNormalized_leftLabels_le_edgeCount
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    ∀ row ∈ (input.arityNormalized right).val.left,
      row.label ≤ input.val.edgeCount := by
  intro row hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact (input.val.row_degree_le_edgeCount
    input.property.leftOnce input.property.rightOnce).1 old hold

/-- Arity normalization preserves the value. -/
theorem CaiFuEQcRawSource.arityNormalized_value
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    caiFuEQcRawValue right (input.arityNormalized right) =
      caiFuEQcRawValue right input := by
  simp [caiFuEQcRawValue, CaiFuEQcRawSource.arityNormalized,
    caiFuLeftArityRelabel, RawCode.mapRowLabels,
    Row.mapLabel, caiFuEvenParityRowValue,
    List.map_map, Function.comp_def]
  rfl

end SymPlGH.Bridge
