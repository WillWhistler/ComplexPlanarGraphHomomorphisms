module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceRightRowReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceActualResource

/-!
# Paid query for the simultaneous fixed-table normalization

The costed all-occurrence physical query already returns the virtual
parity-mask value. The exact row readout identifies that value with a
single, input-independent transformed signature at every selected
right-row occurrence. The binary double-one resource remains visible.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- The all-row transformed-table partition value on the original
edge assignments and original ordered incidence. -/
noncomputable def caiFuOrderedAllOccurrenceFixedTablesValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (input : CaiFuEQcRawSource right) : F :=
  let original := input.arityNormalized right
  ∑ bits : Fin original.val.edgeCount → Fin 2,
    (original.val.left.map
      (caiFuEvenParityRowValue (F := F) bits)).prod *
    (List.ofFn fun row : Fin original.val.right.length =>
      let hvalid := original.property.rightValid _
        (List.get_mem original.val.right row)
      if (original.val.right.get row).label = targetLabel.val then
        caiFuSelectedEdgesRightRowValue right original.val row
          hvalid selectedEdges bits
      else rowValue right bits (original.val.right.get row)).prod

/-- The fixed-table partition expression is exactly the value
computed by the paid all-occurrence parity-mask query. -/
theorem caiFuOrderedAllOccurrenceFixedTablesValue_eq_virtual
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity)
    (input : CaiFuEQcRawSource right) :
    caiFuOrderedAllOccurrenceFixedTablesValue right targetLabel
      selectedEdges input =
      caiFuOrderedAllOccurrenceVirtualValue right targetLabel
        selectedEdges hedges input := by
  exact (caiFuOrderedAllOccurrenceVirtualValue_fixedTables
    right input targetLabel selectedEdges hedges).symm

/-- After substituting the one actual double-one resource, the
simultaneous fixed-table value has a costed query into the original
right palette. All unbounded original EQc row degrees are retained. -/
noncomputable def caiFuOrderedAllOccurrenceFixedTablesActualResourceQuery
    (P : Presentation 2)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (hactual : ∀ bits : Fin 2 → Fin 2,
      actual.sourceValue bits =
        (caiFuScaledDoubleOneSignature scalar).table bits)
    (targetLabel : Fin
      (P.palette.right ++ [caiFuScaledDoubleOneSignature scalar]).length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 <
        ((P.palette.right ++ [caiFuScaledDoubleOneSignature scalar]).get
          targetLabel).arity) :
    StructuredFiniteQuery
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuScaledDoubleOneSignature scalar]))
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuOrderedAllOccurrenceFixedTablesValue
        (P.palette.right ++ [caiFuScaledDoubleOneSignature scalar])
        targetLabel selectedEdges)
      (caiFuEQcRawValue P.palette.right) := by
  let old := caiFuOrderedAllOccurrenceActualResourceQuery P scalar
    hscalar actual hactual targetLabel selectedEdges hedges
  refine {
    toFiniteQuery := {
      queries := old.queries
      recover := old.recover
      correct := ?_ }
    queryProgram := old.queryProgram
    recoveryProgram := old.recoveryProgram
    queryProgram_run := old.queryProgram_run
    recoveryProgram_run := old.recoveryProgram_run }
  intro input
  rw [caiFuOrderedAllOccurrenceFixedTablesValue_eq_virtual
    (P.palette.right ++ [caiFuScaledDoubleOneSignature scalar])
    targetLabel selectedEdges hedges input]
  exact old.correct input

end SymPlGH.Bridge
