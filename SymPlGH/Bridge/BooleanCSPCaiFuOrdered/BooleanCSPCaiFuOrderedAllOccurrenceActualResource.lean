module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceOneQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryOneQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedOneQuery
/-!
# Remove the named double-one row after the all-occurrence query

One fixed actual two-port double-one boundary can be named as a
temporary right symbol. The paid all-occurrence query runs in that
fixed enlarged language, then the checked actual-gadget substitution
removes every temporary binary row into the original right palette.
This composition leaves the virtual multirow mask value exact and
keeps the original parity-row degrees unrestricted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- A fixed actual scaled double-one boundary pays the whole-instance
all-occurrence query back to the original right palette. The selected
right label and sectors belong to the once-enlarged fixed language;
there is no input-indexed palette or arity bound. -/
noncomputable def caiFuOrderedAllOccurrenceActualResourceQuery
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
      (caiFuOrderedAllOccurrenceVirtualValue
        (P.palette.right ++ [caiFuScaledDoubleOneSignature scalar])
        targetLabel selectedEdges hedges)
      (caiFuEQcRawValue P.palette.right) := by
  let sig := caiFuScaledDoubleOneSignature scalar
  let named := P.extend [] [sig]
  let binaryLabel : Fin named.palette.right.length :=
    ⟨P.palette.right.length, by
      simp [named, Presentation.extend, Palette.extend]⟩
  have hget : named.palette.right.get binaryLabel = sig := by
    simp [named, binaryLabel, Presentation.extend, Palette.extend,
      List.get_eq_getElem, List.getElem_append_right]
  let first := caiFuOrderedAllOccurrenceStructuredOneQuery
    named targetLabel selectedEdges hedges scalar hscalar
      binaryLabel hget
  have htable : ∀ bits : Fin 2 → Fin 2,
      actual.sourceValue bits = (1 : P.K) * sig.table bits := by
    intro bits
    simpa only [one_mul] using hactual bits
  let second := caiFuEQcBinaryActualStructuredFiniteQuery
    P sig.table actual 1 one_ne_zero htable
  change StructuredFiniteQuery
    (caiFuEQcRawSourceBitEncoding named.palette.right)
    (caiFuEQcRawSourceBitEncoding P.palette.right)
    P.bitEncoding P.bitEncoding
    (caiFuOrderedAllOccurrenceVirtualValue named.palette.right
      targetLabel selectedEdges hedges)
    (caiFuEQcRawValue P.palette.right)
  exact second.comp first

end SymPlGH.Bridge
