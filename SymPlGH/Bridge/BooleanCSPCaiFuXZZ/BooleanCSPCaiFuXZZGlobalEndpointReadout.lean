module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericFlatOrder
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonOrderedCode

/-! Endpoint-by-endpoint alignment of the numeric block fold with the
typed XZZ replacement vertex order. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)]
  {G : MultiGraph V E}

/-- A local cross-block endpoint retains its old host vertex when it is
one of the two exposed terminals, and otherwise lands at the exact
occurrence-major private vertex ordinal. -/
theorem xzzFig3CrossNumericEndpoint_eq_typed
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (s t : ℕ) (cross : E × Fin 2)
    (v : Bool ⊕ XZZCapInternal (XZZFig3MainInternal t)) :
    xzzNumericBlockEndpoint (4 * Fintype.card E)
      (((xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).src (.inl cross))).val),
        (xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).dst (.inl cross))).val)
      ((xzzFig3CrossOccurrenceIndex edge cross).val * (16 + 12 * t))
      (xzzFig3SBlockVertexIndex t v).val =
    (xzzFig3ReplacementVertexIndex edge s t
      (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
        (xzzCycleCrossInternal
          (E := E) (XZZCapInternal (XZZFig3MainInternal s))
            (XZZCapInternal (XZZFig3MainInternal t)))
        (.inl cross) v)).val := by
  rcases v with side | inside
  · cases side <;>
      simp [xzzNumericBlockEndpoint,
        xzzFig3SBlockVertexIndex_terminal,
        xzzFig3ReplacementVertexIndex_host, xzzBlockEndpoint,
        finTwoEquiv]
  · simp only [xzzBlockEndpoint]
    rw [xzzFig3SBlockVertexIndex_internalOffset,
      xzzFig3ReplacementVertexIndex_cross]
    simp [xzzNumericBlockEndpoint]
    omega

/-- A cycle-block endpoint uses the private interval after all cross
blocks, in the same ordinal order as the typed replacement graph. -/
theorem xzzFig3CycleNumericEndpoint_eq_typed
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (s t : ℕ) (cycle : Dart (E × Fin 2))
    (v : Bool ⊕ XZZCapInternal (XZZFig3MainInternal s)) :
    xzzNumericBlockEndpoint (4 * Fintype.card E)
      (((xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).src (.inr cycle))).val),
        (xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).dst (.inr cycle))).val)
      (2 * Fintype.card E * (16 + 12 * t) +
        (xzzFig3CycleOccurrenceIndex edge cycle).val * (16 + 12 * s))
      (xzzFig3SBlockVertexIndex s v).val =
    (xzzFig3ReplacementVertexIndex edge s t
      (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
        (xzzCycleCrossInternal
          (E := E) (XZZCapInternal (XZZFig3MainInternal s))
            (XZZCapInternal (XZZFig3MainInternal t)))
        (.inr cycle) v)).val := by
  rcases v with side | inside
  · cases side <;>
      simp [xzzNumericBlockEndpoint,
        xzzFig3SBlockVertexIndex_terminal,
        xzzFig3ReplacementVertexIndex_host, xzzBlockEndpoint,
        finTwoEquiv]
  · simp only [xzzBlockEndpoint]
    rw [xzzFig3SBlockVertexIndex_internalOffset,
      xzzFig3ReplacementVertexIndex_cycle]
    have hone : 2 + (xzzFig3SBlockInternalIndex s inside).val ≠ 1 := by omega
    simp [xzzNumericBlockEndpoint, hone]
    ring

end SymPlGH.Bridge
