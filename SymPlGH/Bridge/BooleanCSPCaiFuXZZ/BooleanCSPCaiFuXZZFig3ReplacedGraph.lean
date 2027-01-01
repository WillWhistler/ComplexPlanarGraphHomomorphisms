module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3BlockSize

/-!
# Literal XZZ doubled-polygon graph with s- and t-blocks

Each of the four cycle-edge occurrences per original edge receives a
separate capped Fig. 3 `s`-block. Each of the two cross-edge occurrences
receives a separate `t`-block. The host vertices are retained; internal
block vertices are tagged by the replaced edge occurrence. This file
names the actual query graph and pays its vertex and edge counts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {V E : Type}
    [DecidableEq (Dart E)] {G : MultiGraph V E}

/-- The doubled polygon with `s`-blocks and `t`-blocks substituted. -/
noncomputable def xzzFig3ReplacedGraph (R : RotationRows G) (s t : ℕ) :=
  xzzCycleCrossReplacedGraph R (xzzFig3SBlock s) (xzzFig3SBlock t)

/-- Every replacement block has finitely many edges. -/
instance xzzFig3ReplacedEdges.fintype (s t : ℕ) :
    ∀ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
      Fintype
        (xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t)) edge)
  | .inl _ => inferInstanceAs
      (Fintype (XZZCapEdges (XZZFig3MainEdges t)))
  | .inr _ => inferInstanceAs
      (Fintype (XZZCapEdges (XZZFig3MainEdges s)))

/-- The replaced graph has `card E * (100 + 48 * s + 24 * t)` vertices. -/
theorem xzzFig3ReplacedGraph_vertex_card [Fintype E]
    (_R : RotationRows G) (s t : ℕ) :
    Fintype.card
      (Dart (E × Fin 2) ⊕
        (Σ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
          xzzCycleCrossInternal
            (XZZCapInternal (XZZFig3MainInternal s))
            (XZZCapInternal (XZZFig3MainInternal t)) edge)) =
      Fintype.card E * (100 + 48 * s + 24 * t) := by
  classical
  have hcross (e : E × Fin 2) :
      Fintype.card
        (xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)) (.inl e)) =
        16 + 12 * t := xzzFig3SBlock_internal_card t
  have hcycle (a : Dart (E × Fin 2)) :
      Fintype.card
        (xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)) (.inr a)) =
        16 + 12 * s := xzzFig3SBlock_internal_card s
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_sum_type]
  simp_rw [hcross, hcycle]
  simp [Dart, Fintype.card_prod]
  ring

/-- The replaced graph has `card E * (150 + 72 * s + 36 * t)` edges. -/
theorem xzzFig3ReplacedGraph_edge_card [Fintype E]
    (_R : RotationRows G) (s t : ℕ) :
    Fintype.card
      (Σ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
          xzzCycleCrossBlockEdges
            (XZZCapEdges (XZZFig3MainEdges s))
            (XZZCapEdges (XZZFig3MainEdges t)) edge) =
      Fintype.card E * (150 + 72 * s + 36 * t) := by
  classical
  have hcross (e : E × Fin 2) :
      Fintype.card
        (xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t)) (.inl e)) =
        25 + 18 * t := xzzFig3SBlock_edge_card t
  have hcycle (a : Dart (E × Fin 2)) :
      Fintype.card
        (xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t)) (.inr a)) =
        25 + 18 * s := xzzFig3SBlock_edge_card s
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  simp_rw [hcross, hcycle]
  simp [Dart, Fintype.card_prod]
  ring

end SymPlGH.Bridge
