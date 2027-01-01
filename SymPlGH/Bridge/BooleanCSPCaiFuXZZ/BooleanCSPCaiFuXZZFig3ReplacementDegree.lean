module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacedGraph
public import PlanarHom.TwoTerminalFamilyInsertDegree

/-!
# Degree of the literal XZZ block-replacement graph

Every capped Fig. 3 block has degree-one terminals and cubic private
vertices. Replacing each edge of the doubled polygon therefore leaves
its old cubic vertices cubic and makes every new vertex cubic as well.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

noncomputable section

private theorem degree_eq_selectedDegree {W T : Type*} [Fintype T]
    (H : MultiGraph W T) (v : W) :
    H.degree v = H.selectedDegree Finset.univ v := by
  classical
  simp only [degree, selectedDegree, Finset.sum_add_distrib,
    Finset.card_filter]

private theorem xzzReplaceEdges_cubic
    {W T : Type*} [Fintype T]
    {I F : T → Type*} [∀ t, Fintype (F t)]
    (H : MultiGraph W T)
    (block : ∀ t, MultiGraph (Bool ⊕ I t) (F t))
    (hhost : ∀ w, H.degree w = 3)
    (hblock : ∀ t, XZZTwoTerminalCubicProfile (block t)) :
    ∀ v, (xzzReplaceEdges H I F block).degree v = 3 := by
  classical
  intro v
  cases v with
  | inl w =>
      change (H.insertFamily block).degree (Sum.inl w) = 3
      rw [H.insertFamily_degree_old]
      simp_rw [(hblock _).1]
      change H.selectedDegree Finset.univ w = 3
      exact (degree_eq_selectedDegree H w).symm.trans (hhost w)
  | inr pair =>
      rcases pair with ⟨t, i⟩
      change (H.insertFamily block).degree (Sum.inr ⟨t, i⟩) = 3
      rw [H.insertFamily_degree_private]
      exact (hblock t).2 i

variable {V E : Type} [DecidableEq (Dart E)]
    {G : MultiGraph V E}

/-- The replaced graph is cubic. -/
theorem xzzFig3ReplacedGraph_cubic [Fintype E]
    (R : RotationRows G) (s t : ℕ) :
    ∀ vertex, (xzzFig3ReplacedGraph R s t).degree vertex = 3 := by
  classical
  exact xzzReplaceEdges_cubic (caiFuXZZDoublePolygon R)
    (xzzCycleCrossBlock (xzzFig3SBlock s) (xzzFig3SBlock t))
    (by
      intro v
      rw [degree_eq_selectedDegree]
      exact caiFuXZZDoublePolygon_cubic R v)
    (by
      intro edge
      cases edge with
      | inl _ => exact xzzFig3SBlock_degree t
      | inr _ => exact xzzFig3SBlock_degree s)

/-- Adjust each private block's colouring to agree with the colour of
the source endpoint. An opposite-coloured pair of block terminals then
agrees with both host endpoints. -/
def xzzReplaceEdgesSide
    {W T : Type*} {I F : T → Type*}
    (H : MultiGraph W T)
    (hostSide : W → Bool)
    (block : ∀ t, MultiGraph (Bool ⊕ I t) (F t))
    (blockSide : ∀ t, XZZTwoTerminalBipartition (block t)) :
    W ⊕ (Σ t, I t) → Bool
  | .inl w => hostSide w
  | .inr ⟨t, i⟩ =>
      if hostSide (H.src t) = (blockSide t).side (.inl false)
      then (blockSide t).side (.inr i)
      else !(blockSide t).side (.inr i)

private theorem xzzReplaceEdgesSide_endpoint
    {W T : Type*} {I F : T → Type*}
    (H : MultiGraph W T)
    (hostSide : W → Bool)
    (block : ∀ t, MultiGraph (Bool ⊕ I t) (F t))
    (blockSide : ∀ t, XZZTwoTerminalBipartition (block t))
    (hhost : ∀ t, hostSide (H.src t) ≠ hostSide (H.dst t))
    (hterminal : ∀ t,
      (blockSide t).side (.inl false) ≠
        (blockSide t).side (.inl true))
    (t : T) (v : Bool ⊕ I t) :
    xzzReplaceEdgesSide H hostSide block blockSide
      (xzzBlockEndpoint H I t v) =
      if hostSide (H.src t) = (blockSide t).side (.inl false)
      then (blockSide t).side v else !(blockSide t).side v := by
  cases v with
  | inl side =>
      cases side with
      | false =>
          change hostSide (H.src t) = _
          cases hs : hostSide (H.src t) <;>
            cases hb : (blockSide t).side (.inl false) <;>
            simp_all
      | true =>
          change hostSide (H.dst t) = _
          have h1 := hhost t
          have h2 := hterminal t
          cases hs : hostSide (H.src t) <;>
            cases ht : hostSide (H.dst t) <;>
            cases hb0 : (blockSide t).side (.inl false) <;>
            cases hb1 : (blockSide t).side (.inl true) <;>
            simp_all
  | inr i => rfl

private theorem xzzReplaceEdges_bipartite
    {W T : Type*} {I F : T → Type*}
    (H : MultiGraph W T)
    (hostSide : W → Bool)
    (block : ∀ t, MultiGraph (Bool ⊕ I t) (F t))
    (blockSide : ∀ t, XZZTwoTerminalBipartition (block t))
    (hhost : ∀ t, hostSide (H.src t) ≠ hostSide (H.dst t))
    (hterminal : ∀ t,
      (blockSide t).side (.inl false) ≠
        (blockSide t).side (.inl true)) :
    ∀ edge : Σ t, F t,
      xzzReplaceEdgesSide H hostSide block blockSide
        ((xzzReplaceEdges H I F block).src edge) ≠
      xzzReplaceEdgesSide H hostSide block blockSide
        ((xzzReplaceEdges H I F block).dst edge) := by
  rintro ⟨t, e⟩
  change xzzReplaceEdgesSide H hostSide block blockSide
    (xzzBlockEndpoint H I t ((block t).src e)) ≠
    xzzReplaceEdgesSide H hostSide block blockSide
    (xzzBlockEndpoint H I t ((block t).dst e))
  rw [xzzReplaceEdgesSide_endpoint H hostSide block blockSide
      hhost hterminal t ((block t).src e),
    xzzReplaceEdgesSide_endpoint H hostSide block blockSide
      hhost hterminal t ((block t).dst e)]
  by_cases hflip : hostSide (H.src t) =
      (blockSide t).side (.inl false)
  · simpa [hflip] using (blockSide t).proper e
  · simpa [hflip] using (blockSide t).proper e

/-- The actual colour of each replacement vertex. This is explicit so
the planar graph printer can put left and right shores in a fixed order. -/
def xzzFig3ReplacedSide
    (R : RotationRows G) (s t : ℕ) :
    (Dart (E × Fin 2) ⊕
      (Σ edge : (E × Fin 2) ⊕ Dart (E × Fin 2),
        xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)) edge)) → Bool := by
  let block := xzzCycleCrossBlock (E := E)
    (xzzFig3SBlock s) (xzzFig3SBlock t)
  let colors : ∀ edge, XZZTwoTerminalBipartition (block edge) := by
    intro edge
    cases edge with
    | inl _ => exact xzzFig3SBlockBipartition t
    | inr _ => exact xzzFig3SBlockBipartition s
  exact xzzReplaceEdgesSide (caiFuXZZDoublePolygon R)
    caiFuXZZDoublePolygonSide block colors

/-- The literal query graph is bipartite, even when original edges are
parallel or loops, since the doubled polygon itself is bipartite. -/
theorem xzzFig3ReplacedGraph_bipartite
    (R : RotationRows G) (s t : ℕ) :
    ∀ edge,
      xzzFig3ReplacedSide R s t
        ((xzzFig3ReplacedGraph R s t).src edge) ≠
      xzzFig3ReplacedSide R s t
        ((xzzFig3ReplacedGraph R s t).dst edge) := by
  let block := xzzCycleCrossBlock (E := E)
    (xzzFig3SBlock s) (xzzFig3SBlock t)
  let colors : ∀ edge, XZZTwoTerminalBipartition (block edge) := by
    intro edge
    cases edge with
    | inl _ => exact xzzFig3SBlockBipartition t
    | inr _ => exact xzzFig3SBlockBipartition s
  change ∀ edge,
    xzzReplaceEdgesSide (caiFuXZZDoublePolygon R)
      caiFuXZZDoublePolygonSide block colors
      ((xzzReplaceEdges (caiFuXZZDoublePolygon R)
        (xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)))
        (xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t))) block).src edge) ≠
    xzzReplaceEdgesSide (caiFuXZZDoublePolygon R)
      caiFuXZZDoublePolygonSide block colors
      ((xzzReplaceEdges (caiFuXZZDoublePolygon R)
        (xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)))
        (xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t))) block).dst edge)
  exact xzzReplaceEdges_bipartite (caiFuXZZDoublePolygon R)
    caiFuXZZDoublePolygonSide block colors
    (caiFuXZZDoublePolygon_bipartite R) (by
      intro edge
      cases edge with
      | inl _ => exact xzzFig3CappedPart_terminal_opposite t
      | inr _ => exact xzzFig3CappedPart_terminal_opposite s)

/-- Exact geometric interface for the whole query graph: a planar
doubled-polygon host and outer-cofacial drawings of the two concrete
capped block species suffice for planar replacement. The separate
block cofacial certificates remain the graph-specific obligation. -/
theorem xzzFig3ReplacedGraph_planar_of_blocks [Fintype E]
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar)
    (hcycle : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock s))
    (hcross : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock t)) :
    (xzzFig3ReplacedGraph R s t).Planar := by
  let block := xzzCycleCrossBlock (E := E)
    (xzzFig3SBlock s) (xzzFig3SBlock t)
  change ((caiFuXZZDoublePolygon R).insertFamily block).Planar
  apply hhost.insertFamily block
  intro edge
  cases edge with
  | inl _ => exact hcross
  | inr _ => exact hcycle

end

end SymPlGH.Bridge
