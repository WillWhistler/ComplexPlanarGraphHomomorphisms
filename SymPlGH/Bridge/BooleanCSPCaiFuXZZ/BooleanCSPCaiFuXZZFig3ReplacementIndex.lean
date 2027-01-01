module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockIndex
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFiniteGraphCode

/-!
# Ordered global indices for the XZZ replacement graph

The old semantic graph code uses arbitrary finite enumerations.  Here an
index of the original edge type fixes an explicit order for the doubled
polygon vertices and the cross/cycle replacement blocks.  Every local
block uses the indices of `BooleanCSPCaiFuXZZFig3SBlockIndex`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity

/-- Number the private vertices of a capped block, excluding its two
exposed terminals. -/
def xzzFig3SBlockInternalIndex (n : ℕ) :
    XZZCapInternal (XZZFig3MainInternal n) ≃ Fin (16 + 12 * n) :=
  ((Equiv.sumCongr
      ((Equiv.sumCongr
        ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 2))).trans
          finProdFinEquiv)
        (xzzFig3MainInternalIndex n)).trans finSumFinEquiv)
      finTwoEquiv.symm).trans finSumFinEquiv).trans
    (finCongr (by omega))

/-- Original doubled cross-edge occurrences are indexed edge-major,
with the second copy index varying fastest. -/
def xzzFig3CrossOccurrenceIndex {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) : E × Fin 2 ≃ Fin (2 * m) :=
  ((Equiv.prodCongr edge (Equiv.refl (Fin 2))).trans
    finProdFinEquiv).trans (finCongr (by omega))

/-- Original cycle-edge occurrences are cross-edge-major, with the
orientation bit varying fastest. -/
def xzzFig3CycleOccurrenceIndex {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) : Dart (E × Fin 2) ≃ Fin (4 * m) :=
  ((Equiv.prodCongr (xzzFig3CrossOccurrenceIndex edge)
      finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by omega))

/-- The private vertices split into all cross blocks followed by all
cycle blocks, each block retaining its local capped-device order. -/
def xzzFig3ReplacementInternalIndex {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) :
    (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
      xzzCycleCrossInternal
        (XZZCapInternal (XZZFig3MainInternal s))
        (XZZCapInternal (XZZFig3MainInternal t)) e) ≃
      Fin (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s)) :=
  ((Equiv.sumSigmaDistrib _).trans
    (Equiv.sumCongr
      (Equiv.sigmaEquivProd (E × Fin 2)
        (XZZCapInternal (XZZFig3MainInternal t)))
      (Equiv.sigmaEquivProd (Dart (E × Fin 2))
        (XZZCapInternal (XZZFig3MainInternal s))))).trans
    ((Equiv.sumCongr
      ((Equiv.prodCongr (xzzFig3CrossOccurrenceIndex edge)
        (xzzFig3SBlockInternalIndex t)).trans finProdFinEquiv)
      ((Equiv.prodCongr (xzzFig3CycleOccurrenceIndex edge)
        (xzzFig3SBlockInternalIndex s)).trans finProdFinEquiv)).trans
      finSumFinEquiv)

/-- Explicit global vertex order: original doubled-polygon vertices,
then cross-block interiors, then cycle-block interiors. -/
def xzzFig3ReplacementVertexIndex {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) :
    (Dart (E × Fin 2) ⊕
      (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
        xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)) e)) ≃
      Fin (m * (100 + 48 * s + 24 * t)) :=
  ((Equiv.sumCongr (xzzFig3CycleOccurrenceIndex edge)
      (xzzFig3ReplacementInternalIndex edge s t)).trans
    finSumFinEquiv).trans (finCongr (by ring))

/-- Explicit global edge order: cross-block edges followed by
cycle-block edges, each in original-occurrence and local-device order. -/
def xzzFig3ReplacementEdgeIndex {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) :
    (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
      xzzCycleCrossBlockEdges
        (XZZCapEdges (XZZFig3MainEdges s))
        (XZZCapEdges (XZZFig3MainEdges t)) e) ≃
      Fin (m * (150 + 72 * s + 36 * t)) :=
  (((Equiv.sumSigmaDistrib _).trans
    (Equiv.sumCongr
      (Equiv.sigmaEquivProd (E × Fin 2)
        (XZZCapEdges (XZZFig3MainEdges t)))
      (Equiv.sigmaEquivProd (Dart (E × Fin 2))
        (XZZCapEdges (XZZFig3MainEdges s))))).trans
    ((Equiv.sumCongr
      ((Equiv.prodCongr (xzzFig3CrossOccurrenceIndex edge)
        (xzzFig3SBlockEdgeIndex t)).trans finProdFinEquiv)
      ((Equiv.prodCongr (xzzFig3CycleOccurrenceIndex edge)
        (xzzFig3SBlockEdgeIndex s)).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans (finCongr (by ring))

/-- The cross occurrence `(e, copy)` has index `2 * (edge e) + copy`. -/
theorem xzzFig3CrossOccurrenceIndex_val {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (e : E) (copy : Fin 2) :
    (xzzFig3CrossOccurrenceIndex edge (e, copy)).val =
      2 * (edge e).val + copy.val := by
  simp [xzzFig3CrossOccurrenceIndex, finProdFinEquiv_apply_val]
  omega

/-- The cycle occurrence `((e, copy), side)` of the replacement graph has global index `2 (2 e +
    copy) + side`, where `e` is the edge's index. -/
theorem xzzFig3CycleOccurrenceIndex_val {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (e : E) (copy : Fin 2) (side : Bool) :
    (xzzFig3CycleOccurrenceIndex edge ((e, copy), side)).val =
      2 * (2 * (edge e).val + copy.val) +
        (finTwoEquiv.symm side).val := by
  simp [xzzFig3CycleOccurrenceIndex, finProdFinEquiv_apply_val,
    xzzFig3CrossOccurrenceIndex_val]
  omega

/-- Every host vertex keeps its original doubled-cycle ordinal. -/
theorem xzzFig3ReplacementVertexIndex_host {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) (host : Dart (E × Fin 2)) :
    (xzzFig3ReplacementVertexIndex edge s t (.inl host)).val =
      (xzzFig3CycleOccurrenceIndex edge host).val := by
  simp [xzzFig3ReplacementVertexIndex]

/-- A private cross-block vertex is indexed by its original edge
occurrence, followed by its exact local capped-block index. -/
theorem xzzFig3ReplacementVertexIndex_cross {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) (cross : E × Fin 2)
    (inside : XZZCapInternal (XZZFig3MainInternal t)) :
    (xzzFig3ReplacementVertexIndex edge s t
      (.inr ⟨.inl cross, inside⟩)).val =
      4 * m + (xzzFig3CrossOccurrenceIndex edge cross).val *
        (16 + 12 * t) + (xzzFig3SBlockInternalIndex t inside).val := by
  change ((finSumFinEquiv : Fin (4 * m) ⊕
      Fin (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s)) ≃
      Fin (4 * m + (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s))))
      (Sum.inr ((finSumFinEquiv :
        Fin (2 * m * (16 + 12 * t)) ⊕ Fin (4 * m * (16 + 12 * s)) ≃
          Fin (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s)))
        (Sum.inl (finProdFinEquiv
          (xzzFig3CrossOccurrenceIndex edge cross,
            xzzFig3SBlockInternalIndex t inside)))))).val = _
  simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
    Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val]
  ring

/-- Cycle-block interiors follow all cross-block interiors. -/
theorem xzzFig3ReplacementVertexIndex_cycle {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ)
    (cycle : Dart (E × Fin 2))
    (inside : XZZCapInternal (XZZFig3MainInternal s)) :
    (xzzFig3ReplacementVertexIndex edge s t
      (.inr ⟨.inr cycle, inside⟩)).val =
      4 * m + 2 * m * (16 + 12 * t) +
        (xzzFig3CycleOccurrenceIndex edge cycle).val *
          (16 + 12 * s) + (xzzFig3SBlockInternalIndex s inside).val := by
  change ((finSumFinEquiv : Fin (4 * m) ⊕
      Fin (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s)) ≃
      Fin (4 * m + (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s))))
      (Sum.inr ((finSumFinEquiv :
        Fin (2 * m * (16 + 12 * t)) ⊕ Fin (4 * m * (16 + 12 * s)) ≃
          Fin (2 * m * (16 + 12 * t) + 4 * m * (16 + 12 * s)))
        (Sum.inr (finProdFinEquiv
          (xzzFig3CycleOccurrenceIndex edge cycle,
            xzzFig3SBlockInternalIndex s inside)))))).val = _
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd,
    finProdFinEquiv_apply_val]
  ring

/-- The first global edge block is the complete list of replaced
doubled cross edges. -/
theorem xzzFig3ReplacementEdgeIndex_cross {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ) (cross : E × Fin 2)
    (inside : XZZCapEdges (XZZFig3MainEdges t)) :
    (xzzFig3ReplacementEdgeIndex edge s t
      ⟨.inl cross, inside⟩).val =
      (xzzFig3CrossOccurrenceIndex edge cross).val *
        (25 + 18 * t) + (xzzFig3SBlockEdgeIndex t inside).val := by
  change ((finSumFinEquiv : Fin (2 * m * (25 + 18 * t)) ⊕
      Fin (4 * m * (25 + 18 * s)) ≃
      Fin (2 * m * (25 + 18 * t) + 4 * m * (25 + 18 * s)))
      (Sum.inl (finProdFinEquiv
        (xzzFig3CrossOccurrenceIndex edge cross,
          xzzFig3SBlockEdgeIndex t inside)))).val = _
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd,
    finProdFinEquiv_apply_val]
  ring

/-- Replaced cycle edges follow the cross block, with their orientation
and local device edge orders preserved. -/
theorem xzzFig3ReplacementEdgeIndex_cycle {E : Type} {m : ℕ}
    (edge : E ≃ Fin m) (s t : ℕ)
    (cycle : Dart (E × Fin 2))
    (inside : XZZCapEdges (XZZFig3MainEdges s)) :
    (xzzFig3ReplacementEdgeIndex edge s t
      ⟨.inr cycle, inside⟩).val =
      2 * m * (25 + 18 * t) +
        (xzzFig3CycleOccurrenceIndex edge cycle).val *
          (25 + 18 * s) + (xzzFig3SBlockEdgeIndex s inside).val := by
  change ((finSumFinEquiv : Fin (2 * m * (25 + 18 * t)) ⊕
      Fin (4 * m * (25 + 18 * s)) ≃
      Fin (2 * m * (25 + 18 * t) + 4 * m * (25 + 18 * s)))
      (Sum.inr (finProdFinEquiv
        (xzzFig3CycleOccurrenceIndex edge cycle,
          xzzFig3SBlockEdgeIndex s inside)))).val = _
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd,
    finProdFinEquiv_apply_val]
  ring

variable {V E : Type} [DecidableEq (Dart E)]
    {G : MultiGraph V E} [Fintype E]

/-- Deterministic vertex numbering from an edge enumeration of the
source graph, avoiding `Fintype.equivFin` on the large replaced graph. -/
def xzzFig3ReplacementVertexCardIndex
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    (Dart (E × Fin 2) ⊕
      (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
        xzzCycleCrossInternal
          (XZZCapInternal (XZZFig3MainInternal s))
          (XZZCapInternal (XZZFig3MainInternal t)) e)) ≃
      Fin (Fintype.card (Dart (E × Fin 2) ⊕
        (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
          xzzCycleCrossInternal
            (XZZCapInternal (XZZFig3MainInternal s))
            (XZZCapInternal (XZZFig3MainInternal t)) e))) :=
  (xzzFig3ReplacementVertexIndex edge s t).trans
    (finCongr (xzzFig3ReplacedGraph_vertex_card R s t).symm)

/-- Deterministic edge numbering in cross-block then cycle-block
order, preserving each physical device edge occurrence. -/
def xzzFig3ReplacementEdgeCardIndex
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
      xzzCycleCrossBlockEdges
        (XZZCapEdges (XZZFig3MainEdges s))
        (XZZCapEdges (XZZFig3MainEdges t)) e) ≃
      Fin (Fintype.card (Σ e : (E × Fin 2) ⊕ Dart (E × Fin 2),
        xzzCycleCrossBlockEdges
          (XZZCapEdges (XZZFig3MainEdges s))
          (XZZCapEdges (XZZFig3MainEdges t)) e)) :=
  (xzzFig3ReplacementEdgeIndex edge s t).trans
    (finCongr (xzzFig3ReplacedGraph_edge_card R s t).symm)

/-- The public endpoint-list code with fixed source-edge and local
device order. Its edge rows are fully determined by the two explicit
equivalences above. -/
noncomputable def xzzFig3ReplacementOrderedGraphCode
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) : GraphCode :=
  xzzFiniteGraphCode (xzzFig3ReplacedGraph R s t)
    (xzzFig3ReplacementVertexCardIndex edge R s t)
    (xzzFig3ReplacementEdgeCardIndex edge R s t)

/-- The ordered replacement graph code is valid. -/
theorem xzzFig3ReplacementOrderedGraphCode_valid
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    (xzzFig3ReplacementOrderedGraphCode edge R s t).Valid :=
  xzzFiniteGraphCode_valid _ _ _

/-- The ordered replacement graph code has `card E * (100 + 48 * s + 24 * t)` vertices. -/
theorem xzzFig3ReplacementOrderedGraphCode_vertexCount
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    (xzzFig3ReplacementOrderedGraphCode edge R s t).vertices =
      Fintype.card E * (100 + 48 * s + 24 * t) :=
  xzzFig3ReplacedGraph_vertex_card R s t

/-- The ordered replacement graph code has `card E * (150 + 72 * s + 36 * t)` edges. -/
theorem xzzFig3ReplacementOrderedGraphCode_edgeCount
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    (xzzFig3ReplacementOrderedGraphCode edge R s t).edges.length =
      Fintype.card E * (150 + 72 * s + 36 * t) := by
  exact (xzzFiniteGraphCode_edges_length _ _ _).trans
    (xzzFig3ReplacedGraph_edge_card R s t)

/-- The ordered replacement graph code has as many covers as the replaced graph. -/
theorem xzzFig3ReplacementOrderedGraphCode_coverCard
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    Nat.card {selected :
      Fin (xzzFig3ReplacementOrderedGraphCode edge R s t).vertices → Bool //
        XzzGraphCover
          ((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
            (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)) selected} =
      Nat.card {selected //
        XzzGraphCover (xzzFig3ReplacedGraph R s t) selected} :=
  xzzFiniteGraphCode_coverCard _ _ _

end SymPlGH.Bridge
