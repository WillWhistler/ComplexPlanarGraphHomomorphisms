module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacementDegree
public import SymPlGH.Problem.Planar.PlanarHomComparison

/-!
# Finite edge-occurrence graph code for XZZ queries

The literal replacement graph has finite, tagged vertex and edge types.
This module names each type by a finite ordinal and writes the ordered
endpoint list. The resulting graph code is incidence-equivalent to the
literal graph, including loops, parallel occurrences and isolates.

This is a semantic code bridge. A source-paid program that prints its
chosen finite enumeration and a planar drawing of every query graph
are separate obligations of the XZZ interpolation reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.Complexity

noncomputable section

variable {W T : Type} [Fintype W] [Fintype T]

/-- The explicit edge list under chosen finite vertex/edge numberings. -/
def xzzFiniteGraphCode (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) : GraphCode where
  vertices := Fintype.card W
  edges := List.ofFn (fun index : Fin (Fintype.card T) =>
    ((vertex (H.src (edge.symm index))).val,
      (vertex (H.dst (edge.symm index))).val))

/-- The finite graph code of a multigraph with enumerated vertices and edges is valid. -/
theorem xzzFiniteGraphCode_valid (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) :
    (xzzFiniteGraphCode H vertex edge).Valid := by
  intro pair hpair
  simp only [xzzFiniteGraphCode] at hpair ⊢
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hpair
  exact ⟨(vertex (H.src (edge.symm index))).isLt,
    (vertex (H.dst (edge.symm index))).isLt⟩

/-- The exact edge count is retained as the list length. -/
@[simp] theorem xzzFiniteGraphCode_edges_length (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) :
    (xzzFiniteGraphCode H vertex edge).edges.length = Fintype.card T := by
  simp [xzzFiniteGraphCode]

/-- Edge index cast from the chosen numbering into the literal list length. -/
def xzzFiniteGraphCodeEdgeEquiv (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) :
    T ≃ Fin (xzzFiniteGraphCode H vertex edge).edges.length :=
  edge.trans (finCongr (xzzFiniteGraphCode_edges_length H vertex edge).symm)

/-- Every endpoint in the public-length list is the corresponding endpoint
of the original tagged edge occurrence. -/
def xzzFiniteGraphCodeIncidenceEquiv (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) :
    IncidenceEquiv H
      ((xzzFiniteGraphCode H vertex edge).toMultiGraph
        (xzzFiniteGraphCode_valid H vertex edge)) where
  vertex := vertex
  edge := xzzFiniteGraphCodeEdgeEquiv H vertex edge
  src_eq t := by
    apply Fin.ext
    simp [xzzFiniteGraphCodeEdgeEquiv, xzzFiniteGraphCode,
      GraphCode.toMultiGraph]
    congr 3
    apply edge.injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    change ((edge.trans (finCongr
      (xzzFiniteGraphCode_edges_length H vertex edge).symm)) t).val =
      (edge t).val
    simp [Equiv.trans_apply, finCongr_apply]
  dst_eq t := by
    apply Fin.ext
    simp [xzzFiniteGraphCodeEdgeEquiv, xzzFiniteGraphCode,
      GraphCode.toMultiGraph]
    congr 3
    apply edge.injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    change ((edge.trans (finCongr
      (xzzFiniteGraphCode_edges_length H vertex edge).symm)) t).val =
      (edge t).val
    simp [Equiv.trans_apply, finCongr_apply]

/-- An actual drawing of the literal graph transports through the exact
finite numbering to the repository's public planar graph promise. -/
theorem xzzFiniteGraphCode_planarValid (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T))
    (hplane : H.Planar) :
    (xzzFiniteGraphCode H vertex edge).PlanarValid :=
  ⟨xzzFiniteGraphCode_valid H vertex edge,
    (xzzFiniteGraphCodeIncidenceEquiv H vertex edge).planar_iff.mp hplane⟩

/-- Reindexing preserves the vertex-cover predicate on every edge
occurrence, including loops and parallel occurrences. -/
theorem xzzGraphCover_incidence_iff
    {V E W F : Type} (G : MultiGraph V E) (H : MultiGraph W F)
    (i : IncidenceEquiv G H) (selected : V → Bool) :
    XzzGraphCover H (fun w => selected (i.vertex.symm w)) ↔
      XzzGraphCover G selected := by
  constructor
  · intro h edge
    have he := h (i.edge edge)
    simpa only [XzzGraphCover, i.src_eq, i.dst_eq,
      i.vertex.symm_apply_apply] using he
  · intro h edge
    have he := h (i.edge.symm edge)
    have hs := i.symm.src_eq edge
    have hd := i.symm.dst_eq edge
    change G.src (i.edge.symm edge) = i.vertex.symm (H.src edge) at hs
    change G.dst (i.edge.symm edge) = i.vertex.symm (H.dst edge) at hd
    change selected (i.vertex.symm (H.src edge)) = true ∨
      selected (i.vertex.symm (H.dst edge)) = true
    rw [← hs, ← hd]
    exact he

/-- The literal graph and its ordinal edge-list code have the same
number of vertex covers, without simplifying any parallel edges. -/
theorem xzzFiniteGraphCode_coverCard (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) :
    Nat.card {selected : Fin (Fintype.card W) → Bool //
      XzzGraphCover
        ((xzzFiniteGraphCode H vertex edge).toMultiGraph
          (xzzFiniteGraphCode_valid H vertex edge)) selected} =
      Nat.card {selected : W → Bool // XzzGraphCover H selected} := by
  let i := xzzFiniteGraphCodeIncidenceEquiv H vertex edge
  apply Nat.card_congr
  exact Equiv.subtypeEquiv
    (Equiv.arrowCongr i.vertex.symm (Equiv.refl Bool))
    (fun selected => (xzzGraphCover_incidence_iff _ H i.symm selected).symm)

end

end SymPlGH.Bridge
