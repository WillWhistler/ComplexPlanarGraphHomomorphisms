module

public import PlanarHom.PlanarityLRFullContourHeights
public import PlanarHom.PlanarityLRComponentPaddedTree

/-!
# Full contour ranks of actual selected-tree darts

Both directed sides of every selected tree edge in the computed component
occur in its unfiltered contour word. They therefore have distinct full
contour ranks alongside the non-tree port ranks.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph.Kasteleyn PlanarityLRDirect PlanarityLRRawConstraints
open PlanarityDepthFirstSearch

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length)) (bits : List Bool)

theorem componentTree_outward_mem_fullWord
    (e : componentTreeEdge g base) :
    typedOutward g e.val ∈ componentFullWord g hg bits base := by
  rw [mem_componentFullWord, dartHost_typedOutward]
  exact e.property.2.symm

theorem componentTree_reverse_mem_fullWord
    (e : componentTreeEdge g base) :
    reversePerm _ (typedOutward g e.val) ∈
      componentFullWord g hg bits base := by
  rw [mem_componentFullWord, dartHost_reverse_typedOutward]
  calc
    componentRoot g (dartHost g base) =
        componentRoot g (source g e.val.val) := e.property.2.symm
    _ = componentRoot g (target g e.val.val) :=
      tree_componentRoot g hg e.property.1

include hg
/-- The outward side of a selected tree edge occurs before its returning
side in the canonical root-first contour key order. -/
lemma componentTree_outward_key_lt_reverse
    (e : componentTreeEdge g base) :
    contourKey g bits (eraseDart (typedOutward g e.val)) <
      contourKey g bits
        (eraseDart (reversePerm _ (typedOutward g e.val))) := by
  simp only [erase_typedOutward, erase_reversePerm]
  unfold contourKey
  rw [PlanarityRotationCode.host_outward,
    PlanarityRotationCode.host_reverse_outward,
    visitTreeWord_tree_target g hg bits e.property.1]
  apply (List.lt_iff_lex_lt _ _).2
  simpa only [List.append_assoc, List.singleton_append] using
    List.Lex.append_left (· < ·) List.Lex.nil
      (visitTreeWord g bits (source g e.val.val) ++
        [localRank g bits (source g e.val.val)
          (PlanarityRotationCode.outward g e.val.val)])

theorem componentTree_outward_fullHeight_lt_reverse
    (e : componentTreeEdge g base) :
    componentFullHeight g hg bits base (typedOutward g e.val) <
      componentFullHeight g hg bits base
        (reversePerm _ (typedOutward g e.val)) :=
  componentFullHeight_strict g hg bits base
    (componentTree_outward_mem_fullWord g hg base bits e)
    (componentTree_reverse_mem_fullWord g hg base bits e)
    (componentTree_outward_key_lt_reverse g hg base bits e)

/-- The two actual sides of a selected tree edge have distinct full contour
ranks, even if the edge is incident with a degree-one vertex. -/
theorem componentTree_fullHeight_ne
    (e : componentTreeEdge g base) :
    componentFullHeight g hg bits base (typedOutward g e.val) ≠
      componentFullHeight g hg bits base
        (reversePerm _ (typedOutward g e.val)) := by
  intro h
  have hfirst := componentTree_outward_mem_fullWord g hg base bits e
  have hsecond := componentTree_reverse_mem_fullWord g hg base bits e
  have heq :
      (⟨typedOutward g e.val, hfirst⟩ :
        {a : Dart (Fin g.edges.length) //
          a ∈ componentFullWord g hg bits base}) =
      ⟨reversePerm _ (typedOutward g e.val), hsecond⟩ :=
    componentFullHeight_injective g hg bits base h
  have hraw := congrArg (fun a : {a : Dart (Fin g.edges.length) //
      a ∈ componentFullWord g hg bits base} => a.val) heq
  have hraw' : PlanarityRotationCode.reverse
      (eraseDart (typedOutward g e.val)) =
        eraseDart (typedOutward g e.val) := by
    simpa only [erase_reversePerm] using
      congrArg (eraseDart) hraw.symm
  exact PlanarityRotationCode.reverse_ne _ hraw'

/-- At a nonroot vertex, use the incoming side of its actual parent edge.
At the root, use the canonical first dart of the computed contour cycle. -/
def componentVertexAnchor (v : componentTreeVertex g base) :
    Dart (Fin g.edges.length) :=
  if h : 0 < height g v.val.val then
    reversePerm _ (typedOutward g
      ⟨parentEdge g v.val.val, parentEdge_lt g v.val.isLt h⟩)
  else componentContourStart g hg bits base

/-- The chosen dart is hosted at precisely the original component vertex. -/
theorem componentVertexAnchor_host
    (v : componentTreeVertex g base) :
    dartHost g (componentVertexAnchor g hg base bits v) = v.val.val := by
  by_cases h : 0 < height g v.val.val
  · have hp := parentEdge_tree g hg v.val.isLt h
    simp [componentVertexAnchor, h, dartHost_reverse_typedOutward,
      hp.2.1]
  · have hz : height g v.val.val = 0 := Nat.eq_zero_of_not_pos h
    have hstart := componentStart_isRootFirst g hg bits base
    have hs : height g
        (dartHost g (componentContourStart g hg bits base)) = 0 :=
      hstart.1
    have hstartRoot := componentStart_componentRoot g hg bits base
    have hsroot := componentRoot_eq_self g
      (dartHost_valid g hg (componentContourStart g hg bits base)) hs
    have hvroot := componentRoot_eq_self g v.val.isLt hz
    simp only [componentVertexAnchor, h, dite_false]
    calc
      dartHost g (componentContourStart g hg bits base) =
          componentRoot g
            (dartHost g (componentContourStart g hg bits base)) :=
        hsroot.symm
      _ = componentRoot g (dartHost g base) := hstartRoot
      _ = componentRoot g v.val.val := v.property.symm
      _ = v.val.val := hvroot

/-- Every vertex anchor is present in the component's full contour word. -/
theorem componentVertexAnchor_mem_fullWord
    (v : componentTreeVertex g base) :
    componentVertexAnchor g hg base bits v ∈
      componentFullWord g hg bits base := by
  rw [mem_componentFullWord, componentVertexAnchor_host]
  exact v.property.symm

theorem componentVertexAnchor_injective :
    Function.Injective (componentVertexAnchor g hg base bits) := by
  intro u v h
  have hhost := congrArg (dartHost g) h
  rw [componentVertexAnchor_host, componentVertexAnchor_host] at hhost
  exact Subtype.ext (Fin.ext hhost)

/-- Distinct original vertices have distinct full-contour anchor heights. -/
theorem componentVertexAnchor_height_injective :
    Function.Injective (fun v : componentTreeVertex g base =>
      componentFullHeight g hg bits base
        (componentVertexAnchor g hg base bits v)) := by
  intro u v h
  have hu := componentVertexAnchor_mem_fullWord g hg base bits u
  have hv := componentVertexAnchor_mem_fullWord g hg base bits v
  have hsub :
      (⟨componentVertexAnchor g hg base bits u, hu⟩ :
        {a : Dart (Fin g.edges.length) //
          a ∈ componentFullWord g hg bits base}) =
      ⟨componentVertexAnchor g hg base bits v, hv⟩ :=
    componentFullHeight_injective g hg bits base h
  have hraw : componentVertexAnchor g hg base bits u =
      componentVertexAnchor g hg base bits v :=
    congrArg (fun a : {a : Dart (Fin g.edges.length) //
      a ∈ componentFullWord g hg bits base} => a.val) hsub
  exact componentVertexAnchor_injective g hg base bits hraw

end PlanarHom.PlanarityLRRealization
