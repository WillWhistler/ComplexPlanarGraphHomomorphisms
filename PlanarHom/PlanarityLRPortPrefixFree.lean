module

public import PlanarHom.PlanarityLRVisitWordInjective
public import PlanarHom.PlanarityLRWordSubtrees
public import PlanarHom.PlanarityLRBranchKeySeparation
public import PlanarHom.NatWordPrefixOutsideOrder

/-!
# Non-tree contour events do not prefix tree paths

This law applies to either directed side of a non-tree occurrence. At a
vertex where a tree path continues, the local rank of the non-tree dart
differs from the rank of the selected child-tree dart.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRDirect

open Complexity PlanarityDepthFirstSearch PlanarityLRRawConstraints
open PlanarityRotationCode
local instance portPrefixDartBEq : BEq Dart := instBEqOfDecidableEq

theorem portContourKey_not_prefix_visitTreeWord
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) {a : Dart} {v : ℕ}
    (ha : a.1 < g.edges.length) (hport : isTree g a.1 = false)
    (hv : v < g.vertices)
    (hr : componentRoot g (host g a) = componentRoot g v) :
    ¬(contourKey g bits a).IsPrefix (visitTreeWord g bits v) := by
  intro hp
  have hhost : host g a < g.vertices := host_valid g hg ha
  have hpre : (visitTreeWord g bits (host g a)).IsPrefix
      (visitTreeWord g bits v) :=
    (List.prefix_append _ _).trans hp
  rcases (visitTreeWord_prefix_iff_desc g hg bits hhost hv hr).mp
      hpre with heq | hanc
  · have hlen := hp.length_le
    simp only [contourKey, List.length_append, List.length_singleton,
      visitTreeWord_length, heq] at hlen
    omega
  · obtain ⟨w, hw, hpw, hwv, hwh⟩ :=
      exists_child_toward g hv hanc
    have hwpos : 0 < height g w := by omega
    have hwp : (visitTreeWord g bits w).IsPrefix
        (visitTreeWord g bits v) :=
      visitTreeWord_prefix_of_desc g bits hv hwv
    have heql : (contourKey g bits a).length =
        (visitTreeWord g bits w).length := by
      simp only [contourKey, List.length_append, List.length_singleton,
        visitTreeWord_length, hwh]
    have heqword :=
      (List.prefix_of_prefix_length_le hp hwp heql.le).eq_of_length heql
    rw [visitTreeWord_parent g bits hw hwpos, hpw] at heqword
    have hi : localRank g bits (host g a) a =
        localRank g bits (host g a)
          (outward g (parentEdge g w)) := by
      simpa only [contourKey, List.append_right_inj,
        List.singleton_inj] using heqword
    have hmem_a : a ∈ visitRow g bits (host g a) :=
      (mem_visitRow g hg bits hhost a).mpr ⟨ha, rfl⟩
    have hmem_tree : outward g (parentEdge g w) ∈
        visitRow g bits (host g a) :=
      (mem_visitRow g hg bits hhost _).mpr
        ⟨parentEdge_lt g hw hwpos, by
          rw [host_outward, (parentEdge_tree g hg hw hwpos).2.2, hpw]⟩
    have hdart : a = outward g (parentEdge g w) := by
      apply (List.idxOf_inj hmem_a).mp
      simpa only [localRank, rowIndex] using hi
    have htree := (parentEdge_tree g hg hw hwpos).1
    rw [hdart] at hport
    exact Bool.false_ne_true (hport.symm.trans htree)

/-- A port at a strictly shallower host cannot lie inside a deeper
vertex's contour-key prefix block. -/
theorem visitTreeWord_not_prefix_shallower_port
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) {u : ℕ} {c : Dart}
    (hu : u < g.vertices) (hc : c.1 < g.edges.length)
    (hport : isTree g c.1 = false)
    (hr : componentRoot g u = componentRoot g (host g c))
    (hdepth : height g (host g c) < height g u) :
    ¬(visitTreeWord g bits u).IsPrefix (contourKey g bits c) := by
  intro hp
  have hlen := hp.length_le
  have heqdepth : height g u = height g (host g c) + 1 := by
    simp only [visitTreeWord_length, contourKey, List.length_append,
      List.length_singleton] at hlen
    omega
  have heqlen : (visitTreeWord g bits u).length =
      (contourKey g bits c).length := by
    simp [contourKey, heqdepth]
  have heqword := hp.eq_of_length heqlen
  exact portContourKey_not_prefix_visitTreeWord g hg bits hc hport hu
    hr.symm (by rw [← heqword])

/-- Every dart in a deeper DFS subtree stays on the same side of a
shallower non-tree port in the literal contour order. -/
theorem contourKey_subtree_order_vs_shallower_port
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) {u : ℕ} {a b c : Dart}
    (hu : u < g.vertices)
    (ha : a.1 < g.edges.length) (hb : b.1 < g.edges.length)
    (hc : c.1 < g.edges.length)
    (hport : isTree g c.1 = false)
    (hr : componentRoot g u = componentRoot g (host g c))
    (hdepth : height g (host g c) < height g u)
    (hda : Desc g u (host g a))
    (hdb : Desc g u (host g b)) :
    (contourKey g bits a < contourKey g bits c ↔
      contourKey g bits b < contourKey g bits c) ∧
    (contourKey g bits c < contourKey g bits a ↔
      contourKey g bits c < contourKey g bits b) := by
  have hpa : (visitTreeWord g bits u).IsPrefix (contourKey g bits a) :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg ha) hda).trans (List.prefix_append _ _)
  have hpb : (visitTreeWord g bits u).IsPrefix (contourKey g bits b) :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg hb) hdb).trans (List.prefix_append _ _)
  have hpc := visitTreeWord_not_prefix_shallower_port
    g hg bits hu hc hport hr hdepth
  rcases NatWordPrefix.outside_order hpa hpb hpc with hleft | hright
  · exact ⟨⟨fun h => False.elim (not_lt_of_ge hleft.1.le h),
        fun h => False.elim (not_lt_of_ge hleft.2.le h)⟩,
      ⟨fun _ => hleft.2, fun _ => hleft.1⟩⟩
  · exact ⟨⟨fun _ => hright.2, fun _ => hright.1⟩,
      ⟨fun h => False.elim (not_lt_of_ge hright.1.le h),
        fun h => False.elim (not_lt_of_ge hright.2.le h)⟩⟩

end PlanarHom.PlanarityLRDirect
