module

public import PlanarHom.PlanarityLRVisitWordInjective
public import PlanarHom.PlanarityLRBranchKeySeparation
public import PlanarHom.NatWordPrefixOutsideOrder

/-!
# Separation of equal-depth DFS contour blocks

Distinct vertices at one DFS depth determine disjoint contour-key blocks.
An order comparison between one pair of darts in those blocks applies to
all other pairs in the same respective descendant subtrees.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRDirect

open Complexity PlanarityDepthFirstSearch PlanarityLRRawConstraints
open PlanarityRotationCode

theorem visitTreeWord_not_prefix_contourKey_of_disjoint_depth
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) {u v : ℕ} {a : Dart}
    (hu : u < g.vertices) (hv : v < g.vertices)
    (hr : componentRoot g u = componentRoot g v)
    (hd : height g u = height g v) (hne : u ≠ v)
    (ha : a.1 < g.edges.length)
    (hva : Desc g v (host g a)) :
    ¬(visitTreeWord g bits u).IsPrefix (contourKey g bits a) := by
  intro hp
  have hvprefix : (visitTreeWord g bits v).IsPrefix
      (contourKey g bits a) :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg ha) hva).trans (List.prefix_append _ _)
  have huv : (visitTreeWord g bits u).IsPrefix
      (visitTreeWord g bits v) :=
    List.prefix_of_prefix_length_le hp hvprefix (by simp [hd])
  have hdesc := (visitTreeWord_prefix_iff_desc g hg bits hu hv hr).mp huv
  exact hne (desc_eq_of_height_eq g hv hdesc hd)

/-- Contour-key order cannot reverse between two distinct equal-depth
descendant subtrees in the same DFS component. -/
theorem contourKey_disjoint_depth_blocks_order
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) {u v : ℕ} {a a' b b' : Dart}
    (hu : u < g.vertices) (hv : v < g.vertices)
    (hr : componentRoot g u = componentRoot g v)
    (hd : height g u = height g v) (hne : u ≠ v)
    (ha : a.1 < g.edges.length) (ha' : a'.1 < g.edges.length)
    (hb : b.1 < g.edges.length) (hb' : b'.1 < g.edges.length)
    (hua : Desc g u (host g a))
    (hua' : Desc g u (host g a'))
    (hvb : Desc g v (host g b))
    (hvb' : Desc g v (host g b'))
    (hab : contourKey g bits a < contourKey g bits b) :
    contourKey g bits a' < contourKey g bits b' := by
  have hpa : (visitTreeWord g bits u).IsPrefix (contourKey g bits a) :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg ha) hua).trans (List.prefix_append _ _)
  have hpa' : (visitTreeWord g bits u).IsPrefix (contourKey g bits a') :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg ha') hua').trans (List.prefix_append _ _)
  have hqb : (visitTreeWord g bits v).IsPrefix (contourKey g bits b) :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg hb) hvb).trans (List.prefix_append _ _)
  have hqb' : (visitTreeWord g bits v).IsPrefix (contourKey g bits b') :=
    (visitTreeWord_prefix_of_desc g bits
      (host_valid g hg hb') hvb').trans (List.prefix_append _ _)
  have hpb := visitTreeWord_not_prefix_contourKey_of_disjoint_depth
    g hg bits hu hv hr hd hne hb hvb
  have hqa' := visitTreeWord_not_prefix_contourKey_of_disjoint_depth
    g hg bits hv hu hr.symm hd.symm (Ne.symm hne) ha' hua'
  exact NatWordPrefix.disjoint_blocks_order hpa hpa' hqb hqb'
    hpb hqa' hab

end PlanarHom.PlanarityLRDirect
