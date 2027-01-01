module

public import PlanarHom.PlanarityLRFullHeightKeyOrder
public import PlanarHom.PlanarityLRDisjointBranchOrder
public import PlanarHom.PlanarityLRPortPrefixFree

/-!
# Full-contour height order across DFS branch blocks

The lexicographic branch-block laws transfer to the numerical ranks of
the computed full contour word.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityDepthFirstSearch
open PlanarityRotationCode

theorem componentFullHeight_disjoint_depth_blocks_order
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {u v : ℕ} {a a' b b' : Dart (Fin g.edges.length)}
    (hu : u < g.vertices) (hv : v < g.vertices)
    (hr : componentRoot g u = componentRoot g v)
    (hd : height g u = height g v) (hne : u ≠ v)
    (hma : a ∈ componentFullWord g hg bits base)
    (hma' : a' ∈ componentFullWord g hg bits base)
    (hmb : b ∈ componentFullWord g hg bits base)
    (hmb' : b' ∈ componentFullWord g hg bits base)
    (hua : Desc g u (dartHost g a))
    (hua' : Desc g u (dartHost g a'))
    (hvb : Desc g v (dartHost g b))
    (hvb' : Desc g v (dartHost g b'))
    (hab : componentFullHeight g hg bits base a <
      componentFullHeight g hg bits base b) :
    componentFullHeight g hg bits base a' <
      componentFullHeight g hg bits base b' := by
  have hkey := (componentFullHeight_lt_iff_key_lt g hg bits base
    hma hmb).mp hab
  apply componentFullHeight_strict g hg bits base hma' hmb'
  exact contourKey_disjoint_depth_blocks_order g hg bits
    hu hv hr hd hne a.1.isLt a'.1.isLt b.1.isLt b'.1.isLt
    hua hua' hvb hvb' hkey

/-- Full contour ranks preserve either comparison with a shallower
non-tree port while the other dart moves within one deeper subtree. -/
theorem componentFullHeight_subtree_vs_shallower_port
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {u : ℕ} {a b c : Dart (Fin g.edges.length)}
    (hu : u < g.vertices)
    (hma : a ∈ componentFullWord g hg bits base)
    (hmb : b ∈ componentFullWord g hg bits base)
    (hmc : c ∈ componentFullWord g hg bits base)
    (hport : isTree g c.1.val = false)
    (hr : componentRoot g u = componentRoot g (dartHost g c))
    (hdepth : height g (dartHost g c) < height g u)
    (hda : Desc g u (dartHost g a))
    (hdb : Desc g u (dartHost g b)) :
    (componentFullHeight g hg bits base a <
        componentFullHeight g hg bits base c ↔
      componentFullHeight g hg bits base b <
        componentFullHeight g hg bits base c) ∧
    (componentFullHeight g hg bits base c <
        componentFullHeight g hg bits base a ↔
      componentFullHeight g hg bits base c <
        componentFullHeight g hg bits base b) := by
  have hport' : isTree g (eraseDart c).1 = false := hport
  have hr' : componentRoot g u =
      componentRoot g (PlanarityRotationCode.host g (eraseDart c)) := hr
  have hdepth' : height g (PlanarityRotationCode.host g (eraseDart c)) < height g u :=
    hdepth
  have hda' : Desc g u (PlanarityRotationCode.host g (eraseDart a)) := hda
  have hdb' : Desc g u (PlanarityRotationCode.host g (eraseDart b)) := hdb
  have hkey := contourKey_subtree_order_vs_shallower_port
    g hg bits hu a.1.isLt b.1.isLt c.1.isLt
    hport' hr' hdepth' hda' hdb'
  constructor
  · rw [componentFullHeight_lt_iff_key_lt g hg bits base hma hmc,
      componentFullHeight_lt_iff_key_lt g hg bits base hmb hmc]
    exact hkey.1
  · rw [componentFullHeight_lt_iff_key_lt g hg bits base hmc hma,
      componentFullHeight_lt_iff_key_lt g hg bits base hmc hmb]
    exact hkey.2

end PlanarHom.PlanarityLRRealization
