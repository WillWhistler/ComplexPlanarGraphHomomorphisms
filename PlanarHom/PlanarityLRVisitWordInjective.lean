module

public import PlanarHom.PlanarityLRVisitWordRelabel
public import PlanarHom.StateWordRelabelInjective
public import PlanarHom.PlanarityLRTreeWords

/-!
# Injectivity of full-contour visit words

The local row ranks strictly relabel the selected-tree edge ranks. Within
one DFS component, a visit word therefore determines its tree vertex.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRDirect

open Complexity PlanarityDepthFirstSearch PlanarityLRRawConstraints
open StateWordRelabel

@[simp] theorem visitTreeWord_length (g : MixedCode)
    (bits : List Bool) (v : ℕ) :
    (visitTreeWord g bits v).length = height g v := by
  simp [visitTreeWord]

theorem visitTreeWord_injective (g : MixedCode) {bt ut : ℕ}
    (hg : g.Valid bt ut) (bits : List Bool) {u v : ℕ}
    (hu : u < g.vertices) (hv : v < g.vertices)
    (hr : componentRoot g u = componentRoot g v)
    (he : visitTreeWord g bits u = visitTreeWord g bits v) :
    u = v := by
  have hs := treeWord_relabel_spec g hg bits hu
  have ht := treeWord_relabel_spec g hg bits hv
  have hw : treeWord g bits u = treeWord g bits v := by
    apply relabel_injective_on_valid (rankBound g bits)
      (rankCode g bits) (rankStep g bits)
      (rankCode_strict g hg bits) (componentRoot g u) hs.1
    · simpa only [hr] using ht.1
    · rw [hs.2.2, hr]
      exact he.trans ht.2.2.symm
  exact treeWord_injective g hg bits hu hv hr hw

/-- In one DFS component, the full-contour word of a vertex is a prefix
of another vertex's word exactly for ancestor pairs. -/
theorem visitTreeWord_prefix_iff_desc (g : MixedCode) {bt ut : ℕ}
    (hg : g.Valid bt ut) (bits : List Bool) {u v : ℕ}
    (hu : u < g.vertices) (hv : v < g.vertices)
    (hr : componentRoot g u = componentRoot g v) :
    (visitTreeWord g bits u).IsPrefix (visitTreeWord g bits v) ↔
      Desc g u v := by
  have hs := treeWord_relabel_spec g hg bits hu
  have ht := treeWord_relabel_spec g hg bits hv
  have hpre := relabel_prefix_iff (rankBound g bits)
    (rankCode g bits) (rankStep g bits) (rankCode_strict g hg bits)
    (componentRoot g u) hs.1 (by simpa only [hr] using ht.1)
  rw [hs.2.2] at hpre
  rw [hr, ht.2.2] at hpre
  exact hpre.trans (treeWord_prefix_iff_desc g hg bits hu hv hr)

end PlanarHom.PlanarityLRDirect
