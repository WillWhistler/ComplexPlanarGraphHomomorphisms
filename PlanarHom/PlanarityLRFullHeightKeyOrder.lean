module

public import PlanarHom.PlanarityLRFullContourHeights

/-!
# Contour height and key order

On the full component contour, literal index ranks and lexicographic
contour keys have the same strict order.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph.Kasteleyn PlanarityLRDirect

theorem componentFullHeight_lt_iff_key_lt
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (bits : List Bool) (base : Dart (Fin g.edges.length))
    {p q : Dart (Fin g.edges.length)}
    (hp : p ∈ componentFullWord g hg bits base)
    (hq : q ∈ componentFullWord g hg bits base) :
    componentFullHeight g hg bits base p <
        componentFullHeight g hg bits base q ↔
      contourKey g bits (eraseDart p) <
        contourKey g bits (eraseDart q) := by
  constructor
  · intro hheight
    have hindex :
        (componentFullWord g hg bits base).idxOf p <
          (componentFullWord g hg bits base).idxOf q := by
      change (((componentFullWord g hg bits base).idxOf p : ℕ) : ℝ) <
        (((componentFullWord g hg bits base).idxOf q : ℕ) : ℝ) at hheight
      exact Nat.cast_lt.mp hheight
    have hi := List.idxOf_lt_length_iff.mpr hp
    have hj := List.idxOf_lt_length_iff.mpr hq
    have hsort := List.pairwise_iff_getElem.mp
      (componentFullWord_key_sorted g hg bits base)
      _ _ hi hj hindex
    simpa only [List.getElem_idxOf] using hsort
  · exact componentFullHeight_strict g hg bits base hp hq

end PlanarHom.PlanarityLRRealization
