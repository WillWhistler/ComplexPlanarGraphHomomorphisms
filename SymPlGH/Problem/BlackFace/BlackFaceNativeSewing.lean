module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeCouponOrder

/-!
# Simultaneously place the original checkerboard coupons

Once all literal coupon words read their compiled rotations, one
wheel drawing supplies the cut and connectors for every coupon.
Reindexing the drawings at those cuts preserves the sewn graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.CirclePoleChart
open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Bridge.RotationWheel
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Rows" => checkerboardNativeRotationRows input success seed

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (pieces : CheckerboardNativePieces input success seed R)

/-- All native graph rows and port incidences survive changing
local boundary traversals, as the literal marked input is unchanged. -/
theorem checkerboardNativeSeamGraph_reindex
    (e : ∀ c : Coupon, Equiv.Perm (Fin (pieces c).width))
    (ordered : ∀ c, (pieces c).gadget.input.graph.HasOrderedBoundary
      ((e c).toEmbedding.trans (pieces c).gadget.ports)) :
    checkerboardNativeSeamGraph input success seed R (fun c => (pieces c).reindex (e c) (ordered c)) =
      checkerboardNativeSeamGraph input success seed R pieces := by
  unfold checkerboardNativeSeamGraph
  congr 1
  funext c
  exact (pieces c).reindex_ports (e c) (ordered c)

/-- A single clipped wheel places all the literal native pieces,
including isolated nullary sites. -/
theorem checkerboardNativeCompatibleDrawings_of_rotations
    (reads : ∀ c : Coupon, CheckerboardNativePieceReadsRotation input success seed c (pieces c)) :
    Nonempty (checkerboardNativeSeamGraph input success seed R pieces).CompatibleDrawings := by
  obtain ⟨d,D,rays,F,clip,charts,_⟩ := exists_labelled_clipping Rows
    (checkerboardNativeRotationRows_zero input success seed)
  have fit (c : Coupon) := checkerboardNativePiece_exists_cut_order input success seed c (pieces c)
    clip (charts (.inr c)) (reads c)
  let e (c : Coupon) := Classical.choose (fit c)
  let ordered (c : Coupon) := Classical.choose (Classical.choose_spec (fit c))
  let placed : CheckerboardNativePieces input success seed R := fun c => (pieces c).reindex (e c) (ordered c)
  have increasing (c : Coupon) : StrictMono (fun i =>
      height (charts (.inr c)).pole (checkerboardNativeWheelSocketDirection input success seed F c ((placed c).order i))) :=
    Classical.choose_spec (Classical.choose_spec (fit c))
  let collars := CheckerboardNativeCircleCollars.ofWheelClipping input success seed clip placed
    (fun c => (charts (.inr c)).pole) (fun c => (charts (.inr c)).pole_circle)
    (fun c p => checkerboardNativeWheelSocket_avoidsPole input success seed c (charts (.inr c)) p)
    increasing
  have actual := checkerboard_native_compatible_drawings input success seed placed collars
  exact checkerboardNativeSeamGraph_reindex input success seed pieces e ordered ▸ actual

end SymPlGH.Record
