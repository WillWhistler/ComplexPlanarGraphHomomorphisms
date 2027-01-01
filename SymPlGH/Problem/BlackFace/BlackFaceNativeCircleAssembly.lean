module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketChart
public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly
public import SymPlGH.Problem.Ordered.OrderedCirclePlacement

/-!
# Place the actual ordered checkerboard coupons

Disjoint site, signed-edge and face disks carry the actual
ordered gadgets. The original socket names select the two
points of each connector. Nullary pieces occupy their own
disks and contribute no connector ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.OrderedPortDrawing (radialDisc)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)
    (pieces : CheckerboardNativePieces input success seed R)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Sewing" => checkerboardNativeSeamGraph input success seed R pieces

private theorem socket_tag (c : Coupon) (p : Socket c) :
    (Ends ⟨c,p⟩).2 = c.isRight := by
  rcases c with v | (edge | face)
  · exact checkerboardNativeSocketEnds_site input success seed v p
  · rfl
  · rfl

/-- The native seam map is injective. -/
theorem checkerboardNativeSeam_injective (c : Coupon) :
    Function.Injective ((Sewing).seam c) := by
  intro p q equal
  have names : Ends ⟨c,p⟩ = Ends ⟨c,q⟩ := Prod.ext
    ((checkerboardNativeSocketEnds_wire input success seed c p).trans
      (equal.trans (checkerboardNativeSocketEnds_wire input success seed c q).symm))
    ((socket_tag input success seed c p).trans (socket_tag input success seed c q).symm)
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((Ends).injective names)).2

/-- A geometric collar specifies the literal boundary directions
and the exterior connectors, before any local gadget is placed. -/
structure CheckerboardNativeCircleCollars where
  center : Coupon → Plane
  radius : Coupon → ℝ
  positive : ∀ c, 0 < radius c
  disjoint : ∀ c d, c ≠ d → Disjoint (radialDisc (center c) (radius c))
    (radialDisc (center d) (radius d))
  pole : Coupon → Plane
  unitPole : ∀ c, rayLength (pole c) = 1
  direction : ∀ c, Socket c → Plane
  unitDirection : ∀ c p, rayLength (direction c p) = 1
  cutFree : ∀ c p, direction c p ≠ pole c
  contourOrder : ∀ c, StrictMono (fun i : Fin (pieces c).width =>
    height (pole c) (direction c ((pieces c).order i)))
  connector : Wire → C(unitInterval,Plane)
  endPoint : ∀ w bit,
    let p := (Ends).symm (w,bit)
    connector w (if bit then 1 else 0) =
      MultiGraph.placeInBall (center p.1) (radius p.1) (direction p.1 p.2)
  connectorInteriors : ∀ w z s t, Inside s → Inside t →
    connector w s = connector z t → w = z ∧ s = t
  exterior : ∀ w t, Inside t → ∀ c, connector w t ∉ radialDisc (center c) (radius c)

variable (L : CheckerboardNativeCircleCollars input success seed pieces)

private def localOrdered (c : Coupon) :
    OrderedPortDrawing ((Sewing).localGraph c) (pieces c).gadget.ports :=
  let h := (pieces c).gadget.ordered
  ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2.1,(Classical.choose_spec h).2.2.2⟩

theorem BlackFaceNativeCircleAssembly.localPlacement (c : Coupon) :
    ∃ H : PlaneDrawing ((Sewing).localGraph c),
      (∀ v, H.point v ∈ radialDisc (L.center c) (L.radius c)) ∧
      (∀ e t, Inside t → rayLength (H.curve e t - L.center c) < L.radius c) ∧
      ∀ p : Socket c, H.point ((Sewing).ports c p) =
        MultiGraph.placeInBall (L.center c) (L.radius c) (L.direction c p) := by
  obtain ⟨D,vertices,curves,ports⟩ := (localOrdered input success seed pieces c).exists_placed_on_circle
    (L.center c) (L.pole c) (L.positive c) (L.unitPole c) (L.direction c ∘ (pieces c).order)
    (fun i => L.unitDirection c ((pieces c).order i)) (fun i => L.cutFree c ((pieces c).order i))
    (L.contourOrder c)
  refine ⟨D,vertices,curves,fun p => ?_⟩
  let k := (pieces c).order.symm p
  have same : (pieces c).order k = p := (pieces c).order.apply_symm_apply p
  exact (ports k).trans (congrArg (fun p => MultiGraph.placeInBall
    (L.center c) (L.radius c) (L.direction c p)) same)
open BlackFaceNativeCircleAssembly

/-- The placement of the coupons in discs around their centres. -/
def checkerboardNativeConnectorPlacement : (Sewing).ConnectorPlacement Ends where
  region c := radialDisc (L.center c) (L.radius c)
  separated := L.disjoint
  piece c := Classical.choose (localPlacement input success seed pieces L c)
  points c := (Classical.choose_spec (localPlacement input success seed pieces L c)).1
  interiors c e t h := ((Classical.choose_spec (localPlacement input success seed pieces L c)).2.1 e t h).le
  connector := L.connector
  endsAt w bit :=
    let p := (Ends).symm (w,bit)
    (L.endPoint w bit).trans
      (((Classical.choose_spec (localPlacement input success seed pieces L p.1)).2.2 p.2).symm)
  separate_connectors := L.connectorInteriors
  avoid_pieces := L.exterior

include L in
/-- Use the literal marked pieces throughout the global sewing. -/
theorem checkerboard_native_compatible_drawings : Nonempty (Sewing).CompatibleDrawings :=
  (Sewing).compatibleDrawings_of_connectorPlacement Ends
    (checkerboardNativeConnectorPlacement input success seed pieces L)
    (checkerboardNativeSocketEnds_wire input success seed)
    (checkerboardNativeSeam_injective input success seed pieces)

end SymPlGH.Record
