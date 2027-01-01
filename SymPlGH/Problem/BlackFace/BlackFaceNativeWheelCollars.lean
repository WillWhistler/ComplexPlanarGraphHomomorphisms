module

public import SymPlGH.Bridge.RotationWheelConnectorPaths
public import SymPlGH.Problem.BlackFace.BlackFaceNativeRotationRows

/-!
# Native checkerboard connectors in the clipped wheel

The source and target of each rail are the literal numbered
checkerboard sockets. Its geometric connector follows the
corresponding original wheel edge. The chosen cut orders of
local coupons can be supplied independently of the connectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Bridge.RotationWheel
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Rows" => checkerboardNativeRotationRows input success seed

/-- The centre spoke at the original typed socket of a native
site, signed-edge coupon or trace coupon. -/
def checkerboardNativeWheelSocket (c : Coupon) (p : Socket c) : Dart (Edge Wire) :=
  spokeCenter (checkerboardNativeSocketDart input success seed c p)

/-- The spoke at a numbered end points out of the disk of the
original coupon carrying that end. -/
theorem checkerboardNativeWheelSocket_host (c : Coupon) (p : Socket c) :
    ((graph Rows).dartPair (checkerboardNativeWheelSocket input success seed c p)).1 = .inr c :=
  congrArg Sum.inr (checkerboardNativeSocketDart_host input success seed c p)

private theorem native_socket_at_end (w : Wire) (bit : Bool) :
    let p := (Ends).symm (w,bit)
    checkerboardNativeSocketDart input success seed p.1 p.2 = (w,!bit) := by
  intro p
  exact congrArg (fun name : Wire × Bool => (name.1,!name.2)) ((Ends).apply_symm_apply (w,bit))

variable {d : PolygonalDrawing (graph (checkerboardNativeRotationRows input success seed))}
    {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge (CheckerboardNativeWire input success)) → Plane}
    {F : ∀ a, D.EndpointFan positive a (rays a)}
    (clip : CircleClipping F (ContinuousMap.id unitInterval))

/-- Measure the prescribed socket by its own centre spoke. -/
def checkerboardNativeWheelSocketDirection
    (fans : ∀ a, D.EndpointFan positive a (rays a)) (c : Coupon) (p : Socket c) : Plane :=
  normalizedFan fans (checkerboardNativeWheelSocket input success seed c p) 0

/-- At either wire end the connector stops at the literal socket
of the corresponding coupon, using that spoke's circle direction. -/
theorem checkerboardNativeWheelRail_endPoint (w : Wire) (bit : Bool) :
    let p := (Ends).symm (w,bit)
    railPath Rows clip w (if bit then 1 else 0) =
      MultiGraph.placeInBall (d.drawing.point (.inr p.1)) clip.radius
        (checkerboardNativeWheelSocketDirection input success seed F p.1 p.2) := by
  intro p
  let socket := checkerboardNativeWheelSocket input success seed p.1 p.2
  have named : socket = spokeCenter (w,!bit) :=
    congrArg spokeCenter (native_socket_at_end input success seed w bit)
  have reached : railPath Rows clip w (if bit then 1 else 0) = clip.port socket 0 := by
    rw [named]
    cases bit
    · exact (railPath Rows clip w).source
    · exact (railPath Rows clip w).target
  calc
    _ = clip.port socket 0 := reached
    _ = MultiGraph.placeInBall (d.drawing.point ((graph Rows).dartPair socket).1) clip.radius
        (checkerboardNativeWheelSocketDirection input success seed F p.1 p.2) := clip.port_formula socket 0
    _ = _ := congrArg (fun v => MultiGraph.placeInBall (d.drawing.point v) clip.radius
        (checkerboardNativeWheelSocketDirection input success seed F p.1 p.2))
      (checkerboardNativeWheelSocket_host input success seed p.1 p.2)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (pieces : CheckerboardNativePieces input success seed R)

/-- Place the exact native seams in the clipped wheel using the
supplied cut of each local ordered gadget. -/
def CheckerboardNativeCircleCollars.ofWheelClipping
    (pole : Coupon → Plane) (unit : ∀ c, rayLength (pole c) = 1)
    (gap : ∀ c p, checkerboardNativeWheelSocketDirection input success seed F c p ≠ pole c)
    (ordered : ∀ c, StrictMono (fun i : Fin (pieces c).width =>
      height (pole c) (checkerboardNativeWheelSocketDirection input success seed F c ((pieces c).order i)))) :
    CheckerboardNativeCircleCollars input success seed pieces where
  center c := d.drawing.point (.inr c)
  radius _ := clip.radius
  positive _ := clip.radius_pos
  disjoint c d apart := clip.disks_disjoint (.inr c) (.inr d) (fun eq => apart (Sum.inr.inj eq))
  pole := pole
  unitPole := unit
  direction := checkerboardNativeWheelSocketDirection input success seed F
  unitDirection c p := normalizedFan_circle F (checkerboardNativeWheelSocket input success seed c p) 0
  cutFree := gap
  contourOrder := ordered
  connector w := (railPath Rows clip w).toContinuousMap
  endPoint := checkerboardNativeWheelRail_endPoint input success seed clip
  connectorInteriors w z s t _ _ same := by
    change railPath Rows clip w s = railPath Rows clip z t at same
    exact railPath_joint_injective Rows clip (e := w) (f := z) (s := s) (t := t) same
  exterior w t inside c := by
    change ¬ rayLength (railPath Rows clip w t-d.drawing.point (.inr c)) ≤ clip.radius
    exact not_le_of_gt (railPath_outside Rows clip w c t inside)

end SymPlGH.Record
