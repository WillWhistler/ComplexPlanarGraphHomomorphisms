module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeCircleAssembly
public import PlanarHom.OccurrenceKasteleynClippedRegions

/-!
# Use clipped skeleton rails for the native checkerboard

The skeleton has one edge per physical wire. A circle-clipped
drawing of this skeleton supplies the actual disjoint socket
disks and geometric connectors. The local cut orders identify
the specified operator order at each disk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Ends" => checkerboardNativeSocketEnds input success seed

/-- Orient every physical rail from its site to the signed or
trace coupon at the other end. -/
def checkerboardNativeRailSkeleton : MultiGraph Coupon Wire where
  src w := ((Ends).symm (w,false)).1
  dst w := ((Ends).symm (w,true)).1

local notation "Skeleton" => checkerboardNativeRailSkeleton input success seed

/-- The rail dart of a socket. -/
def checkerboardNativeSocketDart (c : Coupon) (p : Socket c) : Dart Wire :=
  let endName := Ends ⟨c,p⟩
  (endName.1,!endName.2)

/-- The socket dart of a coupon port is hosted at the coupon. -/
theorem checkerboardNativeSocketDart_host (c : Coupon) (p : Socket c) :
    ((Skeleton).dartPair (checkerboardNativeSocketDart input success seed c p)).1 = c := by
  let name := Ends ⟨c,p⟩
  have old := congrArg Sigma.fst ((Ends).symm_apply_apply ⟨c,p⟩)
  change ((Ends).symm name).1 = c at old
  have atBit (b : Bool) :
      ((Skeleton).dartPair (name.1,!b)).1 = ((Ends).symm (name.1,b)).1 := by
    cases b <;> rfl
  exact (atBit name.2).trans (congrArg (fun a => ((Ends).symm a).1) (Prod.eta name) |>.trans old)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (pieces : CheckerboardNativePieces input success seed R)
    {d : PolygonalDrawing (checkerboardNativeRailSkeleton input success seed)}
    {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (CheckerboardNativeWire input success) → Plane}
    {F : ∀ a, D.EndpointFan positive a (rays a)}
    (clip : CircleClipping F (ContinuousMap.id unitInterval))

private def line : C(unitInterval, unitInterval × unitInterval) :=
  ⟨fun t => (t,0),continuous_id.prodMk continuous_const⟩

end SymPlGH.Record
