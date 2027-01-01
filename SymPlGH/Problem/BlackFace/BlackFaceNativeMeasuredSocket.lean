module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWheelCollars
public import SymPlGH.Bridge.RotationWheelMeasuredOrder

/-!
# Measure the original sockets of a checkerboard coupon

The host darts of a compiled checkerboard row are precisely its
named sockets. At those names the measured wheel chart reads the
same circle height as the native connector endpoint.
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
local notation "Skeleton" => checkerboardNativeRailSkeleton input success seed

/-- The socket names are exactly the directed incidence fibre of
the original checkerboard coupon. -/
def checkerboardNativeHostSocket (c : Coupon) : Socket c ≃ HostDart Skeleton c :=
  Equiv.ofBijective (fun p => ⟨checkerboardNativeSocketDart input success seed c p,
    checkerboardNativeSocketDart_host input success seed c p⟩) (by
      constructor
      · intro p q equal
        have restore := congrArg (fun a : HostDart Skeleton c => (a.val.1,!a.val.2)) equal
        have names : Ends ⟨c,p⟩ = Ends ⟨c,q⟩ := by
          simpa only [checkerboardNativeSocketDart,Bool.not_not,Prod.eta] using restore
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((Ends).injective names)).2
      · intro a
        let p := (Ends).symm (a.val.1,!a.val.2)
        have same : checkerboardNativeSocketDart input success seed p.1 p.2 = a.val := by
          have restored := congrArg (fun name : Wire × Bool => (name.1,!name.2))
            ((Ends).apply_symm_apply (a.val.1,!a.val.2))
          simpa only [checkerboardNativeSocketDart,Bool.not_not,Prod.eta] using restored
        have owner : p.1 = c := (checkerboardNativeSocketDart_host input success seed p.1 p.2).symm.trans
          ((congrArg (fun a => ((Skeleton).dartPair a).1) same).trans a.property)
        rcases p with ⟨host,port⟩
        change host = c at owner
        subst host
        exact ⟨port,Subtype.ext same⟩)

/-- The host socket of a coupon port is its native socket dart. -/
@[simp] theorem checkerboardNativeHostSocket_val (c : Coupon) (p : Socket c) :
    (checkerboardNativeHostSocket input success seed c p).val =
      checkerboardNativeSocketDart input success seed c p := rfl

variable {d : PolygonalDrawing (graph (checkerboardNativeRotationRows input success seed))}
    {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge (CheckerboardNativeWire input success)) → Plane}
    {F : ∀ a, D.EndpointFan positive a (rays a)}

/-- A centre-spoke measurement is the height of the original
socket direction, at the actual pole of that coupon. -/
theorem checkerboardNativeMeasuredSocket_height (c : Coupon) (H : HostFanChart F (.inr c)) (p : Socket c) :
    measuredHeight Rows H (checkerboardNativeHostSocket input success seed c p) =
      height H.pole (checkerboardNativeWheelSocketDirection input success seed F c p) := by
  let spoke := centrePort Rows (checkerboardNativeHostSocket input success seed c p)
  have known := H.realizes spoke 0
  have canonical := height_realizes H.pole_circle (normalizedFan_circle F spoke.val 0) (H.gap spoke 0)
  have equal : ((0 : ℝ),(H.height spoke) 0) = (0,height H.pole (normalizedFan F spoke.val 0)) :=
    diskMap_injOn (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) (known.trans canonical.symm)
  exact congrArg Prod.snd equal

/-- The selected circle cut lies outside every literal spoke
used by the coupon. -/
theorem checkerboardNativeWheelSocket_avoidsPole (c : Coupon) (H : HostFanChart F (.inr c)) (p : Socket c) :
    checkerboardNativeWheelSocketDirection input success seed F c p ≠ H.pole :=
  H.gap (centrePort Rows (checkerboardNativeHostSocket input success seed c p)) 0

end SymPlGH.Record
