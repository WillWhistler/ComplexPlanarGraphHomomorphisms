module

public import SymPlGH.Problem.Measured.MeasuredGroupedOldPorts
public import SymPlGH.Problem.Native.NativeOriginalComponents

/-!
# Black trace ports on the original common entrance atlas

The complete reversed trace word reads the retained incoming
host halves in the positive measured exchanged rotation. Each
position preserves its original black visit and rail number.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted NativeSourceOneRoster
open SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable (input : TwoSorted.PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input) (f : CheckerboardNativeFace input seed)

local notation "width" => checkerboardNativeFaceWidth input seed f
local notation "G" => checkerboardNativeRailSkeleton input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "face" => (Sum.inr (.inr f) : CheckerboardNativeCoupon input success seed)
local notation "order" => (Fin.revPerm.trans finProdFinEquiv.symm : Fin (width*2) ≃ Fin width × Fin 2)

/-- The actual original trace's ordered sockets use their retained
halves on the subdivided native entrance graph. -/
def initialNativeTraceCoarseCaps :
    Fin width × Fin 2 ≃ {a : Dart (Wire × Bool) // ((G).subdivide.dartPair a).1 = .inl face} :=
  finProdFinEquiv.trans ((order).trans
    ((checkerboardNativeHostSocket input success seed face).trans ((G).subdivideOriginalDartEquiv face).symm))

/-- Both rails keep their original black visit and the concrete
incoming half at the trace plate. -/
theorem initialNativeTraceCoarseCaps_name (i : Fin (width*2)) :
    let p := (order) i
    (initialNativeTraceCoarseCaps input success seed f (finProdFinEquiv.symm i)).val.1 =
      (.inr (publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f p.1), p.2),
          true) := by
  intro p
  let caps := initialNativeTraceCoarseCaps input success seed f
  let old := (G).subdivideOriginalDartEquiv face
  let socket := checkerboardNativeHostSocket input success seed face
  have read : caps (finProdFinEquiv.symm i) = old.symm (socket p) := by
    change old.symm (socket ((order) (finProdFinEquiv (finProdFinEquiv.symm i)))) = _
    rw [Equiv.apply_symm_apply]
  rw [read]
  change ((checkerboardNativeSocketDart input success seed face p).1,true) = _
  exact congrArg (fun a => (a,true)) (checkerboardNativeSocketEnds_wire input success seed face p)

end SymPlGH.Record
