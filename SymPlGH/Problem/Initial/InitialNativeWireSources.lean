module

public import SymPlGH.Problem.Initial.InitialNativeRailEnds
public import SymPlGH.Problem.BlackFace.BlackFaceFineFaceFactors

/-!
# Original exterior sources on the checkerboard rails
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open PlanarHom MultiGraph Kasteleyn
open scoped Classical

variable (input : PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input)

local notation "G" => checkerboardNativeRailSkeleton input success seed
local notation "ends" => checkerboardNativeSocketEnds input success seed
local notation "wires" => CheckerboardNativeWire input success

private theorem siteSlot_src (v : PublicExteriorSite input) (p : CheckerboardSiteRailSlot input v) :
    (G).src (checkerboardSiteSlotWire input success v p) = .inl v := by
  have numbered : (ends) ⟨.inl v,p⟩ = (checkerboardSiteSlotWire input success v p,false) :=
    Prod.ext (checkerboardNativeSocketEnds_wire input success seed (.inl v) p)
      (checkerboardNativeSocketEnds_site input success seed v p)
  change ((ends).symm (checkerboardSiteSlotWire input success v p,false)).1 = _
  rw [← numbered,Equiv.symm_apply_apply]

/-- Both physical columns of a black visit start at the exterior
site of that exact black dart. -/
theorem checkerboardNativeHostRail_src (dart : PublicBlackDart input) (k : Fin 2) :
    (G).src (.inr (dart,k)) = .inl (publicBlockFaceHost input dart.val) := by
  let leaves := checkerboardSiteLeafDarts input
  let p := leaves.symm dart
  have eq : checkerboardSiteSlotWire input success p.1 (.inr (p.2,k)) = (.inr (dart,k) : wires) :=
    congrArg (fun a => Sum.inr (a,k)) (leaves.apply_symm_apply dart)
  exact (congrArg (G).src eq).symm.trans (siteSlot_src input success seed p.1 (.inr (p.2,k)))

local notation "width" => checkerboardNativeFaceWidth input seed
local notation "Face" => CheckerboardNativeFace input seed

attribute [local irreducible] MapCode.orbitPortList numberedCheckerboardProgram otherBlackFaceRoots
  publicExteriorRawShapeProgram

/-- Index every black corner once across the entire native trace
roster, including the selected trace. -/
def checkerboardNativeTraceCorners : ((f : Face) × Fin ((width) f)) ≃ PublicBlackDart input :=
  (checkerboardFineFaceVisits input success seed).trans (checkerboardFineLeafCorners input success seed)

end SymPlGH.Record
