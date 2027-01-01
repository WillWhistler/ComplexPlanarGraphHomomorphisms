module

public import SymPlGH.Problem.Initial.InitialNativeSiteArmCount
public import SymPlGH.Problem.Initial.InitialRightSiteCapNames
public import SymPlGH.Problem.Initial.InitialRightOutgoingRibbons

/-!
# Original site triples on either shore

The reversed printed arm row and the exchanged leaf pairing
enumerate the same original cap as the native rotation, with one
signed rail and two physical host rails in each triple.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted
open PlanarHom MultiGraph Kasteleyn
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable (input : TwoSorted.PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

local notation "map" => publicBlockFaceMap input

theorem InitialNativeSitePorts.originalWell : (map).WellFormed :=
  let g := input.toOrdinaryInput
  (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1
open InitialNativeSitePorts

variable (seed : PublicBlackDart input) (v : PublicExteriorSite input)

variable (n : ℕ) (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)

local notation "G" => checkerboardNativeRailSkeleton input success seed
local notation "site" => (Sum.inl v : CheckerboardNativeCoupon input success seed)
local notation "Wire" => CheckerboardNativeWire input success
def InitialNativeSitePorts.armOrder : Fin (n+1) ≃ CheckerboardPrintedArms input v :=
  checkerboardReversedSiteArmOrder input (originalWell input) success v n count

def InitialNativeSitePorts.siteWord : Fin (checkerboardSiteArity n) ≃ CheckerboardSiteRailSlot input v :=
  checkerboardNativeExchangedSiteWord input (originalWell input) success seed v n count
      (armOrder input success v n count)

/-- The actual subdivided original cap sockets at a site, in
positive printed triple order. -/
def initialNativeSiteCoarseCaps :
    Fin (n+1) × Fin 3 ≃ {a : Dart (Wire × Bool) // ((G).subdivide.dartPair a).1 = .inl site} :=
  (checkerboardSiteTripleIndex n).trans
    ((siteWord input success seed v n count).trans ((checkerboardNativeHostSocket input success seed site).trans
      ((G).subdivideOriginalDartEquiv site).symm))

/-- The original directed signed ribbon at the first slot of a triple. -/
def initialNativeSiteSignedRail (j : Fin (n+1)) : PublicNegativeEdge input success × Bool :=
  (checkerboardSignedArmWires input success).symm ⟨v,(armOrder input success v n count) j⟩

/-- The paired host visit retains its exact old black dart and the
primal or dual rail number at that visit. -/
def initialNativeSiteHostRail (j : Fin (n+1)) (k : Fin 2) : PublicBlackDart input × Fin 2 :=
  (checkerboardSiteLeafDarts input ⟨v, checkerboardExchangedSiteLeafPair input success seed v (originalWell input)
      ((armOrder input success v n count) j)⟩, k)

private theorem capWord_half (a : CheckerboardSiteRailSlot input v) :
    (subdivideOriginalArm (checkerboardNativeSocketDart input success seed site a)).1 =
      (checkerboardSiteSlotWire input success v a,false) := by
  have edge := checkerboardNativeSocketEnds_wire input success seed site a
  change ((checkerboardNativeSocketDart input success seed site a).1,false) = _
  exact congrArg (fun e => (e,false)) edge

/-- All original site caps are at the source end of their old
signed or physical host ribbons. -/
theorem initialNativeSiteCoarseCaps_direction (p : Fin (n+1) × Fin 3) :
    (initialNativeSiteCoarseCaps input success seed v n count p).val.2 = true := by
  change (checkerboardNativeSocketDart input success seed site
    ((siteWord input success seed v n count) (checkerboardSiteTripleIndex n p))).2 = true
  rw [checkerboardNativeSocketDart]
  dsimp only
  rw [checkerboardNativeSocketEnds_site]
  rfl

/-- The first socket of each positive triple lies on its literal
old signed carrier, at the retained original site end. -/
theorem initialNativeSiteCoarseCaps_signed (j : Fin (n+1)) :
    (initialNativeSiteCoarseCaps input success seed v n count (j,0)).val.1 =
      (.inl (initialNativeSiteSignedRail input success v n count j),false) := by
  change (subdivideOriginalArm (checkerboardNativeSocketDart input success seed site
    ((siteWord input success seed v n count) (checkerboardSiteTripleIndex n (j,0))))).1 = _
  rw [siteWord,checkerboardNativeExchangedSiteWord_arm,capWord_half]
  rfl

/-- The next two sockets retain both original rails of the paired
black visit, with their physical order. -/
theorem initialNativeSiteCoarseCaps_host (j : Fin (n+1)) (k : Fin 2) :
    (initialNativeSiteCoarseCaps input success seed v n count (j,k.succ)).val.1 =
      (.inr (initialNativeSiteHostRail input success seed v n count j k),false) := by
  change (subdivideOriginalArm (checkerboardNativeSocketDart input success seed site
    ((siteWord input success seed v n count) (checkerboardSiteTripleIndex n (j,k.succ))))).1 = _
  rw [siteWord,checkerboardNativeExchangedSiteWord_leaf,capWord_half]
  rfl

/-- Reading the printed original arm at this index recovers the
same original directed edge occurrence used by its half-cap socket. -/
theorem initialNativeSiteSignedRail_printedFlag (j : Fin (n+1)) :
    ((checkerboardArmWord (checkerboardPrintedSiteRow input v)).reverse).get
        (finCongr (List.length_reverse.trans count).symm j) =
      let signed := initialNativeSiteSignedRail input success v n count j
      checkerboardArmAt input (publicBlockEdgeDart input signed.1.val signed.2) := by
  let e := initialNativeSiteSignedRail input success v n count j
  let wires := checkerboardSignedArmWires input success
  have address := checkerboardSignedArmWires_at input success e.1 e.2
  change (wires e).2.val = _ at address
  rw [show e = wires.symm ⟨v,(armOrder input success v n count) j⟩ from rfl,wires.apply_symm_apply] at address
  exact (checkerboardReversedSiteArmOrder_get input (originalWell input) success v n count j).symm.trans
    (congrArg (checkerboardArmAt input) address)

end SymPlGH.Record
