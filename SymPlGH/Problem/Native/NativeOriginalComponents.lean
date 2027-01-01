module

public import SymPlGH.Problem.Initial.InitialRightOutgoingRibbons
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Problem.Initial.InitialNativeWireSources

/-!
# Connectivity of the original native entrance rail graph

One black angle and the next angle on its contour connect the
original endpoints of each old edge through their shared trace.
The native rail graph therefore realizes the original component,
with every endpoint still named by its original occurrence.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted PlanarHom MultiGraph Kasteleyn
open scoped Classical

variable (input : TwoSorted.PlaneInput)
  (success : (numberedCheckerboardProgram.run
    (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input)

local notation "M" => publicBlockFaceMap input
local notation "G" => checkerboardNativeRailSkeleton input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Face" => CheckerboardNativeFace input seed
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "onFace" => publicCheckerboardContourSlots input success seed
local notation "Link" => (G).componentSetoid Finset.univ
local notation "host" => publicBlockFaceHost input

private theorem originalWell : (M).WellFormed :=
  let g := input.toOrdinaryInput
  (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1

private abbrev orbit := (M).facePermutation (originalWell input)

attribute [local irreducible] numberedCheckerboardProgram MapCode.orbitPortList

private def faceRoot (f : Face) : PublicBlackDart input :=
  f.elim seed (publicCheckerboardUnopenedSeed input seed)

end SymPlGH.Record
