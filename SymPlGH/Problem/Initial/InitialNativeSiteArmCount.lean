module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteAddresses

/-!
# A signed occurrence at every original unisolated site

One step of the printed vertex rotation keeps its original host
and flips the checkerboard bit. The signed arm word consequently
has a port whenever the original vertex has a dart.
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

attribute [local irreducible] numberedCheckerboardProgram checkerboardPrintedSiteRow checkerboardArmWord

variable (input : TwoSorted.PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

local notation "map" => publicBlockFaceMap input
local notation "bit" => computedCheckerboardBit (map)

include success in
set_option maxHeartbeats 700000 in
/-- Every original unisolated checkerboard site has a printed
signed occurrence of its own shore. -/
theorem checkerboardNativeSiteArmCount_pos
    (well : (map).WellFormed) (v : PublicExteriorSite input)
    (incident : ∃ d : Fin (map).dartCount, publicBlockFaceHost input d = v) :
    0 < (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length := by
  obtain ⟨d,atSite⟩ := incident
  have visit : Nonempty (CheckerboardPrintedArms input v) := by
    by_cases shore : (bit) d = shoreSide v
    · exact ⟨⟨d,(mem_checkerboardOriginalSiteRow input _ _).mpr atSite,shore⟩⟩
    let g := input.toOrdinaryInput
    let h := g.val.toPlanarHomMixedCode_valid (Classical.choose g.property)
    have turn := congrArg finSumFinEquiv.symm
      (SymPlGH.Medial.computedRotationDartHost_rotation g.val.toPlanarHomMixedCode h d)
    have still : publicBlockFaceHost input ((map).rotation d) = v := turn.trans atSite
    have colour : (bit) ((map).rotation d) = shoreSide v :=
      (computedCheckerboardBit_rotation_flip (map) well success d).trans (Bool.eq_not_of_ne (Ne.symm shore)).symm
    exact ⟨⟨(map).rotation d,(mem_checkerboardOriginalSiteRow input _ _).mpr still,colour⟩⟩
  obtain ⟨arm⟩ := visit
  exact ((checkerboardPrintedArmOrder input success v).symm arm).isLt.pos

end SymPlGH.Record
