module

public import SymPlGH.Problem.BlackFace.BlackFacePublicExteriorRaw

/-!
# Exact site flags at each original edge endpoint

The local row emits the correct left or right arm of a negative
edge and a leaf exactly when the original outgoing dart is
black. Thus a site never confuses two parallel edges, and the
tags remain independent of the new raw shape's incidence numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFaceExteriorLocalAddresses.map := publicBlockFaceMap input
open BlackFaceExteriorLocalAddresses
abbrev BlackFaceExteriorLocalAddresses.data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables (map input))
abbrev BlackFaceExteriorLocalAddresses.signed := numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables (map input))

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

/-- The left arm is the odd dart and the right arm is the even
dart of the same original edge occurrence. -/
theorem publicBlockEdgeDart_host (e : Fin input.val.edges.length) (direction : Bool) :
    let g := input.val.toGraph (Classical.choose input.property)
    publicBlockFaceHost input (publicBlockEdgeDart input e direction) =
      if direction then g.src e else g.dst e := by
  have both := publicBlockFaceHosts_endpoints input (publicBlockEdgeDart input e direction)
  simp only [publicBlockFaceEdge_edgeDart,publicBlockEdgeDart_val] at both
  have single := congrArg Prod.fst both
  cases direction
  · simpa using single
  · simpa using single

/-- Every printed site event carries the old dart number, with
signed arms numbered by negative-edge rank and leaves by old
edge occurrence, at the original end of the original rotation. -/
theorem checkerboardExteriorSiteFlagsAt_publicEdge (e : Fin input.val.edges.length) (direction : Bool) :
    let d := publicBlockEdgeDart input e direction
    let rank := (signed input).idxOf e.val
    let count := (signed input).length
    checkerboardExteriorSiteFlagsAt (data input) d.val =
      (if computedPublicNegativeEdge input success e then
        [(2 * (if direction then rank else count + rank),false,d.val)] else []) ++
      (if computedCheckerboardBit (map input) d then
        [(2 * (2 * count + e.val),true,d.val)] else []) := by
  intro d rank count
  change checkerboardExteriorSiteFlagsAt
    (numberedExteriorSiteDataProgram.run (numericCheckerboardTables (map input))) d.val = _
  rw [numberedExteriorSiteDataProgram_exact (map input)]
  have edge : d.val / 2 = e.val := by
    change (publicBlockFaceEdge input d).val = e.val
    rw [publicBlockFaceEdge_edgeDart]
  have side : (d.val % 2 = 1) ↔ direction = true := by
    cases direction <;> simp [d]
  have present : rank < count ↔ computedPublicNegativeEdge input success e = true := by
    change (signed input).idxOf e.val < (signed input).length ↔ _
    rw [List.idxOf_lt_length_iff,mem_numberedCheckerboardNegativeRoster_exact input success]
    constructor
    · rintro ⟨f,same,kept⟩
      exact Fin.ext same ▸ kept
    · exact fun kept => ⟨e,rfl,kept⟩
  unfold checkerboardExteriorSiteFlagsAt
  dsimp only
  rw [edge, List.getElem?_ofFn,dite_eq_left d.isLt,Option.getD_some]
  change (if rank < count then [(2 * (if d.val % 2 = 1 then rank else count + rank),false,d.val)] else []) ++ _ = _
  simp only [present,side]
  rfl

/-- Adjacent original site darts always have opposite corner
colours. Together with the shore rule, this is the exact sign
balance used to place the ordered local factors. -/
theorem computedCheckerboardBit_rotation_flip (code : MapCode) (well : code.WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables code)).1 = true)
    (d : Fin code.dartCount) :
    computedCheckerboardBit code (code.rotation d) = !computedCheckerboardBit code d := by
  obtain ⟨faces,pairs⟩ := computedCheckerboardBit_sound code success
  have rotating : code.faceRotation (code.pairing d) = code.rotation d := by
    unfold MapCode.faceRotation
    rw [well.2.1 d]
  rw [← rotating,faces]
  exact Bool.eq_not_of_ne (pairs d)

end SymPlGH.Record
