module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorLocalAddresses

/-!
# The two site orders of checkerboard arms and leaves

At a right site a black dart emits the signed arm followed by
its own leaf. At a left site a white dart emits its signed arm;
the adjacent black dart in that site row emits the next leaf.
The addresses always use actual original edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source
open SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFaceSiteAtomOrder.code := publicBlockFaceMap input
open BlackFaceSiteAtomOrder
abbrev BlackFaceSiteAtomOrder.data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables (code input))
abbrev BlackFaceSiteAtomOrder.negative := numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables (code input))

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (code input))).1 = true)

/-- Numbered signed arm at its original dart, retaining the old
address even after the port row is repacked. -/
def checkerboardArmAt (d : Fin (code input).dartCount) : ExteriorSiteFlag :=
  let rank := (negative input).idxOf (d.val/2)
  (2*(if d.val % 2 = 1 then rank else (negative input).length+rank),false,d.val)

/-- The one face leaf of an original black dart. -/
def checkerboardLeafAt (d : Fin (code input).dartCount) : ExteriorSiteFlag :=
  (2*(2*(negative input).length+d.val/2),true,d.val)

private theorem publicBlockEdgeDart_recover (d : Fin (code input).dartCount) :
    publicBlockEdgeDart input (publicBlockFaceEdge input d) (decide (d.val % 2 = 1)) = d := by
  apply Fin.ext
  rw [publicBlockEdgeDart_val]
  change 2*(d.val/2)+(decide (d.val % 2 = 1)).toNat = d.val
  by_cases odd : d.val % 2 = 1
  · simp only [odd,decide_true,Bool.toNat_true]
    omega
  · simp only [odd,decide_false,Bool.toNat_false,add_zero]
    omega

private theorem rightDart_orientation (d : Fin (code input).dartCount) {v : Fin input.val.rightVertices}
    (host : publicBlockFaceHost input d = .inr v) :
    publicBlockEdgeDart input (publicBlockFaceEdge input d) false = d := by
  have read := publicBlockEdgeDart_recover input d
  by_cases odd : d.val % 2 = 1
  · simp only [odd,decide_true] at read
    have typed := publicBlockEdgeDart_host input (publicBlockFaceEdge input d) true
    rw [read,host] at typed
    simp [GraphCode.toGraph] at typed
  · simpa only [odd,decide_false] using read

private theorem leftDart_orientation (d : Fin (code input).dartCount) {v : Fin input.val.leftVertices}
    (host : publicBlockFaceHost input d = .inl v) :
    publicBlockEdgeDart input (publicBlockFaceEdge input d) true = d := by
  have read := publicBlockEdgeDart_recover input d
  by_cases odd : d.val % 2 = 1
  · simpa only [odd,decide_true] using read
  · simp only [odd,decide_false] at read
    have typed := publicBlockEdgeDart_host input (publicBlockFaceEdge input d) false
    rw [read,host] at typed
    simp [GraphCode.toGraph] at typed

include success in
/-- The right-shore event is already a consecutive signed-arm and
leaf pair in the emitted numeric row. -/
theorem public_exterior_right_dart_flags (d : Fin (code input).dartCount) {v : Fin input.val.rightVertices}
    (host : publicBlockFaceHost input d = .inr v) :
    checkerboardExteriorSiteFlagsAt (data input) d.val =
      if computedCheckerboardBit (code input) d then [checkerboardArmAt input d,checkerboardLeafAt input d] else [] := by
  let e := publicBlockFaceEdge input d
  have named : publicBlockEdgeDart input e false = d := rightDart_orientation input d host
  have part := checkerboardExteriorSiteFlagsAt_publicEdge input success e false
  dsimp only at part
  rw [computedPublicNegativeEdge_eq_bit input success e,named] at part
  have even : d.val % 2 = 0 := by rw [← named,publicBlockEdgeDart_val]; simp
  have index : e.val = d.val/2 := rfl
  rw [index] at part
  cases c : computedCheckerboardBit (code input) d <;>
    simpa [checkerboardArmAt,checkerboardLeafAt,even,c] using part

include success in
/-- The left-shore event is a single leaf at a black angle or
a single signed arm at a white angle. -/
theorem public_exterior_left_dart_flags (d : Fin (code input).dartCount) {v : Fin input.val.leftVertices}
    (host : publicBlockFaceHost input d = .inl v) :
    checkerboardExteriorSiteFlagsAt (data input) d.val =
      if computedCheckerboardBit (code input) d then [checkerboardLeafAt input d] else [checkerboardArmAt input d] := by
  let e := publicBlockFaceEdge input d
  have named : publicBlockEdgeDart input e true = d := leftDart_orientation input d host
  have previous : (code input).pairing d = publicBlockEdgeDart input e false := by
    rw [← named,publicBlockEdgeDart_pairing]
    rfl
  have other := (computedCheckerboardBit_sound (code input) success).2 d
  rw [previous] at other
  have bit : computedPublicNegativeEdge input success e = !computedCheckerboardBit (code input) d :=
    (computedPublicNegativeEdge_eq_bit input success e).trans (Bool.eq_not_of_ne other)
  have part := checkerboardExteriorSiteFlagsAt_publicEdge input success e true
  dsimp only at part
  rw [bit,named] at part
  have odd : d.val % 2 = 1 := by rw [← named,publicBlockEdgeDart_val]; simp
  have index : e.val = d.val/2 := rfl
  rw [index] at part
  cases c : computedCheckerboardBit (code input) d <;>
    simpa [checkerboardArmAt,checkerboardLeafAt,odd,c] using part

end SymPlGH.Record
