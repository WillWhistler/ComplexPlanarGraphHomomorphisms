module

public import SymPlGH.Problem.BlackFace.BlackFaceBlackDarts
public import SymPlGH.Problem.ComputedRotationArithmeticTables

/-!
# Original signed edge flags from the numbered checkerboard

The right-to-left orientation uses the even-numbered dart of
an input edge. Its checkerboard bit is exactly the negative-edge
flag, at the original edge index and before any coupon is added.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Medial PlanarHom.RadialPotts.Assembly

variable (input : PlaneInput)

abbrev BlackFacePublicNegativeEdges.mixed := input.toOrdinaryInput.val.toPlanarHomMixedCode
open BlackFacePublicNegativeEdges

def originalBlockEdge (e : Fin input.val.edges.length) : Fin (mixed input).edges.length :=
  ⟨e.val,by
    change e.val < input.val.toOrdinaryCode.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,List.length_map,GraphCode.edgeEquiv_val]
      using (input.val.edgeEquiv e).isLt⟩

/-- An original edge in either literal arithmetic orientation. -/
def publicBlockEdgeDart (e : Fin input.val.edges.length) (side : Bool) :
    Fin (publicBlockFaceMap input).dartCount :=
  dartIndexEquiv (mixed input).edges.length (originalBlockEdge input e,side)

/-- The dart number of an edge side is `2e` plus the side bit. -/
@[simp] theorem publicBlockEdgeDart_val (e : Fin input.val.edges.length) (side : Bool) :
    (publicBlockEdgeDart input e side).val = 2*e.val + side.toNat := by
  simp only [publicBlockEdgeDart,dartIndexEquiv_val,dartIndex,originalBlockEdge]
  cases side <;> rfl

/-- Reversing an old physical edge flips just the direction bit. -/
theorem publicBlockEdgeDart_pairing (e : Fin input.val.edges.length) (side : Bool) :
    (publicBlockFaceMap input).pairing (publicBlockEdgeDart input e side) = publicBlockEdgeDart input e (!side) := by
  let well := input.toOrdinaryInput.val.toPlanarHomMixedCode_valid (Classical.choose input.toOrdinaryInput.property)
  change (computedRotationMap (mixed input) well).pairing
    (dartIndexEquiv (mixed input).edges.length (originalBlockEdge input e,side)) = _
  rw [computedRotationMap_pairing_apply]
  rfl

/-- The actual original edge address is independent of orientation. -/
theorem publicBlockFaceEdge_edgeDart (e : Fin input.val.edges.length) (side : Bool) :
    publicBlockFaceEdge input (publicBlockEdgeDart input e side) = e := by
  apply Fin.ext
  change (publicBlockEdgeDart input e side).val / 2 = e.val
  rw [publicBlockEdgeDart_val]
  cases side
  · simp
  · change (2*e.val+1)/2 = e.val
    omega

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

/-- The signed selector is a direct table lookup at twice the
edge's original index. -/
theorem computedPublicNegativeEdge_eq_bit (e : Fin input.val.edges.length) :
    computedPublicNegativeEdge input success e =
      computedCheckerboardBit (publicBlockFaceMap input) (publicBlockEdgeDart input e false) := by
  let map := publicBlockFaceMap input
  let read := publicBlackDartEquiv input success
  let first := publicBlockEdgeDart input e false
  let second := publicBlockEdgeDart input e true
  have get (d : PublicBlackDart input) (atEdge : publicBlockFaceEdge input d.val = e) : read.symm e = d :=
    (Equiv.symm_apply_eq read).mpr atEdge.symm
  unfold computedPublicNegativeEdge
  by_cases black : computedCheckerboardBit map first = true
  · have same := get ⟨first,black⟩ (publicBlockFaceEdge_edgeDart input e false)
    rw [show (publicBlackDartEquiv input success).symm e = _ from same]
    change decide (first.val % 2 = 0) = computedCheckerboardBit map first
    rw [black]
    simp [first]
  · have other := (computedCheckerboardBit_sound map success).2 first
    have firstWhite : computedCheckerboardBit map first = false := Bool.eq_false_of_not_eq_true black
    rw [publicBlockEdgeDart_pairing input e false,firstWhite] at other
    have secondBlack : computedCheckerboardBit map second = true := Bool.eq_true_of_ne_false other
    have same := get ⟨second,secondBlack⟩ (publicBlockFaceEdge_edgeDart input e true)
    rw [show (publicBlackDartEquiv input success).symm e = _ from same]
    change decide (second.val % 2 = 0) = computedCheckerboardBit map first
    rw [firstWhite]
    simp [second]

end SymPlGH.Record
