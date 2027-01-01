module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFused

/-!
# The coupons of the fused datum are zero or bank members

Lemmas 13.25, 15.17 and 15.19, Theorem 15.22.

The fused letters of the fused leg-expanded charged datum are placed on the typed words of their pairs, with the pin
charts of the pairs (`pairChart`). At such a placement, every coupon of the fused datum (a coupon of the datum with
its rotations of index below the coupons of the fused datum) is zero, or its compression by the openings of its two
words is a bank member up to a nonzero factor (`fusedCoupon_mem_bank`): the coupon is an expanded coupon or its
adjoint (`pm_expandAdj`), read on the coordinates of the fused letters (`bankMem_of_pm`), and the compression is the
coupon read on the physical coordinates (`MemberFrame.compression_word_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
  OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

namespace LegsX

variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair) (srt : Fin 2 → XS.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem XS.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k))
      (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k)) XS.L.K)

/-- **The chart of a fused letter**: the pin chart of its pair, read through the coordinates of the fused letter. -/
def pairChart (k : Fin 2) :=
  groupChart D ((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)) XS.pairOf
    ((XS.pairGroupingSys srt rs reader).fuseData.coord) k

/-- The coordinates of the flat word of a word of fused letters are those of the fusion. -/
theorem flatOf_eq : ∀ (U : List (Fin 2)) (z : WordIdx ((XS.fusedSys srt rs reader).bendDatum
      (XS.fused_dual_dualSys srt rs reader)).letterDim U),
    flatOf ((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)) XS.pairOf
      ((XS.pairGroupingSys srt rs reader).fuseData.coord) U z = ((XS.pairGroupingSys srt rs reader).fuseData.idx
        U).symm z
  | [], _ => rfl
  | k :: U, z => by
    show _ = (appendEquiv XS.base.letterDim (XS.pairOf k) (RecordDatum.flatWords XS.pairOf U)).symm
      ((XS.pairGroupingSys srt rs reader).fuseData.coord k z.1, ((XS.pairGroupingSys srt rs reader).fuseData.idx
        U).symm z.2)
    rw [← flatOf_eq U z.2]
    rfl

theorem flatOf_heq {U U' : List (Fin 2)} (h : U = U')
    (z : WordIdx ((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).letterDim U) :
    HEq (flatOf ((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)) XS.pairOf
      ((XS.pairGroupingSys srt rs reader).fuseData.coord) U z)
      (((XS.pairGroupingSys srt rs reader).fuseData.idx U').symm
        (cast (congrArg (WordIdx ((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs
          reader)).letterDim) h)
          z)) := by
  subst h
  rw [flatOf_eq]
  rfl

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "cw" => chargeWord Rl period hLo hRo
local notation "Dd" => RecordDatum.bendDatum (ResolvedChargedData.fusedSys XS srt rs reader)
  (ResolvedChargedData.fused_dual_dualSys XS srt rs reader)
local notation "Fu" => RecordDatum.Grouping.fuseData (ResolvedChargedData.pairGroupingSys XS srt rs reader)
local notation "Re" => RecordDatum.expandAdj (XS.base.bendDatum XS.base_dual_dual) (XS.bendExpansion XS.legExpansion)
local notation "Rn" => ResolvedChargedData.fusedSys XS srt rs reader
local notation "emb" => XS.L.complexEmbedding

end LegsX

end SymPlGH.Evaluation.Odd.Record
