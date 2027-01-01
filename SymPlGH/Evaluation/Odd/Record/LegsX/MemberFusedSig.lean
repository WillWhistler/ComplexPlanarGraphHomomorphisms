module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedRot

/-!
# Every coupon of the signature of the fused datum with rotations is zero or a bank member

See Theorem 15.22 and Lemmas 13.25 and 15.19.

The signature of the fused datum with rotations has four kinds of coupons: the coupons of the fused datum (the
expanded coupons and their adjoints, `flatRead_coupon`), their rotations (`flatRead_rot`), and the cups and caps of
the fused letters (`flatRead_cup`, `flatRead_cap`). Each is zero, or read on the flat words by a palette map, hence its
compression is a member of the bank member frame (`bankMem_of_flat`). This is the field `coupon` of
`SlotStateMembers` with members zero or bank members (`fusedSig_mem_bank`).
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

include hXS

/-- **The coupons of the fused datum are zero or read on the flat words by palette maps.** -/
theorem flatRead_coupon (C : FramedCyclicPresentation D period) (j : Fin (Dd).signature.coupons)
    (hj : j.val < (Rn).coupons) : (Dd).signatureMat j = 0 ∨ FlatRead XS srt rs reader j := by
  let j' : Fin (Re).coupons := ⟨j.val, hj⟩
  have hDj : j.val < (Dd).coupons := by
    show j.val < (Rn).coupons + (Rn).coupons
    omega
  have hin : (Dd).signature.input j = (Fu).couponIn j' := by
    rw [RecordDatum.signature_input_lt j hDj]
    exact (dite_eq_left hj : (if h : j.val < (Rn).coupons then (Rn).couponIn ⟨j.val, h⟩ else _) = _)
  have hout : (Dd).signature.output j = (Fu).couponOut j' := by
    rw [RecordDatum.signature_output_lt j hDj]
    exact (dite_eq_left hj : (if h : j.val < (Rn).coupons then (Rn).couponOut ⟨j.val, h⟩ else _) = _)
  have hH : HEq ((Dd).signatureMat j) ((Rn).coupon j') :=
    ((Dd).signatureMat_heq_coupon j hDj).trans ((Rn).bendDatum_coupon_heq_lt _ ⟨j.val, hDj⟩ hj)
  have hval := fun z z' => entry_of_heq hH (congrArg (WordIdx (Dd).letterDim) hout)
    (congrArg (WordIdx (Dd).letterDim) hin) z z'
  rcases pm_expandAdj XS hXS C j' with h0 | hP
  · exact .inl (Matrix.ext fun z z' => (hval z z').trans (h0 _ _))
  · right
    have hfin : RecordDatum.flatWords XS.pairOf ((Dd).signature.input j) = (Re).couponIn j' := by
      rw [hin]; exact (Fu).couponIn_flat j'
    have hfout : RecordDatum.flatWords XS.pairOf ((Dd).signature.output j) = (Re).couponOut j' := by
      rw [hout]; exact (Fu).couponOut_flat j'
    refine ⟨Matrix.of fun y x => emb ((Re).coupon j' (cast (congrArg (WordIdx dq) hfout) y)
        (cast (congrArg (WordIdx dq) hfin) x)),
      pm_congr D period hfin.symm hfout.symm hP _ (heq_wordMat hfin.symm hfout.symm fun y x => rfl),
      fun z z' => ((congrArg₂ (fun a b => emb ((Re).coupon j' a b)) ?_ ?_).trans (congrArg emb (hval z z')).symm)⟩
    · exact eq_of_heq ((cast_heq _ _).trans ((flatOf_heq XS srt rs reader hout _).trans (cast_heq _ _).symm))
    · exact eq_of_heq ((cast_heq _ _).trans ((flatOf_heq XS srt rs reader hin _).trans (cast_heq _ _).symm))

/-- **Every coupon of the signature of the fused datum with rotations is zero or read on the flat words by a
palette map.** -/
theorem flatRead_sig (C : FramedCyclicPresentation D period) (kk : Fin (Dd).signature.coupons) :
    (Dd).signatureMat kk = 0 ∨ FlatRead XS srt rs reader kk := by
  by_cases hj : kk.val < (Rn).coupons
  · exact flatRead_coupon XS hXS srt rs reader C kk hj
  by_cases h1 : kk.val < (Dd).coupons
  · exact flatRead_rot XS hXS srt rs reader C kk (by omega) h1
  by_cases h2 : kk.val < (Dd).coupons + (Dd).letters
  · exact .inr (flatRead_cup XS hXS srt rs reader C kk h1 h2)
  · exact .inr (flatRead_cap XS hXS srt rs reader C kk h1 h2)

end LegsX

end SymPlGH.Evaluation.Odd.Record
