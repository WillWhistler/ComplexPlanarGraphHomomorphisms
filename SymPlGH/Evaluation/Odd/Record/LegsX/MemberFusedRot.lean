module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFusedCups

/-!
# The rotations of the fused coupons are zero or bank members

Theorem 15.20 (the rotations of the coupons), Lemma 15.17 and Theorem 15.22.

The rotation of a map out of a pair `b c` is the nested cup of the pair followed by the map beside the identity
(`rotMat`, `pm_rotPair`). A coupon of the fused datum with one fused input letter rotates to such a map, read on the
flat words; a coupon with any other input rotates to zero (`flatRead_rot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open ExpansionTable (pairDeg pairDegV)

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
  OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period] (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

/-- **The rotation of a map out of a pair**: the nested cup of the pair, then the map on its second copy. -/
def rotMat (s : Bool) {V : List (Fin (Charged.dLetters period))}
    (Mc : Matrix (WordIdx dq V) (WordIdx dq [l period s (pairDeg period s), l period s (pairDegV period s)]) ℂ) :
    Matrix (WordIdx dq ([l period s (pairDeg period s), l period s (pairDegV period s)] ++ V)) (WordIdx dq []) ℂ :=
  fun z _ => ∑ p : Fin qP × Fin qP × Unit,
    pairCupMat (qP := qP) period s (z.1, z.2.1, p.1, p.2.1, ()) () * Mc z.2.2 p

include pair in
/-- **The rotation of a palette map out of a pair is a palette map.** -/
theorem pm_rotPair (C : FramedCyclicPresentation D period) (s : Bool) {V : List (Fin (Charged.dLetters period))}
    {Mc : Matrix (WordIdx dq V) (WordIdx dq [l period s (pairDeg period s), l period s (pairDegV period s)]) ℂ}
    (h : PMc [l period s (pairDeg period s), l period s (pairDegV period s)] V Mc) :
    PMc [] ([l period s (pairDeg period s), l period s (pairDegV period s)] ++ V) (rotMat period s Mc) := by
  have hT := (pm_pairCup D period pair C s).comp
    ((pm_one D period [l period s (pairDeg period s), l period s (pairDegV period s)]).append h)
  refine hT.of_eq ?_
  ext ⟨z₁, z₂, z'⟩ ⟨⟩
  rw [Matrix.mul_apply]
  change ∑ j : Fin qP × Fin qP × Fin qP × Fin qP × Unit,
      ((1 : Matrix (Fin qP × Fin qP × Unit) (Fin qP × Fin qP × Unit) ℂ) (z₁, z₂, ()) (j.1, j.2.1, ()) *
        Mc z' (j.2.2.1, j.2.2.2.1, ())) * pairCupMat (qP := qP) period s j () =
    ∑ p : Fin qP × Fin qP × Unit, pairCupMat (qP := qP) period s (z₁, z₂, p.1, p.2.1, ()) () * Mc z' p
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single z₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single z₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_self, ite_true, one_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

variable {D period pair}
variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair) (srt : Fin 2 → XS.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem XS.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k))
      (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k)) XS.L.K)

local notation "Dd" => RecordDatum.bendDatum (ResolvedChargedData.fusedSys XS srt rs reader)
  (ResolvedChargedData.fused_dual_dualSys XS srt rs reader)
local notation "Fu" => RecordDatum.Grouping.fuseData (ResolvedChargedData.pairGroupingSys XS srt rs reader)
local notation "Re" => RecordDatum.expandAdj (XS.base.bendDatum XS.base_dual_dual) (XS.bendExpansion XS.legExpansion)
local notation "Rn" => ResolvedChargedData.fusedSys XS srt rs reader
local notation "emb" => XS.L.complexEmbedding

set_option maxHeartbeats 400000 in
include pair hXS in
/-- **The rotations of the fused coupons are zero or read on the flat words by palette maps.** -/
theorem flatRead_rot (C : FramedCyclicPresentation D period) (kk : Fin (Dd).signature.coupons)
    (h0 : (Rn).coupons ≤ kk.val) (h1 : kk.val < (Dd).coupons) :
    (Dd).signatureMat kk = 0 ∨ FlatRead XS srt rs reader kk := by
  have hc : (Dd).coupons = (Rn).coupons + (Rn).coupons := rfl
  have hlt : ¬ kk.val < (Rn).coupons := by omega
  let j0 : Fin (Rn).coupons := ⟨kk.val - (Rn).coupons, by omega⟩
  have hHeq : HEq ((Dd).coupon ⟨kk.val, h1⟩) ((Rn).bentMatrix (XS.fused_dual_dualSys srt rs reader) j0) :=
    (Rn).bendDatum_coupon_heq_ge _ ⟨kk.val, h1⟩ hlt
  have hin : (Dd).signature.input kk = [] := by
    rw [RecordDatum.signature_input_lt kk h1]
    exact (dite_eq_right hlt : (if h : kk.val < (Rn).coupons then (Rn).couponIn ⟨kk.val, h⟩ else []) = [])
  have hout : (Dd).signature.output kk = ((Rn).couponIn j0).map (Rn).dual ++ (Rn).couponOut j0 := by
    rw [RecordDatum.signature_output_lt kk h1]
    exact dite_eq_right hlt
  have key : ∀ (u : List (Fin (Rn).letters)) (hu : (Rn).couponIn j0 = u)
      (hout' : (Dd).signature.output kk = u.map (Rn).dual ++ (Rn).couponOut j0) (y x),
      (Dd).signatureMat kk y x = (Rn).bentMatrixAux (XS.fused_dual_dualSys srt rs reader) u ((Rn).couponCast j0 hu rfl)
        (cast (congrArg (WordIdx (Rn).letterDim) hout') y)
        (cast (congrArg (WordIdx (Rn).letterDim) hin) x) := by
    intro u hu hout' y x
    refine (RecordDatum.signatureMat_lt_apply (R := Dd) kk h1 y x).trans
      ((entry_of_heq (hHeq.trans ((Rn).heq_bentMatrixAux _ j0 hu rfl))
        (congrArg (WordIdx (Rn).letterDim) ((RecordDatum.signature_output_lt kk h1).symm.trans hout'))
        (congrArg (WordIdx (Rn).letterDim) ((RecordDatum.signature_input_lt kk h1).symm.trans hin)) _ _).trans ?_)
    congr 1
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
  rcases hu : (Rn).couponIn j0 with _ | ⟨k, _ | ⟨k₂, w⟩⟩
  · exact .inl (Matrix.ext fun y x => (key [] hu (hout.trans (by rw [hu])) y x).trans rfl)
  · have hu' : (Fu).couponIn j0 = [k] := hu
    have hout' : (Dd).signature.output kk = [k].map (Rn).dual ++ (Rn).couponOut j0 := hout.trans (by rw [hu])
    have hfi_c : (Re).couponIn j0 = [l period (decide ((show Fin 2 from k) = 1)) (pairDeg period (decide ((show Fin 2
        from k) = 1))),
        l period (decide ((show Fin 2 from k) = 1)) (pairDegV period (decide ((show Fin 2 from k) = 1)))] :=
      ((Fu).couponIn_flat j0).symm.trans (by rw [hu']; rfl)
    have hfo_c : (Re).couponOut j0 = RecordDatum.flatWords XS.pairOf ((Fu).couponOut j0) :=
      ((Fu).couponOut_flat j0).symm
    have hcc : ∀ v x, (Rn).couponCast j0 hu rfl v x = (Re).coupon j0
        ((Fu).couponOutIdx j0 v) ((Fu).couponInIdx j0 (cast (congrArg (WordIdx (Rn).letterDim) hu.symm) x)) :=
      fun v x => entry_of_heq ((Rn).heq_couponCast j0 hu rfl) rfl (congrArg (WordIdx (Rn).letterDim) hu.symm) v x
    rcases pm_expandAdj XS hXS C j0 with hz | hP
    · left
      have hM0 : (Rn).couponCast j0 hu rfl = 0 := Matrix.ext fun v x => (hcc v x).trans (hz _ _)
      refine Matrix.ext fun y x => (key [k] hu hout' y x).trans ?_
      rw [hM0]
      simp only [RecordDatum.bentMatrixAux, Matrix.of_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
    · right
      let Mc : Matrix (WordIdx dq (RecordDatum.flatWords XS.pairOf ((Fu).couponOut j0)))
          (WordIdx dq [l period (decide ((show Fin 2 from k) = 1)) (pairDeg period (decide ((show Fin 2 from k) = 1))),
            l period (decide ((show Fin 2 from k) = 1)) (pairDegV period (decide ((show Fin 2 from k) = 1)))]) ℂ :=
        Matrix.of fun y x => emb ((Re).coupon j0 (cast (congrArg (WordIdx dq) hfo_c.symm) y)
          (cast (congrArg (WordIdx dq) hfi_c.symm) x))
      have hMc : PMc _ _ Mc := pm_congr D period hfi_c hfo_c hP Mc (heq_wordMat hfi_c hfo_c fun y x => rfl)
      have hR := pm_rotPair D period pair C (decide ((show Fin 2 from k) = 1)) hMc
      have hfo : RecordDatum.flatWords XS.pairOf ((Dd).signature.output kk) =
          [l period (decide ((show Fin 2 from k) = 1)) (pairDeg period (decide ((show Fin 2 from k) = 1))),
            l period (decide ((show Fin 2 from k) = 1)) (pairDegV period (decide ((show Fin 2 from k) = 1)))] ++
            (RecordDatum.flatWords XS.pairOf ((Fu).couponOut j0) : List (Fin (Charged.dLetters period))) := by
        rw [hout']; rfl
      have hfi : RecordDatum.flatWords XS.pairOf ((Dd).signature.input kk) = [] := by
        rw [hin]; rfl
      refine ⟨Matrix.of fun y x => rotMat period (decide ((show Fin 2 from k) = 1)) Mc
        (cast (congrArg (WordIdx dq) hfo) y) (cast (congrArg (WordIdx dq) hfi) x),
        pm_congr D period hfi.symm hfo.symm hR _ (heq_wordMat hfi.symm hfo.symm fun y x => rfl), fun z z' => ?_⟩
      refine Eq.trans ?_ (congrArg emb (key [k] hu hout' z z')).symm
      have gen : ∀ (O : List (Fin 2)) (hO : O = [k].map (Rn).dual ++ (Rn).couponOut j0)
          (z : WordIdx (Dd).letterDim O),
          rotMat period (decide ((show Fin 2 from k) = 1)) Mc
            (cast (congrArg (WordIdx dq) ((congrArg (RecordDatum.flatWords XS.pairOf) hO).trans (by rfl)))
              (flatOf (Dd) XS.pairOf (Fu).coord O z)) () =
          emb ((Rn).bentMatrixAux (XS.fused_dual_dualSys srt rs reader) [k] ((Rn).couponCast j0 hu rfl)
            (cast (congrArg (WordIdx (Rn).letterDim) hO) z) ()) := by
        intro O hO z
        subst hO
        obtain ⟨d, v⟩ := z
        show ∑ p : Fin qP × Fin qP × Unit, pairCupMat (qP := qP) period (decide ((show Fin 2 from k) = 1))
            (((Fu).coord k d).1, ((Fu).coord k d).2.1, p.1, p.2.1, ()) () *
              Mc (flatOf (Dd) XS.pairOf (Fu).coord ((Fu).couponOut j0) v) p =
          emb (∑ x : Fin ((Rn).letterDim k), (Rn).cup k (d, (x, ())) () * (Rn).couponCast j0 hu rfl v (x, ()))
        rw [map_sum]
        refine Eq.trans (((Fu).coord k).sum_comp _).symm (Finset.sum_congr rfl fun x _ => ?_)
        refine Eq.trans ?_ (map_mul _ _ _).symm
        refine congrArg₂ (· * ·) (fusedCup_apply XS srt rs reader k d x).symm ?_
        refine Eq.trans ?_ (congrArg emb (hcc v (x, ()))).symm
        refine congrArg emb (congrArg₂ ((Re).coupon j0) (eq_of_heq ?_) (eq_of_heq ?_))
        · exact (cast_heq _ _).trans ((flatOf_heq XS srt rs reader rfl v).trans (cast_heq _ _).symm)
        · exact (cast_heq _ _).trans ((flatOf_heq XS srt rs reader hu'.symm (x, ())).trans (cast_heq _ _).symm)
      exact gen _ hout' z
  · exact .inl (Matrix.ext fun y x => (key _ hu (hout.trans (by rw [hu])) y x).trans rfl)

end LegsX

end SymPlGH.Evaluation.Odd.Record
