module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostCentre
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The separability projection of the realized uncut host is the realized centre (Lemma 15.17)

See Lemma 15.17.

The separability projection of the realized uncut host of the cell at the base pair, formed with the realized
crossing `X₀` (`RecordDatum.osepW`), is the realized projection onto the centre: the projection of the code of the
centre (`zWordCode`). The separability map of the code is `s` times the realization of the separability map of the
unscaled product and unit (`cellHost_sepEO_eq`), `s = a a ā b = a ā`, and the projection onto the centre of the host
is the separability map of the scaled product and unit, `b ā a a = ā a` times that of the unscaled ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- `a (a c b) = c a` under a ring homomorphism when `a b = 1`. -/
theorem ringHom_sepScale {K : Type} [Field K] (f : K →+* ℂ) (a b c : K) (hab : f a * f b = 1) :
    f (a * (a * (c * b))) = f (c * a) := by
  simp only [map_mul]
  linear_combination (f a * f c) * hab

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH Notation.sbH

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.CentreY

set_option maxHeartbeats 330000 in
/-- **The projection onto the centre of the host is `ā a` times the separability map of the unscaled product and
unit.** -/
theorem centreLift_e_eq_smul :
    (CentreY).e = ((starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y) • sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self := by
  have hm : (HostY).mul = hostScaleA Y • Mul₀Y :=
    Detectors.Alpha.liftHost_mul_eq (D := ExtY) (S := (ExtY).side) (side := id) (fun k => ((URealY) k).toReal)
      (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY)
      Y.symm
  have hu : (HostY).unit = hostScaleB Y • Unit₀Y :=
    Detectors.Alpha.liftHost_unit_eq (D := ExtY) (S := (ExtY).side) (side := id) (fun k => ((URealY) k).toReal)
      (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY)
      Y.symm
  have hab := hostScale_ab Y
  have he := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have hN := cellLastCentreN_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have hc : hostScaleB Y * (starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y * hostScaleA Y =
      (starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y := by
    linear_combination ((starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y) * hab
  exact he.trans (hN.trans ((congrArg₂ (fun m u => sepMorW (AWdY) m u (HRY).self) hm hu).trans
    ((Chains.sepMorW_smul_smul _ _ _ _ _).trans (congrArg (· • _) hc))))

set_option hygiene false in
local notation "sc₀" => saH * (saH * ((Rn).conj (saH) * sbH))

set_option maxHeartbeats 360000 in
/-- **The separability projection of the realized uncut host is the realized projection onto the centre**
(Lemma 15.17): `osepW(m_H, u_H, X₀) = F(e_Z)` at the base pair. -/
theorem wholeHost_osepW (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) :
    RecordDatum.osepW (lawsb) (cellHostMul Y N R' X E hK hO (WH)) (cellHostUnit Y N R' X E hK hO (WH))
      (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL) = cellHostE Y N R' X E hK hO (zWordCode Y) := by
  have hS'a : (((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
    ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
      (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))
  have hG := cellHost_sepCut_actual (Y := Y) (K := WH) hS'a
  have hE := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO (WH) hNe)
  have hM := obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO (WH) hNm)
  have hU := obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO (WH) hNu)
  have hsep := cellHost_wordRd_sepEO (Y := Y) (N := N) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) (K := WH)
    (Pp := Pp) (UL := UL) hS'a (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL) hNe hNm hNu hXb
  have hval := cellHost_sepEO_eq (Y := Y) (N := N) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) (K := WH)
    (Pp := Pp) (UL := UL) hS'a (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL) hG
  have hos := RecordDatum.wordRd_osepW hM hU hXb
  have h0 := RecordDatum.wordRd_injective (lawsb) (RecordDatum.obimod_osepW hM hU hXb)
    (RecordDatum.obimod_sepEO hM hU hXb hE) (hos.trans hsep.symm)
  have h1 := (wholeHost_sepCut_eq Y (hostSelfCab Y Pp)).trans
    (congrArg (sepMorW (AWdY) (Mul₀Y) (Unit₀Y)) hSself)
  have hG0 : (sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self).hom ∈ (EActY).actual :=
    Eq.mp (congrArg (fun G => G.hom ∈ (EActY).actual) h1) hG
  have hCe := CellWordCode.he (zWordCode Y)
  have hκe : (((starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y) •
      sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self).hom ∈ (EActY).actual :=
    Eq.mp (congrArg (fun G => G.hom ∈ (EActY).actual) (centreLift_e_eq_smul Y)) hCe
  have hA : X.L.complexEmbedding (saH) = hostScaleA Y := emb_saH Y N R' X
  have hCb : X.L.complexEmbedding ((Rn).conj (saH)) = (starRingEnd ℂ) (hostScaleA Y) :=
    ((RLaws).conj_embedding _).trans (congrArg _ hA)
  have hκ : X.L.complexEmbedding ((Rn).conj (saH) * saH) = (starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) hCb hA)
  have hab : X.L.complexEmbedding (saH) * X.L.complexEmbedding (sbH) = 1 :=
    (map_mul _ _ _).symm.trans ((congrArg X.L.complexEmbedding (cellHost_ab Y N R' X (WH))).trans (map_one _))
  have hsc : sc₀ = (Rn).conj (saH) * saH :=
    X.L.complexEmbedding.injective (ringHom_sepScale X.L.complexEmbedding _ _ _ hab)
  have hZe : cellHostE Y N R' X E hK hO (zWordCode Y) =
      ((Rn).conj (saH) * saH) • realNatAt Y N R' X E hK hO (sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) hG0
        (cellWordEquiv Y N R' X E (UH)) (cellWordEquiv Y N R' X E (UH)) := by
    refine (realNatAt_congr Y N R' X E hK hO (centreLift_e_eq_smul Y) hCe hκe _ _).trans ?_
    refine realNatAt_smul_of Y N R' X E hK hO hG0 hκe ((Rn).conj (saH) * saH) ?_ _ _
    exact (cellTransport_smul Y _ _).trans (congrArg (· • _) hκ.symm)
  have e2 := congrArg₂ (· • ·) hsc (realNatAt_congr Y N R' X E hK hO h1 hG hG0 (cellWordEquiv Y N R' X E (UH))
    (cellWordEquiv Y N R' X E (UH)))
  exact h0.trans (hval.trans (e2.trans hZe.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
