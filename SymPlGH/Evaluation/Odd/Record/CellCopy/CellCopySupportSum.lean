module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacStandard
public import SymPlGH.Evaluation.Odd.Record.CentresDimension
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopySum
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutIdem
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The supports of the copies of the centre of the cell sum to a nonzero multiple of the unit (Lemma 15.17)

Lemma 15.17 (the code of the centre has the unscaled product and unit of the host, the unit
divided by `d_B^(1/2)`), Lemma 15.17 (the block fact `η Q η^* = d_B s_i`).

* `hU_conv`: the realized unit of the host is `√d_B` times the realized unit of the code of the centre.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.CentresOneY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.U₀Y_2

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

section HostSum


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

without_info_trees
variable {Y N R' X E hK hO} in
/-- The value of the lifted scale of the unit of a code is the scale. -/
theorem cellHost_b_emb {U' : Detectors.Alpha.AWords (LObjY)} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
    {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K : CellWordCode Y U' e' mu' u') :
    X.L.complexEmbedding (X.ι K.b_field.choose) = K.b :=
  (X.hι _).trans K.b_field.choose_spec.2

without_info_trees
variable {Y N R' X E hK hO} in
/-- A nonzero natural number is nonzero in the field of the readers. -/
theorem natCast_ne_zero_L {n : ℕ} (hn : n ≠ 0) : (n : X.L.K) ≠ 0 := by
  have : CharZero X.L.K := RingHom.charZero (X.L.complexEmbedding : X.L.K →+* ℂ)
  exact Nat.cast_ne_zero.mpr hn

/-- **The realized units of two codes with the same unscaled unit differ by the ratio of their scales.** -/
theorem cellHostUnit_eq_smul {U' : Detectors.Alpha.AWords (LObjY)} {e₁ e₂ : U' ⟶ U'} {mu₁ mu₂ : U' ⊗ U' ⟶ U'}
    {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K₁ : CellWordCode Y U' e₁ mu₁ u')
    (K₂ : CellWordCode Y U' e₂ mu₂ u') :
    cellHostUnit Y N R' X E hK hO K₁ =
      (X.ι K₁.b_field.choose * (X.ι K₂.b_field.choose)⁻¹) • cellHostUnit Y N R' X E hK hO K₂ := by
  have hz := cellHost_b_ne Y N R' X K₂
  have e2 : cellHostUnit Y N R' X E hK hO K₁ = (X.ι K₁.b_field.choose * (X.ι K₂.b_field.choose)⁻¹) •
      (X.ι K₂.b_field.choose • realNat Y N R' X E hK hO u' (CellWordCode.hu K₂)) := by
    rw [smul_smul, inv_mul_cancel_right₀ hz]
    exact rfl
  exact e2

/-- The scale of the unit of the uncut host code is `hostScaleB`. -/
theorem wholeHostCode_b : (wholeHostCode Y).b = hostScaleB Y := rfl

/-- The scale of the unit of the code of the centre is `√d_B⁻¹ hostScaleB`. -/
theorem zWordCode_b : (zWordCode Y).b = (((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))⁻¹ * hostScaleB Y := rfl

/-- The Gram of a scaled opened map: `(c f)^* (c f) = conj(c) c n` when `f^* f = n`. -/
theorem ocomp_oadj_smul_of {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {u v : List (Fin R.letters)} (c n : L.K) (f : R.OMap u v)
    (h : RecordDatum.ocomp laws (RecordDatum.oadj laws f) f = n • RecordDatum.oid laws u) :
    RecordDatum.ocomp laws (RecordDatum.oadj laws (c • f)) (c • f) = (R.conj c * c * n) • RecordDatum.oid laws u := by
  rw [oadj_smul, ocomp_smul_left, ocomp_smul_right, h, smul_smul, smul_smul]

/-- The product of two cast naturals scales as the cast of their product. -/
theorem natCast_mul_smul_eq {M : Type*} [SMul ℂ M] (a b : ℕ) (x : M) :
    ((a : ℂ) * (b : ℂ)) • x = ((a * b : ℕ) : ℂ) • x :=
  congrArg (· • x) (Nat.cast_mul a b).symm

/-- A ratio read through an injective ring map: `a b⁻¹ = r` when `f a = B`, `f b = s⁻¹ B` and `f r = s`. -/
theorem mul_inv_eq_of_map {K F : Type*} [Field K] [FunLike F K ℂ] [RingHomClass F K ℂ] (f : F)
    (hf : Function.Injective f) {a b r : K} {B s : ℂ} (ha : f a = B) (hb : f b = s⁻¹ * B) (hB : B ≠ 0) (hs : s ≠ 0)
    (hr : f r = s) : a * b⁻¹ = r :=
  hf (by rw [map_mul, map_inv₀, hr, ha, hb, _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel₀ hB, one_mul])

/-- **The ratio of the scales of the units of the host and of the code of the centre is `√d_B`.** -/
theorem hostScaleB_ratio (root : X.L.K) (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ)) :
    X.ι (wholeHostCode Y).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹ = root := by
  have eH : X.L.complexEmbedding (X.ι (wholeHostCode Y).b_field.choose) = hostScaleB Y :=
    (cellHost_b_emb (X := X) (wholeHostCode Y)).trans (wholeHostCode_b Y)
  have eZ : X.L.complexEmbedding (X.ι (zWordCode Y).b_field.choose) =
      (((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))⁻¹ * hostScaleB Y :=
    (cellHost_b_emb (X := X) (zWordCode Y)).trans (zWordCode_b Y)
  have hb : hostScaleB Y ≠ 0 := right_ne_zero_of_mul_eq_one (hostScale_ab Y)
  have hp : (0 : ℝ) < (hostDB Y : ℝ) := Nat.cast_pos.mpr (CentresOneY).dB_pos
  have hs : ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  exact mul_inv_eq_of_map X.L.complexEmbedding X.L.complexEmbedding.injective eH eZ hb hs hroot

include hO in
/-- **The realized unit of the host is `√d_B` times the realized unit of the code of the centre** (Lemma 15.17: the
code of the centre has the unit of the host divided by `d_B^(1/2)`). -/
theorem hU_conv (root : X.L.K) (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ)) :
    cellHostUnit Y N R' X E hK hO (wholeHostCode Y) = root • cellHostUnit Y N R' X E hK hO (zWordCode Y) := by
  have e1 := cellHostUnit_eq_smul Y N R' X E hK hO (wholeHostCode Y) (zWordCode Y)
  have e2 := hostScaleB_ratio Y N R' X root hroot
  exact e1.trans (congrArg (fun c => c • cellHostUnit Y N R' X E hK hO (zWordCode Y)) e2)


/-- **The Gram of the unscaled unit of the host** (Section 15): `|S| |T|`, the Grams of the units of the two probes. -/
theorem hostUnit₀_gram_cell :
    Detectors.Alpha.liftHostUnit₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
        (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
        (FixY) (HutY) Y.vacLaw (VacY) Y.symm ≫
      (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Detectors.Alpha.liftHostUnit₀ (D := ExtCY)
        (S := (ExtCY).side) (side := id) (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY)
        (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY) Y.symm) =
      ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) • 𝟙 _ :=
  Detectors.Alpha.liftHostUnit₀_gram (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) Y.symm
    (cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true)
    (cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false)

set_option maxHeartbeats 300000 in
include hO in
/-- **The Gram of the realized unit of a code** whose unscaled unit has the Gram `n`: `conj(b) b n`. -/
theorem cellHostUnit_gram_of {U' : Detectors.Alpha.AWords (LObjY)} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
    {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K' : CellWordCode Y U' e' mu' u') (n : ℕ)
    (hg : u' ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint u' = (n : ℂ) • 𝟙 _) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostUnit Y N R' X E hK hO K'))
        (cellHostUnit Y N R' X E hK hO K') =
      ((Rn).conj (X.ι K'.b_field.choose) * X.ι K'.b_field.choose * (n : X.L.K)) • RecordDatum.oid (RLaws) [] := by
  have hu := CellWordCode.hu K'
  have hua := (EActY).adjoint_mem hu
  have hT : (CTY) (u' ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint u') =
      X.L.complexEmbedding (n : X.L.K) • (CTY) (𝟙 (𝟙_ (Detectors.Alpha.AWords (LObjY)))) :=
    (congrArg (CTY) hg).trans ((cellTransport_smul Y (n : ℂ) (𝟙 (𝟙_ (Detectors.Alpha.AWords (LObjY))))).trans
      (congrArg (· • (CTY) (𝟙 (𝟙_ (Detectors.Alpha.AWords (LObjY))))) (map_natCast X.L.complexEmbedding n).symm))
  have hR := realNatAt_smul_of Y N R' X E hK hO ((EActY).id_mem _) ((EActY).comp_mem hu hua) _ hT
    (cellWordEquiv Y N R' X E _) (cellWordEquiv Y N R' X E _)
  have hI := realNat_id_wireList Y N R' X E hK hO []
  have hR' : realNat Y N R' X E hK hO _ ((EActY).comp_mem hu hua) = (n : X.L.K) • RecordDatum.oid (RLaws) [] :=
    hR.trans (congrArg ((n : X.L.K) • ·) hI)
  have hC : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO u' hu))
      (realNat Y N R' X E hK hO u' hu) =
        (n : X.L.K) • RecordDatum.oid (RLaws) (cellWord Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))) := by
    rw [oadj_realNat Y N R' X E hK hO hu hua]
    exact (ocomp_realNat Y N R' X E hK hO hu hua).trans hR'
  have hS := ocomp_oadj_smul_of (laws := RLaws) (X.ι K'.b_field.choose) (n : X.L.K)
    (realNat Y N R' X E hK hO u' hu) hC
  exact hS

include hO in
/-- **The supports of the copies of the centre sum to a nonzero multiple of the unit** (Lemma 15.17), for the
code `K` of the centre and a host code `K'` with the same unscaled unit, the ratio of their unit scales `root` and the
Gram `n` of the unscaled unit: with `Σ_i c_i = root U_K = U_K'`, `U_K'^* c_i = b s_i` (`centreCopy_c_norm_host`) and
`U_K'^* U_K' = conj(b') b' n`, `Σ_i s_i = b⁻¹ conj(b') b' n · 1`. -/
theorem sum_centreSupp_smul_unit_of {U' : Detectors.Alpha.AWords (LObjY)} {e₁ e₂ : U' ⟶ U'}
    {mu₁ mu₂ : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K : CellWordCode Y U' e₁ mu₁ u')
    (K' : CellWordCode Y U' e₂ mu₂ u') {zs : N.τ} {hZ : N.G.code zs = K.codeR}
    (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (hr : cellHostUnit Y N R' X E hK hO K' = root • cellHostUnit Y N R' X E hK hO K) (n : ℕ) (hn : n ≠ 0)
    (hg : u' ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint u' = (n : ℂ) • 𝟙 _)
    {b : ℕ} (hb : (b : X.L.K) ≠ 0) (hsc : ∀ i, (Rn).IsCentral (centreSupp E hK hO hF root i b)) :
    ∃ l : X.L.K, l ≠ 0 ∧ ∑ i, (Rn).conj (X.ι K'.b_field.choose * (X.ι K.b_field.choose)⁻¹) •
      centreSupp E hK hO hF root i b = l • (Rn).unit := by
  have hsum : ∑ i, centreCopy E hK hO hF root i = (1 : X.L.K) • cellHostUnit Y N R' X E hK hO K' := by
    rw [one_smul, hr]
    exact sum_centreCopy_unit E hK hO hF root
  have hnorm := fun i => centreCopy_c_norm_host Y N R' K zs hZ X E hK hO K' hF root i hb (hsc i)
  have key := RecordDatum.sum_supp_eq_smul_unit hb hsum hnorm (cellHostUnit_gram_of Y N R' X E hK hO K' n hg)
  refine ⟨_, ?_, key⟩
  have hbH := cellHost_b_ne Y N R' X K'
  exact mul_ne_zero (inv_ne_zero hb) (mul_ne_zero one_ne_zero
    (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hbH) hbH) (natCast_ne_zero_L hn)))

include hO in
/-- **The supports of the copies of the centre of the cell sum to a nonzero multiple of the unit**
(Lemma 15.17), for the code of the centre and the uncut host: the producer of `hs`. -/
theorem sum_centreSupp_smul_unit {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (root : X.L.K)
    (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))
    (hsc : ∀ i, (Rn).IsCentral (centreSupp E hK hO hF root i (hostDB Y))) :
    ∃ l : X.L.K, l ≠ 0 ∧ ∑ i, (Rn).conj (X.ι (wholeHostCode Y).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹) •
      centreSupp E hK hO hF root i (hostDB Y) = l • (Rn).unit :=
  by
  have h := sum_centreSupp_smul_unit_of Y N R' X E hK hO (zWordCode Y) (wholeHostCode Y) hF root
    (hU_conv Y N R' X E hK hO root hroot) (cellVacSupport Y.M true * cellVacSupport Y.M false)
    (Nat.mul_ne_zero (cellVacSupport_pos Y.M true).ne' (cellVacSupport_pos Y.M false).ne')
    ((hostUnit₀_gram_cell Y).trans (natCast_mul_smul_eq _ _ _))
    (natCast_ne_zero_L (X := X) (CentresOneY).dB_pos.ne') hsc
  exact h

end HostSum

end SymPlGH.Evaluation.Odd.Record.RNatCell
