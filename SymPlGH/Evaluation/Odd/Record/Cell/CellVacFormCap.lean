module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacUnitRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitScale
public import SymPlGH.Evaluation.Odd.Record.OCutMidCaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerAnchorR
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockCapMid
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized unscaled form of a vacuum is the nested cap cut by the vacuum projection (Lemmas 15.16 and 15.17)

Lemma 15.17 (the Frobenius form of a vacuum), Section 15 (the realized
unit and product of the probe), Lemma 15.16 (the middle caps of two blocks).

At the record, the realized unscaled form of the vacuum `b` is the adjoint of the realized unit after the realized
product. The product is `m⁻¹ e ∘ M ∘ (e ⊗ e)` with `M` the middle caps and `e` the realized vacuum projection; the unit
is `c` times the cut `C` of the nested cup by the realized position and lies in the range of `e`; `m` and `c` both have
value `|q|^(-1/2)`, so `conj c = m`. The position is a self-adjoint idempotent, so the adjoint cut is absorbed by
`M ∘ (e ⊗ e)`: `e` is fixed by `C`, and `C` on the outer letters passes the caps of the inner letters
(`RecordDatum.ocut_midCaps_proj`). The adjoint nested cup after the middle caps is the cap of the nested self-pairing of
the block word (`RNatCell.blockCap_eq_midCaps`). Hence the form is that cap cut by `e` on both legs
(`RNatCell.cellVacFormCap_of`, the input `hcX` of `RNatCell.cellChart_hchart_of_vac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.cw Notation.WY Notation.padIncl_2 Notation.posY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl Notation.UReal


/-- A closed arrow equal to `v v^*` is self-adjoint. -/
theorem adjoint_self_of_norm {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    (d : MonoidalDagger 𝒞) {M : 𝒞} {x p : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞} (v : 𝟙_ 𝒞 ⟶ M) (hv : v ≫ d.adjoint v = p) (h : x = p) :
    d.adjoint x = x := by
  subst h hv
  rw [d.adjoint_comp, d.adjoint_adjoint]

/-- The position of the realized unit of each probe is self-adjoint: it is `v v^*` for the seed `v`. -/
theorem cellUnitReal_pos_adjoint (b : Bool) : (EDagY).adjoint ((UReal) b).pos = ((UReal) b).pos := by
  cases b
  · ext1
    show (dB).adjoint ((UReal) false).pos.hom = ((UReal) false).pos.hom
    have h := cellUnitReal_pos_hom_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    kernel_exact adjoint_self_of_norm (dB) _ (Chains.EndAlgebra.FrobeniusProbe.SeedData.v_norm _) h
  · ext1
    show (dB).adjoint ((UReal) true).pos.hom = ((UReal) true).pos.hom
    have h := cellUnitReal_pos_hom_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    kernel_exact adjoint_self_of_norm (dB) _ (Chains.EndAlgebra.FrobeniusProbe.SeedData.v_norm _) h


/-- The realized position of each probe is idempotent at the record. -/
theorem posRec_idem (b : Bool) :
    RecordDatum.ocomp (RLaws) (posRec Y N R' X E hK hO b) (posRec Y N R' X E hK hO b) = posRec Y N R' X E hK hO b := by
  have hA := (cellUnitReal_pos Y b).1
  have hc := realWire_comp Y N R' X E hK hO (l := []) (l' := []) (l'' := []) hA hA ((EActY).comp_mem hA hA)
  exact hc.symm.trans (realWire_congr Y N R' X E hK hO (l := []) (l' := []) (cellUnitReal_pos Y b).2
    ((EActY).comp_mem hA hA) hA)

/-- The realized position of each probe is self-adjoint at the record. -/
theorem posRec_oadj (b : Bool) : RecordDatum.oadj (RLaws) (posRec Y N R' X E hK hO b) = posRec Y N R' X E hK hO b := by
  have hA := (cellUnitReal_pos Y b).1
  have hA' : (EDagY).adjoint ((UReal) b).pos ∈ (EActY).actual := (EActY).adjoint_mem hA
  exact (realWire_adjoint Y N R' X E hK hO (l := []) (l' := []) hA hA').symm.trans
    (realWire_congr Y N R' X E hK hO (l := []) (l' := []) (Y.cellUnitReal_pos_adjoint b) hA' hA)


set_option maxHeartbeats 1000000 in
/-- **The realized unscaled form of a vacuum is the nested cap of the block word cut by the vacuum projection on both
legs** (Lemmas 15.16 and 15.17): the input `hcX` of the mirror of the chart, for a vacuum whose realized
projection and realized position are opened bimodule maps. -/
theorem cellVacFormCap_of (snake : (Rn).Snake) (b : Bool) (hNe : CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hPb : (Rn).OBimod (RLaws) (posRec Y N R' X E hK hO b)) :
    CellVacFormCap Y N R' X E hK hO snake b := by
  -- the scale `m` of value `|q|^(-1/2)` in the field of the record
  obtain ⟨t, ht⟩ := Y.roots q le_rfl
  have hm : X.L.complexEmbedding (X.ι t⁻¹) = hadamardClassScale (Fin q) := by
    rw [X.hι, map_inv₀, ht]
    unfold hadamardClassScale balancedCopyScale
    rw [Fintype.card_fin, Complex.ofReal_inv]
  have hκ : X.L.complexEmbedding (X.ι t⁻¹) = ((UReal) b).κ := hm.trans (Y.cellUnitReal_κ b).symm
  have hconj : (Rn).conj (X.ι t⁻¹) = X.ι t⁻¹ := X.L.complexEmbedding.injective
    (((RLaws).conj_embedding _).trans (by rw [hm]; exact hadamardClassScale_adjoint))
  have hm0 : X.ι t⁻¹ ≠ 0 := fun h => by
    have h' := hm
    rw [h, map_zero] at h'
    exact (Y.cellUnitReal_κ b ▸ ((UReal) b).κ_ne) h'.symm
  have hid : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hU := cellUnitWord_actual Y b
  have hUa := (EActY).adjoint_mem hU
  have hM := vacMul_actual Y b
  have he := obimod_realNat Y N R' X E hK hO hid hNe
  have e1 := ocomp_realNat Y N R' X E hK hO hM hUa
  have e2 := oadj_realNat Y N R' X E hK hO hU hUa
  have hF := e1.symm.trans (congrArg (fun z => RecordDatum.ocomp (RLaws) z
    (realNat Y N R' X E hK hO ((((VacY) b).ιW ⊗ₘ ((VacY) b).ιW) ≫ (Detectors.Alpha.wordChain (LiftsY) b).mul ≫
      (AWY).adjoint ((VacY) b).ιW) hM)) e2.symm)
  have rU := realNat_cellUnitWord Y N R' X E hK hO b (X.ι t⁻¹) hκ
  have rM := realNat_vacMul₀ Y N R' X E hK hO b (X.ι t⁻¹) hm
  have rUe := (ocomp_realNat Y N R' X E hK hO hU hid).trans
    (realNat_of_eq Y N R' X E hK hO (Category.comp_id (cellUnitWord Y b)) _ hU)
  have ea := (oadj_realNat Y N R' X E hK hO hid ((EActY).adjoint_mem hid)).trans
    (realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_id (blockWord Y b)) _ hid)
  have hce := cellVacRec_cut Y N R' X E hK hO b
  have h₁ := RecordDatum.obimod_oadj (RLaws) (RecordDatum.obimod_ocup (RLaws) (cw false))
  have h₂ := RecordDatum.obimod_oadj (RLaws) (RecordDatum.obimod_ocup (RLaws) (cw true))
  have h2 := RecordDatum.ocut_midCaps_proj (laws := RLaws) (cw true) (cw false) he hPb h₁ h₂
    (Y.posRec_idem N R' X E hK hO b) (Y.posRec_oadj N R' X E hK hO b) hce
  have h3 := blockCap_eq_midCaps N R' X E snake (X.adjoinWireDatum_pivotalBends' E false)
  unfold CellVacFormCap
  have main := RecordDatum.form_eq_cap_of (laws := RLaws) (w := [cw true, cw false, cw true, cw false]) hF rM rU
    rUe ea h2 h3 hconj hm0
  kernel_exact main
end RNatCell

end SymPlGH.Evaluation.Odd.Record
