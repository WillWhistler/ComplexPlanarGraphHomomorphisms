module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostActDagger
public import SymPlGH.Evaluation.Odd.Record.ChartActDaggerOpened
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStar
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRecordSquares
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dagger law of the chart action of the uncut host, realized at the record (Lemma 15.17)

Lemma 15.17 (the
realization at the record), Lemma 15.16.

The realization at the record of the dagger law `cellHostAct_adjoint` of the action of the uncut host on `d` through
the chart `ι χ` of the host letters:

* `RNatCell.cellHostScale_conj_mul`: the scales of the product and the unit of the realized uncut host satisfy
  `ā b = 1` (`a` real, `a b = 1`);
* `RNatCell.realNat_coproductUnit`: the realization of the copairing `η₀ m₀*` is the copairing `η_H μ_H*` of the
  realized host;
* `RNatCell.cellHostAct_oadj`: **`a* = (a ⊗ e_H) ∘ (1_d ⊗ η_H μ_H*)`** for the realized action
  `a = rightActD ∘ (1_d ⊗ Φ ι)`;
* `RNatCell.cellHostAct_record_adjoint`: **the dagger law of `a` after `e_H` for the copairing `η_H μ_H*`** in the
  word category, the premise `hA` of `cellTurnedStar_of_chartAct`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

/-- An equation `x = c • y` with `c = 1` and `y = z` gives `x = z`. -/
theorem eq_trans_of_scale_one {M A : Type*} [One M] [SMul M A] {c : M} {x y z : A} (h : x = c • y) (hc : c = 1)
    (h1 : (1 : M) • y = y) (hy : y = z) : x = z := by
  subst hc
  exact h.trans (h1.trans hy)

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.WY

without_info_trees
open scoped Notation.padIncl_2

without_info_trees
open scoped Notation.posY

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
open scoped Notation.Mul₀Y_2

without_info_trees
open scoped Notation.Unit₀Y_2

without_info_trees
open scoped Notation.sY

without_info_trees
open scoped Notation.dB

without_info_trees
open scoped Notation.ιP

without_info_trees
open scoped Notation.dA

without_info_trees
open scoped Notation.RN

without_info_trees
open scoped Notation.KW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wt" => wireListWord Y [true]

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HL" => (Detectors.Alpha.liftHost (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm).obj

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "gH" => ((ιP) ≫ hostChartPad Y)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => ((Wt ◁ (gH)) ≫ cellRightActD Y)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "γA" => ((Unit₀Y) ≫ (dA).adjoint (Mul₀Y))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WQ" => RecordDatum.WordCat (RLaws)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "wR" => RecordDatum.wordRd (RLaws)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "ΦH" => RN (gH) ((EActY).comp_mem (cellHostIncl_actual_Y Y) (hostChartPad_actual Y))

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

/-- The copairing `u μ*` of a code on a word over the alphabet of the cell is actual. -/
theorem cellCode_copair_actual {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) :
    (u ≫ (dA).adjoint mu).hom ∈ (EActY).actual :=
  (EActY).comp_mem (CellWordCode.hu K) ((EActY).adjoint_mem (CellWordCode.hmu K))

without_info_trees
/-- **The scales of the realized uncut host satisfy `ā b = 1`**: the scale `a` of the product is real and `a b = 1`. -/
theorem cellHostScale_conj_mul :
    (Rn).conj (X.ι (KW).a_field.choose) * X.ι (KW).b_field.choose = 1 := by
  apply X.L.complexEmbedding.injective
  have ea : X.L.complexEmbedding (X.ι (KW).a_field.choose) = hostScaleA Y :=
    (X.hι _).trans (KW).a_field.choose_spec.2
  have eb : X.L.complexEmbedding (X.ι (KW).b_field.choose) = hostScaleB Y :=
    (X.hι _).trans (KW).b_field.choose_spec.2
  have hs : star (hostScaleA Y) = hostScaleA Y := by
    simp only [hostScaleA, RangeClosure.k, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hc : X.L.complexEmbedding ((Rn).conj (X.ι (KW).a_field.choose)) = hostScaleA Y :=
    ((RLaws).conj_embedding _).trans ((congrArg (starRingEnd ℂ) ea).trans ((starRingEnd_apply _).trans hs))
  exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) hc eb).trans ((hostScale_ab Y).trans (map_one _).symm))

without_info_trees
set_option maxHeartbeats 1000000 in
/-- **The realization of the copairing `η₀ m₀*` of the twisted vacuum is the copairing `η_H μ_H*` of the realized
uncut host.** -/
theorem realNat_coproductUnit (hγ : (γA).hom ∈ (EActY).actual) :
    RN (γA) hγ = RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO (KW)))
      (cellHostUnit Y N R' X E hK hO (KW)) := by
  have h := cellHost_coproductUnit Y N R' X E hK hO (KW)
  have h1 := eq_trans_of_scale_one h (cellHostScale_conj_mul Y N R' X E) (one_smul _ _)
    (congrArg (realNatAt Y N R' X E hK hO _ _ (cellWordEquiv Y N R' X E (𝟙_ _)))
      (appendIdx_cellWordEquiv Y N R' X E _ _))
  have e1 := realNatAt_cwOf Y N R' X E hK hO (γA) hγ (rfl : cellWord Y N R' X E (𝟙_ _) = _)
    (cellWord_tensor Y N R' X E _ _)
  have h' := h1.trans e1
  exact eq_of_heq ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq h'.symm))

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

without_info_trees
set_option maxHeartbeats 4000000 in
include hcup hpiv in
/-- **The adjoint of the realized action of the uncut host on `d`**: `a* = (a ⊗ e_H) ∘ (1_d ⊗ η_H μ_H*)` for
`a = rightActD ∘ (1_d ⊗ Φ ι)` (the realization of `cellHostAct_adjoint`). -/
theorem cellHostAct_oadj :
    RecordDatum.oadj (RLaws) (RecordDatum.chartActO (RLaws) (cw true) rfl
        (RN (gH) ((EActY).comp_mem (cellHostIncl_actual_Y Y) (hostChartPad_actual Y)))) =
      RecordDatum.ocomp (RLaws) (u := [cw true])
        (v := ([cw true] ++ cellHostWord Y N R' X E HL) ++ cellHostWord Y N R' X E HL)
        (RecordDatum.otensor (RLaws) (RecordDatum.chartActO (RLaws) (cw true) rfl
          (RN (gH) ((EActY).comp_mem (cellHostIncl_actual_Y Y) (hostChartPad_actual Y))))
          (cellHostE Y N R' X E hK hO (KW)))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
          (RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO (KW)))
            (cellHostUnit Y N R' X E hK hO (KW)))) := by
  have hg : (gH).hom ∈ (EActY).actual := (EActY).comp_mem (cellHostIncl_actual_Y Y) (hostChartPad_actual Y)
  have hTA : ((Wt ◁ (gH)) ≫ cellRightActD Y).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_whiskerLeft_cell Y Wt hg) (cellRightActD_actual Y hcup)
  have hγ : (γA).hom ∈ (EActY).actual :=
    cellCode_copair_actual Y (KW)
  have hTAa := (EActY).adjoint_mem hTA
  have hG3 : ((TA) ▷ HL).hom ∈ (EActY).actual := actual_whiskerRight_cell Y HL hTA
  have hG2 : ((α_ Wt HL HL).inv ≫ ((TA) ▷ HL)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_assocInv_cell Y Wt HL HL) hG3
  have hW : (Wt ◁ (γA)).hom ∈ (EActY).actual := actual_whiskerLeft_cell Y Wt hγ
  have hG1 : ((Wt ◁ (γA)) ≫ (α_ Wt HL HL).inv ≫ ((TA) ▷ HL)).hom ∈ (EActY).actual := (EActY).comp_mem hW hG2
  have hR : ((ρ_ Wt).inv ≫ (Wt ◁ (γA)) ≫ (α_ Wt HL HL).inv ≫ ((TA) ▷ HL)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_rightUnitorInv (EActY) _) hG1
  have S1 : RN (TA) hTA = RecordDatum.chartActO (RLaws) (cw true) rfl (RN (gH) hg) :=
    eq_of_heq (heq_realNat_rightAct Y N R' X E hK hO hcup hpiv (gH) hg)
  have S2 := (oadj_realNat Y N R' X E hK hO hTA hTAa).trans
    (realNat_of_eq Y N R' X E hK hO (Y.cellHostAct_adjoint) hTAa hR)
  have q1 := heq_realNat_rightUnitor_inv_comp Y N R' X E hK hO hG1 hR
  have q2 := (ocomp_realNat Y N R' X E hK hO hW hG2).symm
  have hG' : ((α_ Wt HL HL).hom ≫ (α_ Wt HL HL).inv ≫ ((TA) ▷ HL)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_assocHom_cell Y Wt HL HL) hG2
  have e3 := realNat_assoc_comp Y N R' X E hK hO hG2 hG'
  have e3' := realNat_of_eq Y N R' X E hK hO (Iso.hom_inv_id_assoc (α_ Wt HL HL) ((TA) ▷ HL)) hG' hG3
  have q3 := ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e3.symm)).trans (heq_of_eq e3')
  have q4 := (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id (TA) HL).symm hG3
    (actual_tensorHom_cell Y hTA ((EActY).id_mem _))).trans
      (realNat_tensorHom Y N R' X E hK hO hTA ((EActY).id_mem _)))).trans (RecordDatum.heq_ocast _ _ _)
  have q5 := (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom Wt (γA)).symm hW
    (actual_tensorHom_cell Y ((EActY).id_mem _) hγ)).trans
      (realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) hγ))).trans ((RecordDatum.heq_ocast _ _ _).trans
        (heq_of_eq (congrArg (fun z => RecordDatum.otensor (RLaws) z (RN (γA) hγ))
          (realNat_id_wireSingle Y N R' X E hK hO true))))
  have q := RecordDatum.heq_ocomp (laws := RLaws) rfl rfl rfl (q3.trans q4) q5
  have fin := eq_of_heq ((heq_of_eq S2).trans (q1.trans ((heq_of_eq q2).trans q)))
  have c := realNat_coproductUnit Y N R' X E hK hO hγ
  have eE : RN (𝟙 HL) ((EActY).id_mem _) = cellHostE Y N R' X E hK hO (KW) :=
    realNat_of_eq Y N R' X E hK hO (wholeHostCode_e Y).symm _ (CellWordCode.he (KW))
  have hT1 := RecordDatum.heq_otensor (laws := RLaws) rfl rfl rfl rfl (heq_of_eq S1) (heq_of_eq eE)
  have hT2 := RecordDatum.heq_otensor (laws := RLaws) rfl rfl rfl rfl
    (HEq.refl (RecordDatum.oid (RLaws) [cw true])) (heq_of_eq c)
  have H := RecordDatum.heq_ocomp (laws := RLaws) rfl rfl rfl hT1 hT2
  have fin2 := fin.trans (eq_of_heq H)
  have fin3 := (congrArg (RecordDatum.oadj (RLaws)) S1).symm.trans fin2
  exact fin3

without_info_trees
set_option maxHeartbeats 4000000 in
include hcup hpiv in
/-- **The dagger law of the realized action of the uncut host on `d` after its projection** (Lemma 15.17): the
adjoint of `(1_d ⊗ e_H) a` inserts the copairing `η_H μ_H*` and acts, for `a = rightActD ∘ (1_d ⊗ Φ ι)`. -/
theorem cellHostAct_record_adjoint (hΦ : (Rn).OBimod (RLaws) (ΦH))
    (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X E (CellWordCode.muOf (KW)))
    (hNu : CellNatural Y N R' X E (CellWordCode.uOf (KW))) :
    (RecordDatum.wordDagger (RLaws)).adjoint (((⟨[cw true]⟩ : WQ) ◁ wR (cellHostE Y N R' X E hK hO (KW))) ≫
        wR (RecordDatum.chartActO (RLaws) (cw true) rfl (ΦH))) =
      (ρ_ (⟨[cw true]⟩ : WQ)).inv ≫ ((⟨[cw true]⟩ : WQ) ◁ (wR (cellHostUnit Y N R' X E hK hO (KW)) ≫
          (RecordDatum.wordDagger (RLaws)).adjoint (wR (cellHostMul Y N R' X E hK hO (KW))))) ≫
        (α_ (⟨[cw true]⟩ : WQ) ⟨cellHostWord Y N R' X E HL⟩ ⟨cellHostWord Y N R' X E HL⟩).inv ≫
        (wR (RecordDatum.chartActO (RLaws) (cw true) rfl (ΦH)) ▷ (⟨cellHostWord Y N R' X E HL⟩ : WQ)) := by
  have hg : (gH).hom ∈ (EActY).actual := (EActY).comp_mem (cellHostIncl_actual_Y Y) (hostChartPad_actual Y)
  have hγ : (γA).hom ∈ (EActY).actual :=
    cellCode_copair_actual Y (KW)
  have he := CellWordCode.he (KW)
  have hEb := obimod_cellHostE Y N R' X E hK hO (KW) hNe
  have hμ := obimod_cellHostMul Y N R' X E hK hO (KW) hNm
  have hη := obimod_cellHostUnit Y N R' X E hK hO (KW) hNu
  have hΦE : RecordDatum.ocomp (RLaws) (RN (gH) hg) (cellHostE Y N R' X E hK hO (KW)) = RN (gH) hg :=
    (ocomp_realNat Y N R' X E hK hO he hg).trans
      (realNat_of_eq Y N R' X E hK hO (Category.id_comp (gH)) _ hg)
  have hγE : RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO (KW))
      (cellHostE Y N R' X E hK hO (KW)))
        (RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO (KW)))
          (cellHostUnit Y N R' X E hK hO (KW))) =
      RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO (KW)))
        (cellHostUnit Y N R' X E hK hO (KW)) := by
    have c := realNat_coproductUnit Y N R' X E hK hO hγ
    have t := realNat_tensorHom Y N R' X E hK hO he he
    have u := ocomp_realNat Y N R' X E hK hO hγ (actual_tensorHom_cell Y he he)
    have v := realNat_of_eq Y N R' X E hK hO
      ((congrArg (fun f => (γA) ≫ f) (MonoidalCategory.id_tensorHom_id HL HL)).trans (Category.comp_id (γA)))
      ((EActY).comp_mem hγ (actual_tensorHom_cell Y he he)) hγ
    have k : RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO (KW))
        (cellHostE Y N R' X E hK hO (KW))) (RN (γA) hγ) = RN (γA) hγ :=
      eq_of_heq ((RecordDatum.heq_ocomp (laws := RLaws) rfl rfl rfl
        ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq t.symm)) HEq.rfl).trans (heq_of_eq (u.trans v)))
    exact (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO (KW))
      (cellHostE Y N R' X E hK hO (KW)))) c.symm).trans (k.trans c)
  have hA := cellHostAct_oadj Y N R' X E hK hO hcup hpiv
  have r := RecordDatum.chartActO_adjoint_of_oadj rfl hΦ hEb hμ hη hΦE hγE hA
  exact r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
