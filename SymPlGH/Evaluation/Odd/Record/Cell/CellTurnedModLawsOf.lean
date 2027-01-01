module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseCharts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseReturns
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeBaseCross
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseChartsRecord
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The turned base actions of the cell are modules for the crossed product of the host (Lemma 15.17)

Lemmas 15.16 and 15.17 and Section 15.

* `RNatCell.cellTurnedModLaws_of`: **the turned left actions on `d` and the turned right actions on `dᵛ` of the
  realized passages and charts of the two blocks are modules for the crossed product of the host at the turned
  scale**, from the inputs of the crossed product, the naturality of the strand passes, the vacuum identities and
  products, the block passes and the charts.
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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {Y : RNatCell S C finite} {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.RN Notation.bwl_ADY_etc Notation.Rb_3 Notation.lawsb_3 Notation.dW_2 Notation.BW_MW
  Notation.PdW_PvW Notation.mulY

/-! ### The returns over `dᵛ` -/

open scoped Notation.Pf_adjA Notation.Ut_Uf Notation.κY

/-- The reading of the realized self-passage product of the vacuum `b` is the reading of the realized self-passage
followed by the reading of the realized unscaled product. -/
theorem wordRd_cellBlockSelfMul (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (b : Bool) (hM : (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual)
    (hm : (mulY b).hom ∈ (EActY).actual) (hNX : CellNatural Y N R' X E ((StrandY b).pass (blockWord Y b)))
    (hNm : CellNatural Y N R' X E (mulY b)) :
    RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) hM) =
      RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO b b) ≫ RecordDatum.wordRd (lawsb) (RN (mulY b) hm) := by
  have hp := cellStrand_pass_actual Y b (blockWord Y b)
  have e0 : RN (cellHostBlockSelfMul Y b) hM =
      RecordDatum.ocomp (lawsb) (RN (mulY b) hm) (cellCross Y N R' X E hK hO b b) := by
    kernel_exact (ocomp_realNat Y N R' X E hK hO hp hm).symm
  have e2 := RecordDatum.wordRd_ocomp (lawsb) (obimod_realNat Y N R' X E hK hO hp hNX)
    (obimod_realNat Y N R' X E hK hO hm hNm)
  kernel_exact (congrArg (RecordDatum.wordRd (lawsb)) e0).trans e2

section
variable {K : Type*} [Semiring K] {V : Type*} [Category* V] [Preadditive V] [Linear K V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear K V] {B D : V}
  {m n : B ⊗ B ⟶ B} {c : K}

private theorem scaled_pass_left {p : B ⊗ D ⟶ D ⊗ B}
    (e : n = c • m)
    (h : (m ▷ D) ≫ p =
      (α_ B B D).hom ≫ (B ◁ p) ≫ (α_ B D B).inv ≫ (p ▷ B) ≫ (α_ D B B).hom ≫ (D ◁ m)) :
    (n ▷ D) ≫ p =
      (α_ B B D).hom ≫ (B ◁ p) ≫ (α_ B D B).inv ≫ (p ▷ B) ≫ (α_ D B B).hom ≫ (D ◁ n) := by
  rw [e]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, h]

private theorem scaled_pass_right {p : D ⊗ B ⟶ B ⊗ D}
    (e : n = c • m)
    (h : (D ◁ m) ≫ p =
      (α_ D B B).inv ≫ (p ▷ B) ≫ (α_ B D B).hom ≫ (B ◁ p) ≫ (α_ B B D).inv ≫ (m ▷ D)) :
    (D ◁ n) ≫ p =
      (α_ D B B).inv ≫ (p ▷ B) ≫ (α_ B D B).hom ≫ (B ◁ p) ≫ (α_ B B D).inv ≫ (n ▷ D) := by
  rw [e]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, h]

end
private theorem scaled_self_cross {V : Type*} [Category V] [Preadditive V] [Linear ℂ V]
    {A B D : V} {f : A ⟶ B} {g : B ⟶ D} {r : A ⟶ D} (c : ℂ) (h : r = f ≫ g) :
    f ≫ (c • g) = c • r := by
  rw [Linear.comp_smul, h]

set_option maxHeartbeats 3300000 in
/-- **The turned base actions of the cell are modules for the crossed product of the host at the turned scale**
(Lemma 15.17): for every input `hA` of the crossed product, with `c` the scale of the pad algebra
(`ξ c² = a`), the turned left actions on `d` and the turned right actions on `dᵛ` of the realized passages and charts
of the two blocks are modules for the crossed product of `c` times the realized self-passage products through the
realized native twist. -/
theorem cellTurnedModLaws_of (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (hA : CellHostCrossInputs Y N R' X E) (hcup : cupWire Y ∈ (EActY).actual)
    (hpiv : (Rn).PivotalBends') (hNS : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNX : ∀ x b, CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b)))
    (hNB : ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b)) (hNm : ∀ b, CellNatural Y N R' X E (mulY b)) :
    CellTurnedModLaws hK hO hA (cellTurnedScale Y X) := by
  have hs := cellHostPadScale_field Y N R' X
  let c := hs.choose
  have hc := hs.choose_spec.1
  have hξ := hs.choose_spec.2
  have hm : ∀ b, (mulY b).hom ∈ (EActY).actual := fun b => ((VacY) b).mul₀_actual
  have hp := fun b => obimod_bentPassD₀ Y N R' X E hK hO b (hNB b true)
  have hq := fun b => obimod_bentPassDv₀ Y N R' X E hK hO b (hNB b false)
  have hF : ∀ b, (Rb).OBimod (lawsb) (cellChartRec Y N R' X E hK hO b) :=
    fun b => obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) (hNC b)
  have hκ₀ := obimod_cellBentTwist₀ hK hO hA
  have h₁₀ := obimod_cellBentBlockMul₀ hK hO hA c true
  have h₂₀ := obimod_cellBentBlockMul₀ hK hO hA c false
  have eκ : RecordDatum.wordRd (lawsb) (cellBentTwist₀ hK hO hA) =
      RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO false true) := by
    kernel_refl
  have hW := fun b => wordRd_cellBlockSelfMul hK hO b (hA.actual_mul b) (hm b) (hNX b b) (hNm b)
  have eτm := fun b => scaled_self_cross (X.L.complexEmbedding c) (hW b)
  have eM : ∀ b, RecordDatum.wordRd (lawsb) (cellBentBlockMul₀ hK hO hA c b) =
      RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO b b) ≫
        (X.L.complexEmbedding c • RecordDatum.wordRd (lawsb) (RN (mulY b) (hm b))) := by
    intro b
    have hB := RecordDatum.obimod_ocast
      ((cellWord_tensor Y N R' X E ((VacY) b).alg.obj ((VacY) b).alg.obj).symm.trans
        (congrArg₂ (· ++ ·) (cellWord_vac_bent Y N R' X E b) (cellWord_vac_bent Y N R' X E b)))
      (cellWord_vac_bent Y N R' X E b)
      (obimod_realNat Y N R' X E hK hO (hA.actual_mul b) (hA.natural_mul b))
    have t1 : RecordDatum.wordRd (lawsb) (cellBentBlockMul₀ hK hO hA c b) =
        X.L.complexEmbedding c • RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) (hA.actual_mul b)) := by
      kernel_exact RecordDatum.wordRd_smul (lawsb) c hB (obimod_smul c hB)
    kernel_exact t1.trans (eτm b).symm
  have hFm := fun b => cellTurned_chartMul Y N R' X E hK hO hcup hpiv b hNC (hm b) (hNm b) c hc
  have hμ := cellTurned_chartTwist Y N R' X E hK hO hcup hpiv hNC hA.actual_twist hA.natural_twist
  have hcμ := cellTurned_chartTwistBack Y N R' X E hK hO hcup hpiv hNC (cellStrand_pass_actual Y true _)
    (hNX true false)
  have nD := fun x b => cellTurned_passD_natural Y N R' X E hK hO hcup hpiv x b (hNS x) (hNS b) (hNB x true)
    (hNC b) (hNX x b)
  have nDv := fun x b => cellTurned_passDv_natural Y N R' X E hK hO hcup hpiv x b (hNS x) (hNS b) (hNB x false)
    (hNC b) (hNX x b)
  have fD := fun b => cellTurned_mulFlip_d Y N R' X E hK hO b (hA.actual_mul b) (hA.natural_mul b) (hNS b)
    (hNB b true)
  have fDv := fun b => cellTurned_mulFlip_dv Y N R' X E hK hO b (hA.actual_mul b) (hA.natural_mul b) (hNS b)
    (hNB b false)
  have bD := cellTurned_braid_d Y N R' X E hK hO hcup hpiv hNS (fun b => hNB b true) (hNX false true)
  have bDv := cellTurned_braid_dv Y N R' X E hK hO hNS (fun b => hNB b false) (hNX false true)
  have pL := fun b => scaled_pass_left (eτm b) (fD b)
  have pR := fun b => scaled_pass_right (eτm b) (fDv b)
  have hd : (Rb).dual ((Rb).dual dW) = dW := by kernel_refl
  let mm := fun b => X.L.complexEmbedding c • RecordDatum.wordRd (lawsb) (RN (mulY b) (hm b))
  let tx := fun b b' => RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO b b')
  refine ⟨c, hξ, ?_, ?_⟩
  · have a := crossApp% (@RecordDatum.oLeftModLaw_base_of_charts_cross) X.L (Rb) (lawsb) (dW) hd
      (fun b => bentPassD₀ Y N R' X E hK hO b) (fun b => cellChartRec Y N R' X E hK hO b) hp hF
      (cellBentTwist₀ hK hO hA) (cellBentBlockMul₀ hK hO hA c true) (cellBentBlockMul₀ hK hO hA c false)
      hκ₀ h₁₀ h₂₀ (mm true) (mm false) (tx true true) (tx false false) (tx false true) (tx true false)
      eκ (eM true) (eM false)
      (hFm true) (hFm false) (nD true true) (pL true) (nD false false) (pL false) (nD false true) (nD true false) bD
      hμ hcμ
    kernel_exact a
  · have a := crossApp% (@RecordDatum.oRightModLaw_base_of_charts_cross) X.L (Rb) (lawsb) (dW) hd
      (fun b => bentPassDv₀ Y N R' X E hK hO b) (fun b => cellChartRec Y N R' X E hK hO b) hq hF
      (cellBentTwist₀ hK hO hA) (cellBentBlockMul₀ hK hO hA c true) (cellBentBlockMul₀ hK hO hA c false)
      hκ₀ h₁₀ h₂₀ (mm true) (mm false) (tx true true) (tx false false) (tx false true) (tx true false)
      eκ (eM true) (eM false)
      (hFm true) (hFm false) (nDv true true) (pR true) (nDv false false) (pR false) (nDv true false)
      (nDv false true) bDv hμ hcμ
    kernel_exact a

end RNatCell

open scoped Notation.NC

set_option maxHeartbeats 950000 in
/-- **The module laws of the base turned actions at the cell's own codes** (Lemmas 15.16 and 15.17 and Section 15):
the passages and the products of the strands are natural at the comparison codes on their
sub-codes, whose realizations are bridged. -/
theorem RNatCell.cellTurnedModLaws_ownCodes {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite)
    {Lc : RNatSort → LeftOpenedCode S} (hLc : cell.OwnCodes Lc) (L : CrossLaws (cellCodes cell Lc))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι) (hA : RNatCell.CellHostCrossInputs cell (NC) R' X E)
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X E) (hNC : RNatCell.ChartsNatural cell (NC) R' X E) :
    RNatCell.CellTurnedModLaws hK hO hA (RNatCell.cellTurnedScale cell X) := by
  revert L
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, rfl⟩ := hLc
  intro L Cd R' X E hK hO hA hNB hNC
  have hbr : ∀ t, RNatCell.RealizedBridge cell (cell.sortRealized (cell.cellSorts Hg Hz' comp t) hper') := by
    intro t
    cases t with
    | grade => exact RNatCell.realizedBridge_of_sortBridge cell (cell.gradeSortBridge Hg) hper'
    | centre =>
      kernel_exact RNatCell.realizedBridge_of_sortBridge cell (cell.centreSortBridge (kcast% Hz')) hper'
    | comp j => kernel_exact hB j
  exact RNatCell.cellTurnedModLaws_of hK hO hA (RNatCell.cupWire_actual cell) (X.adjoinWireDatum_pivotalBends' _ false)
    (fun b => RNatCell.cellNatural_strandId_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr b)
    (fun x b => RNatCell.cellNatural_strandPass_block_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr
      x b) hNB hNC
    (fun b => RNatCell.cellNatural_vacMul_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr b)

/-- **The inputs of the turned base laws at the cell's own codes** (Lemmas 15.16 and 15.17 and Section 15): for every
input of the crossed product of the host, the base turned actions are modules for it at the
turned scale, the strand passes through the vacua, the vacuum identities and the vacuum products being natural at the
bridges of the cell's own codes. -/
theorem rnatCellTurnedInputs_of : RNatCellTurnedInputs := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr hw hc₀ hA
  kernel_exact crossApp% (@RNatCell.cellTurnedModLaws_ownCodes) q P Rp D s C finite pair inR inL S cell Lc hLc L Cd k'
    R' X (H.refinedExtended HL LR) hK hO hA hNB hNC

end SymPlGH.Evaluation.Odd.Record
