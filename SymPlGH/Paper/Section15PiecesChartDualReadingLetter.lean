module

public import SymPlGH.Paper.Section15PiecesChartDualReadingMetric
public import SymPlGH.Paper.Section15PiecesChartDualLetterTrace
public import SymPlGH.Paper.Section15PiecesChartDualSignedLetter
public import SymPlGH.Paper.Section15PiecesChartDualMulSingle
public import SymPlGH.Paper.Section15PiecesChartClosePoint
public import SymPlGH.Paper.Section15PiecesChartMulLift
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne

/-!
# The one-letter reading from a signed pair
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DV" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RLaws" => ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Spm" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UV" => fun u e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su u n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => (PL₀).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "ml₀" => (PL₀).choose_spec.choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((ml₀) * (U₀)ᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PM" => zeroPairMulWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PU" => zeroPairUnitCol M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SM" => strProdMat M xfer roots conj keep positive d hpc

open SymPlGH.Algebra.SuperStar

set_option maxHeartbeats 1200000 in
/-- Reading a single active letter with the actual product, unit and projection. -/
theorem chart_dual_reading_letter (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (x : Cs.X pieceSort) (ω : CutSignedCoords (Kc e))
    (i j : Cs.X centreSortJ) {r : ℕ} (Sw : Matrix (WL (zw 1)) (WL (zw 1)) ℂ)
    (hp : Phys e [x] (fun _ => (i,j)) μ₀ Sw ((Uword) e 1 (fun _ => (i,j))))
    (h : CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x e i j r) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw 1) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
      DRead e ω [x] (fun _ => (i,j)) μ₀ Sw ((Uword) e 1 (fun _ => (i,j)))
        (Spm e μ₀ 1) S par Ξ (r : ℂ) δ := by
  obtain ⟨p, q', hpq, Sg, Φ, J, hJ, hQ, hγ, hmul, c, hc', hu, _⟩ := h
  obtain ⟨-, -, hb, hv⟩ := chart_close_point M xfer roots conj keep positive d lxfer hpc hper R O hc hC ω i j
  have hJu := chart_dual_unit J hQ hu (hb.symm.trans hv)
  obtain ⟨htrace, hnorm⟩ := chart_dual_letter_trace hpq Φ J hJ hJu
  have hproj := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    1 (fun _ => (i, j))
  have hact : ∀ W : List Obj, Rt W e = Lf W e :=
    wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC
  have hpr := chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R
    (PL₀).choose_spec.choose_spec.1 (PL₀).choose_spec.choose_spec.2 e 1
  have ho := chart_string_unit_col_mem M xfer roots conj keep positive d lxfer hpc hper R
    (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec hc.1 1 _ hproj
  have hId := chart_dual_unit_product M xfer roots conj keep positive d lxfer hpc R e [x]
    (fun _ => (i,j)) μ₀ Sw _ hp
  have hPP : J * Jᴴ = ω.ω (zw 1) (zw 1) (DP e 1 (fun _ => (i,j))) := by
    rw [chart_string_domain_single M xfer roots conj keep positive d lxfer hpc R O hc hC]
    exact hQ
  have hm : Spm e μ₀ 1 = Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ PM) := by
    unfold strProdMap
    rw [chart_dual_mul_single]
    rfl
  rw [← hm] at hmul
  have hs := chart_dual_signed_letter M xfer roots conj keep positive d lxfer hpc hper R e ω hc.2.1
    hc.1 hact [x] (fun _ => (i,j)) μ₀ Sw _ hproj hpr ho hId Sg Φ J hJ hPP hγ hmul hc' hJu
  refine ⟨Fin p ⊕ Fin q', inferInstance, inferInstance, pqPar p q', _, star c * c,
    readingLaws_of_phys_signed M xfer roots conj keep positive d lxfer hpc hper R
      e ω [x] _ μ₀ Sw _ _ _ _ _ hp hs, mul_ne_zero (star_ne_zero.mpr hc') hc', ?_, fun a _ _ => htrace a⟩
  exact hnorm.trans (pow_one _).symm

end SymPlGH.Paper.Section15Steps

