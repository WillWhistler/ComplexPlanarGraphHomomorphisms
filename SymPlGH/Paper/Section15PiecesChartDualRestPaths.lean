module

public import SymPlGH.Paper.Section15PiecesChartDualPathFacts

/-!
# The remaining string in the actual product and unit coordinates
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uvec" => unitVecNil M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dmn" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n : ℕ => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "insT" => fun b : Matrix (LL k V₁) (LL k []) ℂ =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Dw) (xs ++ ys).length) ((Dw) (xs ++ ys).length) ℂ)) *
    PS (xs ++ ys) * Ot ys xs (Ch f ys (Uv b)) * PS (xs ++ ys)


set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Met" => ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R


set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Krd" => koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par V₁) par₁ Ξ₁ Ξ'

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL₀).choose_spec.choose * (PL₀).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "hfl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RestI" => RestInputs M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1800000 in
/-- Assemble all of (T2e)(ii) on two consecutive paths.  The full reading
is built from the two readings at the split, retaining both dual factors. -/
theorem chart_dual_rest_paths (O : OuterOpening (shoreFamily M))
    {k₀ k₁ e f g : Fin k → ℂ} (he : CU O k₀ e) (hf : CU O k₁ f)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = dd • LA (RE (GG x)))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (hinv : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ) (hiw : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (hsplit : ChartSignedAppend.SplitAssoc ω) (hnil : ∀ j : ω.S V₁, (ω.split [] V₁ j).2 = j)
    (hx : WC O xs e f) (hy : WC O ys f g) (ht : WC O (xs ++ ys) e g)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA)
    (hp : PathG O xs e f p) (hp' : PathG O ys f g p')
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ)
    {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
    {par₁ : S₁ → ZMod 2} {par' : S' → ZMod 2}
    {Ξ₁ : (ω.S W₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ}
    {Ξ' : ((ω.carried τ).S V₁ → ℂ) →ₗ[ℂ] Matrix S' S' ℂ}
    {δ₁ δ₂ : ℂ}
    (RL₁ : DRead e ω xs p μ₀ (Sw xs.length) ((Uword) e xs.length p)
      (SPM e μ₀ xs.length) S₁ par₁ Ξ₁ dd δ₁)
    (RL' : DRead f (ω.carried τ) ys p' μ₀ (Sw ys.length) ((Uword) f ys.length p')
      (SPM f μ₀ ys.length) S' par' Ξ' dd δ₂)
    (hphys : Phys e (xs ++ ys) (chartAppendPairs xs ys p p') μ₀ (Sw (xs ++ ys).length)
      ((Uword) e (xs ++ ys).length (chartAppendPairs xs ys p p'))) :
    RestI e f ω τ xs ys := by
  have hc := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he).1
  have hd := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O hf).1
  have hpT := chart_close_path_append M xfer roots conj keep positive d lxfer hpc R O xs ys hp hp'
  let pT := chartAppendPairs xs ys p p'
  have hi := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O xs he hdd hR hp).1
  have hfac := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (xs ++ ys) he hdd hR hpT).2
  have hU := (PL₀).choose_spec.choose_spec.1
  have hml := (PL₀).choose_spec.choose_spec.2
  have hP := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 _ pT
  have hm := chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml e (xs ++ ys).length
  have hu := chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 _ pT
  have ha := chart_domain_append_transport M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 τ xs ys hx hinv hiw p p'
  have hg := chart_signed_glue M xfer roots conj keep positive d lxfer hpc hper R hU hml O hc he.1 hd hf.1 τ xs hx hinv hiw ω hsplit ys
  have hun := chart_signed_append_unit M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 hd hf.1 ω τ xs ys hx hinv hiw p p'
  have htot := chart_dual_append M xfer roots conj keep positive d lxfer hpc hper R e f ω τ hc.2.1 hc.1 xs ys
    p μ₀ _ _ _ S₁ par₁ Ξ₁ RL₁ p' μ₀ _ _ _ S' par' Ξ' RL' pT μ₀ _ _ hphys hP hm hu ha hg hun
  have hiT := chart_insert_physical M xfer roots conj keep positive d lxfer hpc hper R hfl₀ xs ys O hdd hL honto hc he.1 hd hf.1 hx τ hiw
    p p' pT ha hi hfac
  have hs₁ := RL₁.1.2.2.2.2.2.2.2
  have hr := t2eCoords_rest M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 ω τ xs ys p p' pT ha hphys.2.2.2.2.2.1 _
    hi RL₁.1.2.2.1.1 hs₁.2.2.2.2.2.2.1.1 hiT
  have htr := (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O xs hc hdd hR hL hx).1
  have mt : Met e ω (xs ++ ys) pT (δ₁ * δ₂) := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pT μ₀ _ _ _ _ _ _ _ _ hc htot
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O (xs ++ ys) hc hdd hR hL ht).2
  have ms : Met f (ω.carried τ) ys p' δ₂ := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys p' μ₀ _ _ _ _ _ _ _ _ hd RL'
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O ys hd hdd hR hL hy).2
  have hq := chart_dual_tail M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 ω τ xs ys p p' pT ha _ hi hiT hinv htr
    RL'.2.1 mt ms hnil RL₁ Ξ'
  exact ⟨p, μ₀, _, _, _, S₁, inferInstance, inferInstance, par₁, Ξ₁, RL₁.1,
    p', μ₀, _, _, _, S', inferInstance, inferInstance, par', Ξ', RL'.1,
    pT, μ₀, _, _, hphys, hP, hm, hu, ha, hg, hun, hiT, hr, hq, trivial⟩

end SymPlGH.Paper.Section15Steps

