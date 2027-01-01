module

public import SymPlGH.Paper.Section15PiecesChartDualRuns
public import SymPlGH.Paper.Section15PiecesChartSignedGlue
public import SymPlGH.Paper.Section15PiecesChartSignedAppendUnit
public import SymPlGH.Paper.Section15PiecesChartDomainTransport

/-!
# The step of a signed reading along a run

At the cut between the first letter and the remaining run the inverse
reading transports the second domain. The projected unit and graded
product use the same decomposition of signed coordinates.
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
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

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
local notation "oneV" => fun (c : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  StP c n p *ᵥ chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc (uF) n)

set_option maxHeartbeats 1300000 in
/-- The six gluing conditions in the induction on runs for the chosen
bundle product and unit. -/
theorem chart_dual_run_step (O : OuterOpening (shoreFamily M))
    (hsplit : ∀ (c : Fin k → ℂ) (ω : CutSignedCoords (CL c)), ChartSignedAppend.SplitAssoc ω) :
    ∀ (x : Cs.X pieceSort) (k₁ : Fin k → ℂ) (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c c₁ f : Fin k → ℂ),
      TSe O [(x, k₁)] kk c c₁ → TSe O L k₁ c₁ f →
      ∀ (τ : CalcReading (CL c) (CL c₁)),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      ∀ (ω : CutSignedCoords (CL c)) (p₁ : Fin 1 → PA) (p₂ : Fin (L.map Prod.fst).length → PA),
      PathG O [x] c c₁ p₁ → PathG O (L.map Prod.fst) c₁ f p₂ →
      StP c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂) ∈
          (CL c).maps (zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length) ∧
        SPM c μ₀ ([x] ++ L.map Prod.fst).length ∈
          (CL c).maps (zw ([x] ++ L.map Prod.fst).length ++ zw ([x] ++ L.map Prod.fst).length)
            (zw ([x] ++ L.map Prod.fst).length) ∧
        vecCol M xfer roots conj keep positive d lxfer hpc R (zw ([x] ++ L.map Prod.fst).length)
            ((oneV) c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)) ∈
          (CL c).maps [] (zw ([x] ++ L.map Prod.fst).length) ∧
        (StP c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc [x] (L.map Prod.fst)))).symm
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc [x] (L.map Prod.fst)))).symm =
          liftWordProd M xfer roots conj keep positive d lxfer hpc R (StP c [x].length p₁)
            (τ.τ (zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length) (StP c₁ (L.map Prod.fst).length p₂)) ∧
        GradedGlue (splitT M xfer roots conj keep positive d lxfer hpc hper R c ω [x] (L.map Prod.fst))
          (ω.par (zw [x].length)) (ω.par (zw (L.map Prod.fst).length))
          (ω.ω (zw [x].length ++ zw [x].length) (zw [x].length) (SPM c μ₀ [x].length))
          (ω.split (zw [x].length) (zw [x].length))
          ((ω.carried τ).ω (zw (L.map Prod.fst).length ++ zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length)
            (SPM c₁ μ₀ (L.map Prod.fst).length))
          (ω.split (zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length))
          (ω.ω (zw ([x] ++ L.map Prod.fst).length ++ zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length)
            (SPM c μ₀ ([x] ++ L.map Prod.fst).length))
          (ω.split (zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length)) ∧
        stringColOf (ω.ω [] (zw ([x] ++ L.map Prod.fst).length) (vecCol M xfer roots conj keep positive d lxfer hpc R
            (zw ([x] ++ L.map Prod.fst).length)
            ((oneV) c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)))) =
          tensV (splitT M xfer roots conj keep positive d lxfer hpc hper R c ω [x] (L.map Prod.fst))
            (stringColOf (ω.ω [] (zw [x].length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw [x].length)
              ((oneV) c [x].length p₁))))
            (stringColOf ((ω.carried τ).ω [] (zw (L.map Prod.fst).length) (vecCol M xfer roots conj keep positive d lxfer hpc R
              (zw (L.map Prod.fst).length) ((oneV) c₁ (L.map Prod.fst).length p₂)))) := by
  intro x k₁ L kk c c₁ f h₁ h₂ τ hinv hiw ω p₁ p₂ _ _
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O [(x,k₁)] h₁
  have hf := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h₂
  have hch := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O [(x,k₁)] h₁
  obtain ⟨-, -, -, -, -, -, hC, -⟩ := h₁
  obtain ⟨-, -, -, -, -, -, hF, -⟩ := h₂
  have hU := (PL₀).choose_spec.choose_spec.1
  have hml := (PL₀).choose_spec.choose_spec.2
  have hfl := (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
      O hc hC.1 _ _
  · exact chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R
      hU hml c ([x] ++ L.map Prod.fst).length
  · exact chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R
      hfl O hc hC.1 _ _
  · exact chart_domain_append_transport M xfer roots conj keep positive d lxfer hpc hper R O
      hc hC.1 hf hF.1 τ [x] (L.map Prod.fst) hch hinv hiw p₁ p₂
  · exact chart_signed_glue M xfer roots conj keep positive d lxfer hpc hper R
      hU hml O hc hC.1 hf hF.1 τ [x] hch hinv hiw ω (hsplit c ω) (L.map Prod.fst)
  · exact chart_signed_append_unit M xfer roots conj keep positive d lxfer hpc hper R
      hfl O hc hC.1 hf hF.1 ω τ [x] (L.map Prod.fst) hch hinv hiw p₁ p₂

end SymPlGH.Paper.Section15Steps
