module

public import SymPlGH.Paper.Section15PiecesChartDualRestPaths
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsFinal

/-!
# The rest of the string from all run readings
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

set_option maxHeartbeats 1400000 in
/-- A dual reading on all runs supplies the rest of the string, keeping the
prefix and suffix choices fixed in the whole physical reading. -/
theorem chart_dual_rest_runs (O : OuterOpening (shoreFamily M))
    {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ)
    (Hruns : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (Kc c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        DRead c ω (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length)
          ((Uword) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length) S par Ξ (r : ℂ) δ)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    (hinv : InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ)
    (hiw : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ)
    (hsplit : ChartSignedAppend.SplitAssoc ω)
    (hnil : ∀ n (j : ω.S (zw n)), (ω.split [] (zw n) j).2 = j)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2)))
      (L'.map fun p => (GG p.1, p.2))) :
    RestI e f ω τ (L.map Prod.fst) (L'.map Prod.fst) := by
  have hx := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨hl, hr', hclose, honto, hk₀, hL₀, he, hf, _⟩ := id h
  have hk₁ := chart_string_runs_end hk₀ hL₀
  obtain ⟨g, hrch⟩ := stringReach_of_runs M xfer roots conj keep positive d lxfer hpc hper R O hl hr' L' hk₁ hL' hf
  have hs := t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hl hr' hclose honto L' hk₁ hL' hf hrch
  have hy := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L' hs
  have hdd : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  obtain ⟨p, hp⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O _ hdd hR hletter hx
  obtain ⟨p', hp'⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O _ hdd hR hletter hy
  have hpT := chart_close_path_append M xfer roots conj keep positive d lxfer hpc R O _ _ hp hp'
  have ht := t2Setting_append_join M xfer roots conj keep positive d lxfer hpc hper R O L L' h hs
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O (L ++ L') ht
  have hfull := Hruns (L ++ L') k₀ e g ht ω
  rw [List.map_append] at hw hfull
  obtain ⟨S₁, i₁, d₁, par₁, Ξ₁, δ₁, R₁⟩ := Hruns L k₀ e f h ω p hp
  obtain ⟨S', i', d', par', Ξ', δ', R'⟩ := Hruns L' _ f g hs (ω.carried τ) p' hp'
  obtain ⟨S₀, i₀, d₀, par₀, Ξ₀, δ₀, R₀⟩ := hfull _ hpT
  obtain ⟨a, b, c, g', i, j, l, _⟩ := R₀.1
  exact chart_dual_rest_paths M xfer roots conj keep positive d lxfer hpc hper R O he hf hdd hR hL honto ω τ _ _ hinv hiw hsplit (hnil _)
    hx hy hw p p' hp hp' Sw R₁ R' ⟨a, b, c, g', i, j, l⟩

end SymPlGH.Paper.Section15Steps

