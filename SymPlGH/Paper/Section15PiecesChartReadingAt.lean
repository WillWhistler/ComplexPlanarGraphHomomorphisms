module

public import SymPlGH.Paper.Section15PiecesChartReadingActive
public import SymPlGH.Paper.Section15PiecesChartGramAppend
public import SymPlGH.Paper.Section15PiecesChartReadingRuns

/-!
# The physical reading and projection at a prescribed run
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wo" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WdL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "StD" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => frobRegAlg R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vec" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RLa" => ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IdW" => fun n => (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xp" => wordPastZero M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GLe" => fun e xs => (LA e ⊗ₖ (IdW) (List.length xs)) * Ps xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dp" => fun x e => LC e (Pr x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "chT" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gm" => chartStringGram M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₁" => fun e x => chartClosedGram (chartSliceArray B₀) (LC e (Pr x))

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => chartStepPass (Fin k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass V₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "BP" => R.carrierPass U₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "TP" => chartWordTransport M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "SA" => fun n => (Equiv.prodAssoc (Fin k) (Z₀).L ((Wd) n)).symm

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => OuterOpening (shoreFamily M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pj" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => chartGramChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "ITn" => fun n => (1 : Matrix ((Wd) n) ((Wd) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "WCU" => chartDomainWordUncut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PC" => fun B => bundlePassB M xfer roots conj keep positive d B [false,true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sp" => successiveCablePassage

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zp" => zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BP₀" => R.carrierPass (bundleJointCarrier lxfer Wc (BA))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "QW" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChL" => pieceStringChartLinear M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ew" => fun n => (LL k (Zw n) → ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ML" => fun μ n => liftChartProduct A₀ (QW n) (MW μ n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SL" => fun n s => liftChartStar A₀ (QW n) s

set_option quotPrecheck false in
set_option hygiene false in
local notation "RL" => fun μ n => liftChart A₀ (QW n) (placeSlice (MW μ n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA₀" => bundlePassB M xfer roots conj keep positive d (Z₀) [false, true]

variable {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => (ml * Uᴴ)
set_option maxHeartbeats 2000000

variable {e : Fin k → ℂ} (hc : Cp e)
    (he : LA e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct A₀ (frobRefPass R (U₀)) e)
    (xs : List (Cs.X pieceSort))


variable (p : Fin xs.length → PA) {c : ℂ}
    (hc0 : c ≠ 0) (hg : Gm e xs = c • StP e xs.length p)
    (hi : StP e xs.length p * StP e xs.length p = StP e xs.length p)
    (ha : (StP e xs.length p)ᴴ = StP e xs.length p)
    (Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ)
    (hSw : ∀ n, (∀ w, (Sl n w)ᴴ = ∑ j, Sw n j w • Sl n j) ∧
      (∀ w, (placeSlice (MW μ₀ n) w)ᴴ = ∑ j, Sw n j w • placeSlice (MW μ₀ n) j))


set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "uL" => fun n => chartPure UN (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "RPh" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SCh" => StringChartIso M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RunS" => (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR

set_option quotPrecheck false in
set_option hygiene false in
local notation "Hpt" => ChartGramPoints M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Hlet" => ChartGramLetters M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Under" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "HLAct" => ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R

variable (O : Ot) (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ f : Fin k → ℂ}
    (h : TSe O L k₀ e f) (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : RunS k₀ (L'.map fun a => (Pr a.1, a.2)))
    (hletter : HLAct O)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xr" => L'.map Prod.fst


set_option quotPrecheck false in
set_option hygiene false in
local notation "Kend" => CutAlgebra.stringEnd k₀ (L.map fun a => (Pr a.1, a.2))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xl" => L.map Prod.fst

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wct" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sel" => ChartSelectedProjections M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ofu" => fun e n p => StP e n p *ᵥ (uL) n

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZR" => fun (j : List (Cs.X pieceSort)) (g : Fin k → ℂ) (ps : Fin j.length → PA) => RPh g j ps μ₀ (Sw j.length) ((Ofu) g j.length ps)

set_option quotPrecheck false in
set_option hygiene false in
local notation "APT" => fun (a b : List (Cs.X pieceSort)) (ps : Fin a.length → PA) (pt : Fin b.length → PA) => chartAppendPairs a b ps pt

variable (hrun : RunS Kend (L'.map fun a => (Pr a.1, a.2))) (hch : Wct O (Xl) e f)

include h hL' hU hml hfl hSw in
/-- The projection, factorization and physical reading at a prescribed run. -/
theorem chart_reading_at (ys : List (Cs.X pieceSort)) (hy : Xr = ys)
    (p' : Fin ys.length → PA) (hchain : CT O ys e p') (hp : Sel e p') :
    (StP e ys.length p' * StP e ys.length p' = StP e ys.length p' ∧
      (StP e ys.length p')ᴴ = StP e ys.length p') ∧
    (∀ v : (Ew) ys.length, chT e ys (StP e ys.length p' *ᵥ v) = chT e ys v) ∧
    (ZR) ys e p' := by
  subst ys
  have hph := chart_reading_active_run M xfer roots conj keep positive d lxfer hpc hper R
    hU hml hfl Sw hSw O L h L' hL' p' hchain hp
  obtain ⟨-, -, -, -, -, -, hcut, -⟩ := h
  obtain ⟨hc', he'⟩ := chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O hcut
  have hP := chart_string_domain_proj_at M xfer roots conj keep positive d lxfer hpc hper R hc' _ p' hp
  obtain ⟨a, -, ha⟩ := chart_string_gram_chain M xfer roots conj keep positive d lxfer hpc hper R O (Xr) p' hchain
  exact ⟨hP, (chart_string_gram_consequences M xfer roots conj keep positive d lxfer hpc R
    hc' he' (Xr) p' ha hP.1).1, hph⟩

end SymPlGH.Paper.Section15Steps

