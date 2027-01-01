module

public import SymPlGH.Paper.Section15PiecesChartFixedSummand
public import SymPlGH.Paper.Section15PiecesChartFixedTensor
public import SymPlGH.Paper.Section15PiecesChartFixedYB
public import SymPlGH.Paper.Section15PiecesChartStringGramStep

/-!
# Transport of the two numbered summands together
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

set_option maxHeartbeats 960000 in
/-- The uncut projection of a pair of numbered summands passes through the first
doubled wire. The numbering grades at the two ends need not be identified. -/
theorem chart_fixed_letter (i j : Cs.X centreSortJ) :
    MatrixPassNatural (Sp CP ((PC) Z₀)) (Sp CP ((PC) Z₀)) (Dm UN i j) := by
  have h := chart_fixed_tensor CP ((PC) BA) ((PC) BA) BP₀ (Zp i) (Zp j)
    (chart_fixed_summand M xfer roots conj keep positive d lxfer hpc R i)
    (chart_fixed_summand M xfer roots conj keep positive d lxfer hpc R j)
    (chart_fixed_yb M xfer roots conj keep positive d lxfer hpc R BA)
    (chart_fixed_yb_adj M xfer roots conj keep positive d lxfer hpc R BA)
  have hh := ((chart_fixed_juxt_star M xfer roots conj keep positive d lxfer hpc R).mul h).mul
    (chart_fixed_juxt M xfer roots conj keep positive d lxfer hpc R)
  unfold chartDomainProj zeroAlgPairCut
  rw [leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mul]
  exact hh

end SymPlGH.Paper.Section15Steps

