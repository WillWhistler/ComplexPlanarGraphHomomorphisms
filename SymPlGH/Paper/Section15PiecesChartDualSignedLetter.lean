module

public import SymPlGH.Paper.Section15Lemma1575SignedGlue
public import SymPlGH.Paper.Section15PiecesChartDualLetterAlgebra

/-!
# The signed letter with the unit multiplier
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

open SymPlGH.Algebra.SuperStar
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


set_option maxHeartbeats 1000000 in
/-- The signed clauses of the letter reading with the multiplier of the algebra unit. -/
theorem chart_dual_signed_letter (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (hact : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ys : List (Cs.X pieceSort))
    (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length) (zw ys.length))
    (hm : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length ++ zw ys.length) (zw ys.length))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length))
    (hprod : liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
      (stringMul M xfer roots conj keep positive d hpc μ ys.length) one one = one)
    {p q : ℕ} (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (ω.S (zw ys.length)) (Fin Sg.N) ℂ)
    (hJ1 : Jᴴ * J = 1)
    (hJ2 : J * Jᴴ = ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))
    (hγ : parityOpS (ω.par (zw ys.length)) * J = J * Sg.γ)
    (hmul : ∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = c • (Jᴴ *ᵥ
      mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length))
        (ω.split (zw ys.length) (zw ys.length)) (J *ᵥ y) (J *ᵥ y')))
    {c : ℂ} (hc : c ≠ 0) (hu : J *ᵥ Sg.u = c • stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) :
    ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one
      (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length) (Fin p ⊕ Fin q) (pqPar p q)
      (c • (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ)) := by
  have hcol : mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length)) (ω.split (zw ys.length) (zw ys.length)) (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) = (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) := by
    rw [omega_mul_cols M xfer roots conj keep positive d lxfer hpc hper R e ω he hcen hact hm hone hone,
      strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ ys.length hone hone, hprod]
  obtain ⟨hbij, hmult, hunit⟩ := chart_dual_letter_algebra Sg Φ J hJ1 hJ2 hc hu hcol hmul
  exact ⟨hP, hm, fun v hv w hw hvm hwm =>
    strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ ys.length hvm hwm, hbij, hmult,
    chart_dual_letter_parity Sg Φ J c hγ, ⟨hone, hunit⟩,
    fun z hz hPz => omega_col_mem_range ω hP hz hPz⟩

end SymPlGH.Paper.Section15Steps

