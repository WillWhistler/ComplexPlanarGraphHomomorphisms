module

public import SymPlGH.Paper.Section15PiecesChartDualReading

/-!
# Reading the trace of concatenated strings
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

set_option maxHeartbeats 1200000 in
/-- Reading an appended string multiplies the two trace densities. -/
theorem chart_dual_append {dd δ₁ δ₂ : ℂ} (e f : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (xs ys : List (Cs.X pieceSort))
    (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k (zw xs.length ++ zw xs.length)) ℂ)
    (S₁ : Type) [Fintype S₁] [DecidableEq S₁] (par₁ : S₁ → ZMod 2) (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
    (RL₁ : DRead e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ dd δ₁)
    (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one' : LL k (zw ys.length) → ℂ) (m' : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S' : Type) [Fintype S'] [DecidableEq S'] (par' : S' → ZMod 2)
    (Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
    (RL' : DRead f (ω.carried τ) ys pairs' μ' Sw' one' m' S' par' Ξ' dd δ₂)
    (pairs : Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) ℂ)
    (one : LL k (zw (xs ++ ys).length) → ℂ)
    (hphT : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) pairs μ Sw one)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hm : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps
        (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length))
    (happ : (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
        (τ.τ (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')))
    (hglue : GradedGlue (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
      (ω.par (zw xs.length)) (ω.par (zw ys.length))
      (ω.ω (zw xs.length ++ zw xs.length) (zw xs.length) m₁) (ω.split (zw xs.length) (zw xs.length))
      ((ω.carried τ).ω (zw ys.length ++ zw ys.length) (zw ys.length) m') (ω.split (zw ys.length) (zw ys.length))
      (ω.ω (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length)
        (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length))
      (ω.split (zw (xs ++ ys).length) (zw (xs ++ ys).length)))
    (hunit : stringColOf (ω.ω [] (zw (xs ++ ys).length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one)) =
      tensV (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (stringColOf (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁)))
        (stringColOf ((ω.carried τ).ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one'))))
    :
    DRead e ω (xs ++ ys) pairs μ Sw one
      (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length) (S₁ × S')
      (fun s => par₁ s.1 + par' s.2)
      (koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ') dd (δ₁ * δ₂) := by
  have a := RL₁.1.2.2.2.2.2.2.2
  have b := RL'.1.2.2.2.2.2.2.2
  have hV := splitT_range M xfer roots conj keep positive d lxfer hpc hper R e f ω τ xs ys pairs pairs₁ pairs' a.1 b.1 happ
  have hpar : parityOpS (ω.par (zw (xs ++ ys).length)) =
      parityOpS (fun s => ω.par (zw xs.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).1 +
        ω.par (zw ys.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).2) := by
    congr 1
    funext s
    exact splitT_par M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s
  refine ⟨readingLaws_append M xfer roots conj keep positive d lxfer hpc hper R e f ω τ he hcen xs ys
    pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ RL₁.1 pairs' μ' Sw' one' m' S' par' Ξ' RL'.1
    pairs μ Sw one hphT hP hm hone happ hglue hunit, mul_ne_zero RL₁.2.1 RL'.2.1, ?_, ?_⟩
  · rw [hunit, dot_tensV, List.length_append, pow_add, mul_mul_mul_comm, RL₁.2.2.1, RL'.2.2.1]
  · intro x hx he
    rw [hunit]
    rw [hV] at hx
    rw [hpar] at he
    exact chart_dual_koszul _ _ _ par₁ par' δ₁ δ₂
      (omega_col_even ω (omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R e ω) a.2.2.2.2.2.2.1.1)
      (omega_col_even (ω.carried τ)
        (omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ)) b.2.2.2.2.2.2.1.1)
      b.2.2.2.2.2.1 (omega_range_evV ω a.1) (omega_range_evV (ω.carried τ) b.1)
      RL₁.2.2.2 RL'.2.2.2 x hx he

end SymPlGH.Paper.Section15Steps

