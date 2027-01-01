module

public import SymPlGH.Paper.Section15PiecesChartDualExact
public import SymPlGH.Paper.Section15PiecesChartDualRead
public import SymPlGH.Paper.Section15PiecesChartDualReadingMetric

/-!
# The scaled closure and partial trace in the product reading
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
set_option maxHeartbeats 900000 in
/-- The two assertions of (T2e)(ii)(e) with one dual factor for the prefix,
chosen before the two maps to be closed. -/
theorem chart_dual_tail (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (one₁ : LL k W₁ → ℂ)
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hins : ∀ x' ∈ (Kc e).maps [] V₁, ∀ b ∈ (Kc f).maps [] V₁, τ.τ [] V₁ b = x' →
      Ch e (xs ++ ys) (Uv ((LP (VC W₁ one₁) x').submatrix ((Ka) xs ys) id)) = (insT) b)
    (hτ : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (htf : (LA e).trace = (LA f).trace)
    {δ₁ δ₂ : ℂ} (hδ₂ : δ₂ ≠ 0)
    (htot : Met e ω (xs ++ ys) pT (δ₁ * δ₂)) (hsuf : Met f (ω.carried τ) ys p' δ₂)
    (hL : ∀ j : ω.S V₁, (ω.split [] V₁ j).2 = j)
    {μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ} {Sw₁ : Matrix (Wh W₁) (Wh W₁) ℂ}
    {m₁ : Matrix (LL k W₁) (LL k (W₁ ++ W₁)) ℂ}
    {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
    {par₁ : S₁ → ZMod 2} {Ξ₁ : (ω.S W₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ}
    {dd : ℂ} (RL₁ : DRead e ω xs p μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ dd δ₁)
    (Ξ' : ((ω.carried τ).S V₁ → ℂ) →ₗ[ℂ] Matrix S' S' ℂ) :
    ∃ D₁ : ℂ, D₁ ≠ 0 ∧
    ∀ z ∈ (Kc e).maps [] T₁, ∀ n ∈ (Kc f).maps [] V₁,
      DP e (xs ++ ys).length pT * z = z → DP f ys.length p' * n = n →
      Ch f ys (Uv n) = Cl ys xs (Ch e (xs ++ ys) (Uv z)) →
      τ.τ [] V₁ n = LP (VC W₁ (star D₁ • one₁))ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
        z.submatrix ((Ka) xs ys).symm id ∧
      Ξ' (stringColOf ((ω.carried τ).ω [] V₁ n)) =
        ptrLeftOf (Equiv.refl (S₁ × S')) (Krd (stringColOf (ω.ω [] T₁ z))) := by
  have hte : (LA e).trace ≠ 0 := by
    have h := ω.cutTrace_ne
    rw [← trace_cutLiftCalc_idm_nil M xfer roots conj keep positive d lxfer hpc hper R e] at h
    change Matrix.trace (LA e ⊗ₖ (1 : Matrix (Wh []) (Wh []) ℂ)) ≠ 0 at h
    rwa [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_unique, Nat.cast_one, mul_one] at h
  have hsg := RL₁.1.2.2.2.2.2.2.2
  have hcol := hsg.2.2.2.2.2.2.1.1
  refine ⟨δ₁, RL₁.2.1, ?_⟩
  intro z hz n hn hfz hfn hcl
  have hh := chart_dual_exact M xfer roots conj keep positive d lxfer hpc hper R O hc hC hf hF ω τ xs ys p p' pT happ
    one₁ hP RL₁.1.2.2.1.1 hcol hins hτ hte htf hδ₂ htot hsuf z hz n hn hfz hfn hcl
  constructor
  · have hvc : VC W₁ (star δ₁ • one₁) = star δ₁ • VC W₁ one₁ := by
      ext a b
      simp only [vecCol, Matrix.of_apply, Matrix.mulVec_smul, Pi.smul_apply, Matrix.smul_apply]
    rw [hvc, Matrix.conjTranspose_smul, star_star, liftWordProd_smul_left, Matrix.smul_mul]
    exact hh
  · exact chart_dual_read M xfer roots conj keep positive d lxfer hpc hper R O hc hC hf hF ω τ xs ys p p' pT happ
      one₁ hcol hL Krd Ξ₁ Ξ' (Equiv.refl (S₁ × S')) par₁
      (fun a _ b _ => koszulRead_splitT_tens M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys par₁ Ξ₁ Ξ' a b)
      hsg.2.2.2.2.2.1 RL₁.2.2.2 z n hz hfz hh
end SymPlGH.Paper.Section15Steps

