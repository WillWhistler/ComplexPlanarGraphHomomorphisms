module

public import SymPlGH.Paper.Section15PiecesChartCloseRead

/-!
# Exact matrix trace from a dualized prefix column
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
local notation "SpL" => ((Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split W₁ V₁))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcx" => ω.ω W₁ W₁ (DP e xs.length p)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qcx" => (ω.carried τ).ω V₁ V₁ (DP f ys.length p')

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ux" => stringColOf (ω.ω [] W₁ (VC W₁ one₁))

set_option quotPrecheck false in
set_option hygiene false in
local notation "βc" => (ω.carried τ).par V₁


private theorem col_smul_dual {S S₀ : Type} [Fintype S₀] (A : Matrix S S₀ ℂ) (c : ℂ) :
    stringColOf (c • A) = c • stringColOf A := by
  funext i
  simp only [stringColOf, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum]

set_option maxHeartbeats 1300000 in
/-- Matrix partial trace with the dual of the (possibly unnormalized) raw unit. -/
theorem chart_dual_read (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (one₁ : LL k W₁ → ℂ)
    (hcol : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (hL : ∀ j : ω.S V₁, (ω.split [] V₁ j).2 = j)
    {S S₁ S' : Type} [Fintype S] [DecidableEq S] [Fintype S₁] [DecidableEq S₁]
    [Fintype S'] [DecidableEq S']
    (Ξ : (ω.S T₁ → ℂ) →ₗ[ℂ] Matrix S S ℂ)
    (Ξ₁ : (ω.S W₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
    (Ξ' : ((ω.carried τ).S V₁ → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
    (σ : S ≃ S₁ × S') (par₁ : S₁ → ZMod 2)
    (htensor : ∀ a ∈ LinearMap.range (Matrix.toLin' Pcx), ∀ b ∈ LinearMap.range (Matrix.toLin' Qcx),
      Ξ (fun s => a (SpL s).1 * b (SpL s).2) =
        (Ξ₁ a ⊗ₖ Ξ' ((1 / 2 : ℂ) • (b + parityOpS βc *ᵥ b)) +
          (Ξ₁ a * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (b - parityOpS βc *ᵥ b))).submatrix σ σ)
    (hprefix : ∀ a, Ξ₁ (parityOpS (ω.par W₁) *ᵥ a) = parityOpS par₁ * Ξ₁ a * parityOpS par₁)
    {δ₁ : ℂ} (htrace : ∀ a ∈ LinearMap.range (Matrix.toLin' Pcx), parityOpS (ω.par W₁) *ᵥ a = a →
      δ₁ * (star Ux ⬝ᵥ a) = Matrix.trace (Ξ₁ a))
    (z : Matrix (LL k T₁) (LL k []) ℂ) (n : Matrix (LL k V₁) (LL k []) ℂ)
    (hz : z ∈ (Kc e).maps [] T₁) (hfz : DP e (xs ++ ys).length pT * z = z)
    (hτn : τ.τ [] V₁ n = δ₁ • (LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
        z.submatrix ((Ka) xs ys).symm id)) :
    Ξ' (stringColOf ((ω.carried τ).ω [] V₁ n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] T₁ z))) := by
  have hvc : VC W₁ (star δ₁ • one₁) = star δ₁ • VC W₁ one₁ := by
    ext a b
    simp only [vecCol, Matrix.of_apply, Matrix.mulVec_smul, Pi.smul_apply, Matrix.smul_apply]
  have hd : VC W₁ (star δ₁ • one₁) ∈ (Kc e).maps [] W₁ := by
    rw [hvc]
    exact Submodule.smul_mem _ _ hcol
  refine chart_close_read M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF ω τ xs ys p p' pT happ _ hd hL Ξ Ξ₁ Ξ' σ par₁ htensor hprefix ?_ z n hz hfz ?_
  · intro a ha he
    rw [hvc, map_smul, col_smul_dual, star_smul, star_star, smul_dotProduct]
    exact htrace a ha he
  · rw [hvc, Matrix.conjTranspose_smul, star_star, liftWordProd_smul_left, Matrix.smul_mul]
    exact hτn

end SymPlGH.Paper.Section15Steps

