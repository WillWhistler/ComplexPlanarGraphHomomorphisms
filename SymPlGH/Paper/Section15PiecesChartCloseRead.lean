module

public import SymPlGH.Paper.Section15PiecesChartClosePtr
public import SymPlGH.Paper.Section15PiecesChartCloseContraction
public import SymPlGH.Paper.Section15PiecesChartCloseSupport

/-!
# The signed partial trace of a word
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

theorem chart_close_column_even {e : Fin k → ℂ} (ω : CutSignedCoords (Kc e))
    {X : List (LiftObj M xfer roots conj keep positive d hpc)}
    {u : Matrix (LL k X) (LL k []) ℂ} (hu : u ∈ (Kc e).maps [] X) :
    parityOpS (ω.par X) *ᵥ stringColOf (ω.ω [] X u) = stringColOf (ω.ω [] X u) := by
  have hn : parityOpS (ω.par []) = 1 :=
    chart_signed_nil_even (ω.par []) (ω.split [] []) (ω.par_split [] [])
  have h := ω.even _ hu
  rw [hn, Matrix.mul_one] at h
  have heq : stringColOf (ω.ω [] X u) = ω.ω [] X u *ᵥ (fun _ => 1) := by
    funext t
    simp [stringColOf, Matrix.mulVec, dotProduct]
  rw [heq, Matrix.mulVec_mulVec, ← h]

set_option maxHeartbeats 1200000 in
/-- In the signed coordinates contraction is precisely the partial trace. -/
theorem chart_close_read (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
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
    (htrace : ∀ a ∈ LinearMap.range (Matrix.toLin' Pcx), parityOpS (ω.par W₁) *ᵥ a = a →
      star Ux ⬝ᵥ a = Matrix.trace (Ξ₁ a))
    (z : Matrix (LL k T₁) (LL k []) ℂ) (n : Matrix (LL k V₁) (LL k []) ℂ)
    (hz : z ∈ (Kc e).maps [] T₁) (hfz : DP e (xs ++ ys).length pT * z = z)
    (hτn : τ.τ [] V₁ n = LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
        z.submatrix ((Ka) xs ys).symm id) :
    Ξ' (stringColOf ((ω.carried τ).ω [] V₁ n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] T₁ z))) := by
  have hp := chart_close_even M xfer roots conj keep positive d lxfer hpc hper R O hc hC ω xs.length p
  have hq := chart_close_even M xfer roots conj keep positive d lxfer hpc hper R O hf hF (ω.carried τ) ys.length p'
  obtain ⟨hv, hpar⟩ := chart_close_support M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ ω xs ys p p' pT happ z hz hfz
  rw [chart_close_contraction M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC ω τ xs ys hL _ z n hcol hz hτn]
  exact (chart_close_ptr_even SpL σ (ω.par W₁) βc par₁ Pcx Qcx Ξ Ξ₁ Ξ' Ux
    (stringColOf (ω.ω [] T₁ z)) hp hq hv hpar htensor hprefix
    (chart_close_column_even M xfer roots conj keep positive d lxfer hpc hper R ω hcol) htrace).symm

end SymPlGH.Paper.Section15Steps

