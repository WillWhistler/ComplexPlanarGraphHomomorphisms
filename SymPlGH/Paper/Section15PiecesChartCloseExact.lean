module

public import SymPlGH.Paper.Section15PiecesChartClosePairing
public import SymPlGH.Paper.Section15PiecesChartCloseExt
public import SymPlGH.Paper.Section15PiecesChartCloseProduct
public import SymPlGH.Paper.Section15PiecesChartDomainAppendRead
public import SymPlGH.Paper.Section15PiecesChartCloseIsometry
public import SymPlGH.Paper.Section15PiecesChartCloseCounts

/-!
# The physical closure determines the carried map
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

/-- The physical trace of two supported morphisms, in the signed coordinate inner product. -/
def ChartCloseMetric (e : Fin k → ℂ) (ω : CutSignedCoords (Kc e)) (ys : List (Cs.X pieceSort))
    (p : Fin ys.length → PA) : Prop :=
  ∀ {z w : Matrix (LL k V₁) (LL k []) ℂ}, z ∈ (Kc e).maps [] V₁ → w ∈ (Kc e).maps [] V₁ →
    DP e ys.length p * z = z → DP e ys.length p * w = w →
      ((Ch e ys (Uv z))ᴴ * Ch e ys (Uv w)).trace =
        (LA e).trace * (star (stringColOf (ω.ω [] V₁ z)) ⬝ᵥ stringColOf (ω.ω [] V₁ w))


set_option quotPrecheck false in
set_option hygiene false in
local notation "Met" => ChartCloseMetric M xfer roots conj keep positive d lxfer hpc hper R

set_option maxHeartbeats 1200000 in
/-- The adjoint to physical insertion is the literal contraction of the carried map.
The two cut traces cancel, so the equality contains no free scalar. -/
theorem chart_close_exact (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (one₁ : LL k W₁ → ℂ)
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hone : one₁ ∈ Dmn e xs.length p) (hcol : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (hins : ∀ x' ∈ (Kc e).maps [] V₁, ∀ b ∈ (Kc f).maps [] V₁, τ.τ [] V₁ b = x' →
      Ch e (xs ++ ys) (Uv ((LP (VC W₁ one₁) x').submatrix ((Ka) xs ys) id)) = (insT) b)
    (hτ : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (hte : (LA e).trace ≠ 0) (htf : (LA e).trace = (LA f).trace)
    (htot : Met e ω (xs ++ ys) pT) (hsuf : Met f (ω.carried τ) ys p') :
    ∀ z ∈ (Kc e).maps [] T₁, ∀ n ∈ (Kc f).maps [] V₁,
      DP e (xs ++ ys).length pT * z = z → DP f ys.length p' * n = n →
      Ch f ys (Uv n) = Cl ys xs (Ch e (xs ++ ys) (Uv z)) →
      τ.τ [] V₁ n = LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) *
        z.submatrix ((Ka) xs ys).symm id := by
  intro z hz n hn hfz hfn hclose
  have hfu := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs.length p hP hone
  obtain ⟨ht, hft⟩ := chart_close_product_mem M xfer roots conj keep positive d lxfer hpc hper R
    O hc hC hf hF τ xs ys p p' pT happ one₁ hP hcol z hz hfz
  refine chart_close_ext M xfer roots conj keep positive d lxfer hpc hper R
    O hf hF τ hτ ys p' n _ hn ht hfn hft ?_
  intro b hb hfb
  have htb := τ.maps _ hb
  have hm := chart_domain_append_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs ys hcol htb
  have hfm := chart_domain_append_fix_tau M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ xs ys p p' pT happ hcol hb hfu hfb
  have hd := chart_close_pairing_maps M xfer roots conj keep positive d lxfer hpc R
    hc xs ys (hins _ htb b hb rfl) hclose
  rw [htot hm hz hfm hfz, hsuf hb hn hfb hfn, ← htf] at hd
  have hdot := mul_left_cancel₀ hte hd
  have hpair := chart_close_product_pair M xfer roots conj keep positive d lxfer hpc R
    xs ys one₁ (τ.τ [] V₁ b) z
  rw [← hpair, chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R
    hc ω hm hz, hdot]
  exact chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R
    hc ω htb (τ.maps _ hn)

end SymPlGH.Paper.Section15Steps

