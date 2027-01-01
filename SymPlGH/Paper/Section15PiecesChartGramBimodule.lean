module

public import SymPlGH.Paper.Section15PiecesChartGramLeft

/-!
# The whole piece Gram as a bimodule map

The Hilbert–Schmidt pairing intertwines left multiplication and its
adjoint. If the common involution is antiunitary in the regular coordinates,
cyclicity of trace shows that the Gram preserves this involution. Conjugating
left multiplication gives the right action.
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

section Regular

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
variable (f : (I → ℂ) →ₗ[ℂ] Matrix Y Y ℂ)
  (L : (I → ℂ) →ₗ[ℂ] Matrix I I ℂ) (u : I → ℂ)
  (m : (I → ℂ) → (I → ℂ) → (I → ℂ)) (s : (I → ℂ) → (I → ℂ))
  (hf_mul : ∀ a b, f a * f b = f (m a b)) (hf_star : ∀ a, (f a)ᴴ = f (s a))
  (hL_mul : ∀ a b, L a * L b = L (m a b)) (hL_star : ∀ a, (L a)ᴴ = L (s a))
  (hu : ∀ a, L a *ᵥ u = a)

local notation "G" => (chartLinMatrix f)ᴴ * chartLinMatrix f

include hf_mul hf_star hL_mul hL_star hu in
/-- The Gram intertwines all left multiplications. -/
theorem chart_gram_left_mul (a b : I → ℂ) :
    G *ᵥ m a b = m a (G *ᵥ b) := by
  have hreg := chart_left_regular_apply L u m hL_mul hu
  suffices he : ∀ c, star c ⬝ᵥ G *ᵥ m a b = star c ⬝ᵥ m a (G *ᵥ b) by
    apply sub_eq_zero.mp
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_sub, he, sub_self]
  intro c
  rw [← hreg a (G *ᵥ b), Matrix.dotProduct_mulVec _ (L a),
    ← Matrix.conjTranspose_conjTranspose (L a), ← Matrix.star_mulVec,
    hL_star, hreg, chart_gram_trace, chart_gram_trace, ← hf_mul, ← hf_mul, ← hf_star,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

include hf_mul hf_star hL_mul hL_star hu in
/-- The Gram intertwines both actions when adjoint is an anti-isometry. -/
theorem chart_gram_bimodule (hst : ∀ a b, star (s a) ⬝ᵥ s b = star b ⬝ᵥ a) :
    (∀ a b, G *ᵥ m a b = m a (G *ᵥ b)) ∧
    (∀ a b, G *ᵥ m a b = m (G *ᵥ a) b) := by
  have hleft := chart_gram_left_mul f L u m s hf_mul hf_star hL_mul hL_star hu
  have hinj : Function.Injective L := fun a b h => by rw [← hu a, h, hu]
  have hss (a) : s (s a) = a := by
    apply hinj
    rw [← hL_star, ← hL_star, Matrix.conjTranspose_conjTranspose]
  have hsm (a b) : s (m a b) = m (s b) (s a) := by
    apply hinj
    rw [← hL_star, ← hL_mul, Matrix.conjTranspose_mul, hL_star, hL_star, hL_mul]
  have hrev (a b) : star a ⬝ᵥ s b = star b ⬝ᵥ s a := by
    simpa only [hss] using hst (s a) b
  have hsG (b) : G *ᵥ s b = s (G *ᵥ b) := by
    suffices he : ∀ a, star a ⬝ᵥ G *ᵥ s b = star a ⬝ᵥ s (G *ᵥ b) by
      apply sub_eq_zero.mp
      apply dotProduct_star_self_eq_zero.mp
      rw [dotProduct_sub, he, sub_self]
    intro a
    rw [hrev, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, chart_gram_trace, chart_gram_trace, ← hf_star,
      ← hf_star, Matrix.trace_mul_comm]
  refine ⟨hleft, fun a b => ?_⟩
  calc
    G *ᵥ m a b = G *ᵥ s (m (s b) (s a)) := by rw [hsm, hss, hss]
    _ = m (G *ᵥ a) b := by rw [hsG, hleft, hsG, hsm, hss, hss]

end Regular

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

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
variable (x : Cs.X pieceSort)
set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "Q₀" => frobRefPass R U₀
local notation "Vp" => doubledPass M xfer roots conj keep positive d lxfer hpc R
local notation "Mp" => liftChartProduct (frobRegAlg R) Q₀

variable {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)

local notation "μ₀" => (ml * Uᴴ)
local notation "Act" => liftChart (frobRegAlg R) Q₀ (placeSlice μ₀)
local notation "Op" => Mp μ₀

include hU hml in
/-- The left action intertwines the Gram on the whole piece. -/
theorem chart_piece_gram_left_mul (a b : Fin k × (Z₀).L → ℂ) :
    Gr *ᵥ Op a b = Op a (Gr *ᵥ b) := by
  obtain ⟨u, s, hm, hs, hL, hS, hu⟩ :=
    chart_piece_regular_laws M xfer roots conj keep positive d lxfer hpc R x hU hml
  rw [← pieceChartWhole_gram]
  exact chart_gram_left_mul Ch Act u Op s hm hs hL hS hu a b

include hU hml in
/-- Any anti-isometry implementing the regular adjoint suffices. -/
theorem chart_piece_gram_bimodule_of_star
    (s : (Fin k × (Z₀).L → ℂ) → Fin k × (Z₀).L → ℂ)
    (hadj : ∀ a, (Act a)ᴴ = Act (s a))
    (hst : ∀ a b, star (s a) ⬝ᵥ s b = star b ⬝ᵥ a) :
    (∀ a b, Gr *ᵥ Op a b = Op a (Gr *ᵥ b)) ∧
    (∀ a b, Gr *ᵥ Op a b = Op (Gr *ᵥ a) b) := by
  obtain ⟨u, s', hm, hs, hL, hS, hu⟩ :=
    chart_piece_regular_laws M xfer roots conj keep positive d lxfer hpc R x hU hml
  have he : s' = s := by
    funext a
    rw [← hu (s' a), ← hS, hadj, hu]
  subst s'
  rw [← pieceChartWhole_gram]
  exact chart_gram_bimodule Ch Act u Op s hm hs hL hS hu hst

include hU hml in
/-- Specialization to the adjoint coefficients on the lifted bundle. -/
theorem chart_piece_gram_bimodule (S₀ : Matrix (Z₀).L (Z₀).L ℂ)
    (hL : ∀ h, (placeSlice μ₀ h)ᴴ = ∑ j, S₀ j h • placeSlice μ₀ j)
    (hst : ∀ a b, star (liftChartStar (frobRegAlg R) Q₀ S₀ a) ⬝ᵥ
       liftChartStar (frobRegAlg R) Q₀ S₀ b = star b ⬝ᵥ a) :
    (∀ a b, Gr *ᵥ Op a b = Op a (Gr *ᵥ b)) ∧
    (∀ a b, Gr *ᵥ Op a b = Op (Gr *ᵥ a) b) := by
  have hnL := carrierPass_chart_natural R U₀ U₀ (placeSlice μ₀)
    (passReaderNatural_of_tensorHom (chart_regular_mul_hom M xfer roots conj keep positive d lxfer hpc hU hml))
  exact chart_piece_gram_bimodule_of_star M xfer roots conj keep positive d lxfer hpc R x hU hml
    (liftChartStar (frobRegAlg R) Q₀ S₀)
    (liftChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Q₀
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R U₀)) (frobRefPass_unit R U₀) rfl
      Q₀ (placeSlice μ₀) hnL S₀ hL (fun _ => frobRegAlg_leftMulR_adj R _)) hst

end SymPlGH.Paper.Section15Steps
