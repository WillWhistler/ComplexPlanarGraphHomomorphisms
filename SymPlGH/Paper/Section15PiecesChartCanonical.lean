module

public import SymPlGH.Paper.Section15PiecesChartPiece1572
public import SymPlGH.Paper.Section15PiecesChartOnScalar
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit
public import SymPlGH.Paper.Section15PiecesChartRegularMulSeed
public import SymPlGH.Paper.Section15PiecesChartClosePointDefs
public import SymPlGH.Paper.Section15PiecesChartSignedSummand

/-!
# The product, adjoint and unit of the chart at a cut piece

In Lemmas 15.71(b) and 15.72(ii), use the product and unit of the very
same pair bundle as in the signed reading. The adjoint coefficients come
from the cup of this product and unit. These coefficients work in both the
regular action and the action on the doubled wire, before choosing a cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem regular_slice_gram {H : Type} [Fintype H] [DecidableEq H]
    (μ : Matrix H (H × H) ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hf : (s⁻¹ • μ) * (s⁻¹ • μ)ᴴ = 1) :
    ∑ h, placeSlice μ h * (placeSlice μ h)ᴴ = s ^ 2 • (1 : Matrix H H ℂ) := by
  have hμ : s • (s⁻¹ • μ) = μ := smul_inv_smul₀ hs μ
  calc
    _ = μ * μᴴ := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
      rfl
    _ = (s • (s⁻¹ • μ)) * (s • (s⁻¹ • μ))ᴴ := by rw [hμ]
    _ = _ := by
      rw [Matrix.conjTranspose_smul, hreal, Matrix.smul_mul, Matrix.mul_smul, hf, smul_smul, sq]

private theorem both_slice_stars {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    (B : H → Matrix Y Y ℂ)
    (μ : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hf : SpecialDaggerFrobeniusMatrix (s⁻¹ • μ) (s • u) 1)
    (hm : ∀ t l, placeSlice μ t * placeSlice μ l = ∑ j, μ j (t,l) • placeSlice μ j)
    (hb : ∀ t l, B t * B l = ∑ j, μ j (t,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s ^ 2 • (1 : Matrix Y Y ℂ))
    (S : Matrix H H ℂ) (hS : S = Matrix.of fun j h => (μᴴ * u) (h,j) ()) :
    (∀ h, (placeSlice μ h)ᴴ = ∑ j, S j h • placeSlice μ j) ∧
    (∀ h, (B h)ᴴ = ∑ j, S j h • B j) := by
  subst S
  exact ⟨chart_dagger_of_special (placeSlice μ) μ u s hs hreal hf hm
    (regular_slice_gram μ s hs hreal hf.special), chart_dagger_of_special B μ u s hs hreal hf hb hg⟩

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
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "prodLift₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "unitLift₀" => chartUnitLift_exists M xfer roots conj keep positive d hpc

/-- The unscaled multiplication of the lifted pair of grade-zero factors. -/
def chartPairProduct : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ :=
  bundleProductMap M xfer roots conj keep positive d hpc Z₀
    (prodLift₀).choose (prodLift₀).choose_spec.choose

/-- The unscaled unit of the same pair, in column coordinates. -/
def chartPairUnit : (Z₀).L → ℂ :=
  bundleUnitVecL M xfer roots conj keep positive d hpc Z₀ (unitLift₀).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => chartPairProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "u₀" => chartPairUnit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "η₀" => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ (unitLift₀).choose

/-- The adjoint on basis elements has the transposed cup as its matrix. -/
def chartPairStar : Matrix (Z₀).L (Z₀).L ℂ :=
  Matrix.of fun j h => ((μ₀)ᴴ * η₀) (h,j) ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => chartPairStar M xfer roots conj keep positive d hpc

/-- The lifted structure constants agree with the product and unit used on
words. They describe the represented basis on the doubled wire and its
regular representation, where evaluation at the unit recovers each basis vector. -/
def ChartPairLaws : Prop :=
  (∀ g a b, zeroPairMulWord M xfer roots conj keep positive d hpc (g, ()) (a, b, ()) =
    μ₀ g (a,b)) ∧
  (∀ g, zeroPairUnitCol M xfer roots conj keep positive d hpc (g, ()) () = u₀ g) ∧
  (∀ t l, placeSlice μ₀ t * placeSlice μ₀ l = ∑ j, μ₀ j (t,l) • placeSlice μ₀ j) ∧
  (∀ h, (placeSlice μ₀ h)ᴴ = ∑ j, S₀ j h • placeSlice μ₀ j) ∧
  (∀ h, placeSlice μ₀ h *ᵥ u₀ = Pi.single h 1) ∧
  (∀ t l, B₀ t * B₀ l = ∑ j, μ₀ j (t,l) • B₀ j) ∧
  (∀ h, (B₀ h)ᴴ = ∑ j, S₀ j h • B₀ j) ∧
  (∑ y, u₀ y • B₀ y = 1)

include lxfer in
set_option maxHeartbeats 1200000 in
/-- One set of coefficients realizes both actions. -/
theorem chartPairLaws : ChartPairLaws M xfer roots conj keep positive d hpc := by
  have hU := (prodLift₀).choose_spec.choose_spec.1
  have hml := (prodLift₀).choose_spec.choose_spec.2
  have hfl := (unitLift₀).choose_spec
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hreal : star (loopScale d true : ℂ) = (loopScale d true : ℂ) := Complex.conj_ofReal _
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  have hf : SpecialDaggerFrobeniusMatrix ((loopScale d true : ℂ)⁻¹ • μ₀) ((loopScale d true : ℂ) • η₀) 1 :=
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws).frob
  have hreg := chart_regular_mul_seed M xfer roots conj keep positive d hpc hU hml
  have hm := chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml
  have hadj := both_slice_stars B₀ μ₀ η₀ (loopScale d true : ℂ) hs hreal hf hreg hm
    (chartSlices_gram M xfer roots conj keep positive d hpc) S₀ rfl
  exact ⟨prodWord_apply M xfer roots conj keep positive d hpc Z₀ (prodLift₀).choose
    (prodLift₀).choose_spec.choose, fun _ => rfl, hreg, hadj.1,
    chart_regular_letter_unit M xfer roots conj keep positive d hpc hU hml hfl, hm, hadj.2,
    chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc hfl⟩

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

/-- The cut chart is unital and respects the fixed product and adjoint of
the numbered pair. Its projected unit is the point of the selected domain. -/
def PieceChartCanonical (x : Cs.X pieceSort) (e : Fin k → ℂ) : Prop :=
  ChartPairLaws M xfer roots conj keep positive d hpc ∧
  (∀ a b, Ch e (GG x) a * Ch e (GG x) b =
    Ch e (GG x) (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ₀ a b)) ∧
  (∀ a, (Ch e (GG x) a)ᴴ =
    Ch e (GG x) (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S₀ a)) ∧
  Ch e (GG x) (chartPure (frobRegAlg R).unit u₀) = LC e (GG x) ∧
  ∀ i j, chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *ᵥ
    chartPure (frobRegAlg R).unit u₀ = chartClosePoint M xfer roots conj keep positive d lxfer hpc R e i j

set_option maxHeartbeats 900000 in
/-- The coefficients and the three chart identities hold simultaneously for
every central projection whose two actions agree on bundles. -/
theorem pieceChartN_canonical {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O e) (x : Cs.X pieceSort) :
    PieceChartCanonical M xfer roots conj keep positive d lxfer hpc R x e := by
  have h := chartPairLaws M xfer roots conj keep positive d lxfer hpc
  have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
  obtain ⟨-, -, -, -, -, hm, hs, hu⟩ := id h
  refine ⟨h, ?_, ?_, ?_, fun _ _ => rfl⟩
  · exact pieceChartN_mul_piece M xfer roots conj keep positive d lxfer hpc R
      (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
      (pieceAction_chartSlices_exchange M xfer roots conj keep positive d lxfer hpc)
      hc he x μ₀ hm
  · refine pieceChartN_star_printed M xfer roots conj keep positive d lxfer hpc R he x ?_ S₀ hs
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  · exact pieceChartN_unit M xfer roots conj keep positive d lxfer hpc R
      (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x) u₀ hu

end SymPlGH.Paper.Section15Steps
