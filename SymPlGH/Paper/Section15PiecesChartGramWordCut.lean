module

public import SymPlGH.Paper.Section15PiecesChartSignedMem
public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc

/-!
# Restricting the two Gram product identities to a cut

In singleton coordinates the whole Gram commutes with both actions of the
numbering. The balanced product of the restricted actions is the restriction
of their balanced product. Idempotence of the cut then removes the second
copy of the cut in each composition.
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
open scoped Matrix Kronecker ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gcut" => (L₀ e * Gr).submatrix wL wL

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e

set_option quotPrecheck false in
set_option hygiene false in
local notation "μe" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL2" => liftL M xfer roots conj keep positive d hpc k [Z₀, Z₀]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPl" => (@id (Matrix LL2 LL2 ℂ) (WP (Lw) Gcut))

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPr" => (@id (Matrix LL2 LL2 ℂ) (WP Gcut (Lw)))

local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "I₁" => (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z₀])
  (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ)
local notation "μw" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

variable (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gw" => (Gr).submatrix wL wL

/-- The Gram on the singleton word is a map of the lifts before cutting. -/
theorem chart_gram_word_lift :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (U := [Z₀]) (U' := [Z₀]) Gw :=
  chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R Z₀ Z₀ Gr
    (pieceChartGram₀_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R x)

include hper in
/-- The two numbering actions commute with the Gram on the word. -/
theorem chart_gram_word_actions :
    (∀ z, Gw * Lf [Z₀] z = Lf [Z₀] z * Gw) ∧
    (∀ z, Gw * Rt [Z₀] z = Rt [Z₀] z * Gw) := by
  have h := chart_gram_word_lift M xfer roots conj keep positive d lxfer hpc hper R x
  exact ⟨h.2.1, h.2.2.1⟩

/-- The restriction in bundle coordinates is the left cut in word coordinates. -/
theorem chart_gram_word_restrict (e : Fin k → ℂ) : Gcut = (Lw) * Gw := by
  rw [chartSingle_left, Matrix.submatrix_mul_equiv]

include hper in
/-- Both single-leg product identities descend to the product over the cut. -/
theorem chart_gram_word_cut (hc : Cp e) (halike : ∀ W : List Obj, Rt W e = Lf W e)
    (hGl : Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP I₁ Gw))) (hGr : Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP Gw I₁))) :
    Gcut * (μe) = (μe) * WPl ∧ Gcut * (μe) = (μe) * WPr := by
  obtain ⟨hl, hr⟩ := chart_gram_word_actions M xfer roots conj keep positive d lxfer hpc hper R x
  have hi := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R hc.2.1 [Z₀]
  have hg : ((Lw) * Gw) * (Lw) = (Lw) * Gw := by
    rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hi]
  have hμ : (μe) * Lf [Z₀, Z₀] e = (μe) := by
    rw [Matrix.mul_assoc, ← wordLeft_one_kron_comm, ← Matrix.mul_assoc, hi]
  have red (T : Matrix LL2 LL2 ℂ) (hT : Gw * μw = μw * T) :
      ((Lw) * Gw) * (μe) = (μe) * (Lf [Z₀, Z₀] e * T) := by
    rw [← Matrix.mul_assoc _ (Lw) μw, hg, ← Matrix.mul_assoc _ (Lf [Z₀, Z₀] e) T, hμ,
      Matrix.mul_assoc, hT, Matrix.mul_assoc]
  have h₁ := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R hc.2.1 hc.1 halike
    (U := [Z₀]) (U' := [Z₀]) (V := [Z₀]) (V' := [Z₀]) (g := I₁) (g' := Gw)
    (fun _ => by rw [Matrix.one_mul, Matrix.mul_one])
  have h₂ := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R hc.2.1 hc.1 halike
    (U := [Z₀]) (U' := [Z₀]) (V := [Z₀]) (V' := [Z₀]) (g := Gw) (g' := I₁) hr
  rw [Matrix.mul_one] at h₁ h₂
  rw [chart_gram_word_restrict, h₁, h₂]
  exact ⟨red _ hGl, red _ hGr⟩

include hper in
/-- The same identities at a cut in the numbered centre. -/
theorem chart_gram_word_cut_of_numbered (O : OuterOpening (shoreFamily M))
    (hc : Cp e) (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hGl : Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP I₁ Gw))) (hGr : Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP Gw I₁))) :
    Gcut * (μe) = (μe) * WPl ∧ Gcut * (μe) = (μe) * WPr :=
  chart_gram_word_cut M xfer roots conj keep positive d lxfer hpc hper R x hc
    (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC) hGl hGr

end SymPlGH.Paper.Section15Steps
