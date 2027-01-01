module

public import SymPlGH.Paper.Section15PiecesChartRegularSlices
public import SymPlGH.Paper.Section15PiecesChartRegularCross
public import SymPlGH.Paper.Section15PiecesChartStringNatural
public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15PiecesChartProductLift
public import SymPlGH.Paper.Section15CentreZeroAlgNatural

/-!
# Naturality of the regular action of a word of chart bundles

Crossing the first copy of the chart bundle with the tail is a map of
carriers. The left regular action of the word therefore passes each code
of the joint family and hence the numbering.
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
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "MW" => stringMul M xfer roots conj keep positive d hpc
local notation "U₀" => bc Z₀
local notation "CX" => bundleCross M xfer roots conj keep positive d Z₀ Z₀

/-- The passage through the chart bundle is a map of carriers of the joint family. -/
theorem chart_regular_cross_hom (n : ℕ) :
    FrobCodeFamily.Carrier.Hom ((wc (zw n)).tensor U₀) ((U₀).tensor (wc (zw n))) (XX n) := by
  induction n with
  | zero =>
    have h := frobHom_submatrix
      (sameBlocks_unit_tensor (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) U₀)
      (sameBlocks_tensor_unit (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) U₀)
      (frobHom_one U₀)
    have e : XX 0 = (1 : Matrix (Z₀).L (Z₀).L ℂ).submatrix (Equiv.prodPUnit _) (Equiv.punitProd _) := by
      ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
      simp [wordPastZero, Matrix.one_apply]
    rw [e]
    exact h
  | succ n ih =>
    have ht := frobHom_submatrix (sameBlocks_assoc U₀ (wc (zw n)) U₀)
      (SameBlocks.refl ((U₀).tensor ((U₀).tensor (wc (zw n))))) (frobHom_tensor (frobHom_one U₀) ih)
    have hh := frobHom_submatrix (sameBlocks_assoc U₀ U₀ (wc (zw n))).symm
      (sameBlocks_assoc U₀ U₀ (wc (zw n))).symm
      (frobHom_tensor (bundleCross_jointHom M xfer roots conj keep positive d lxfer hpc Z₀ Z₀)
        (frobHom_one (wc (zw n))))
    rw [chartWord_past_succ, ← successivePass_eq_cable]
    exact frobHom_comp ht hh

/-- A multiplication natural for one crossing is natural for all words of crossings. -/
theorem chart_regular_pass_of_cross (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hμ : PassReaderNatural CX CX (placeSlice μ)) (n : ℕ) :
    PassReaderNatural (XX n) (XX n) (placeSlice μ) := by
  induction n with
  | zero =>
    change PassReaderNatural (unitCarrierPassage (H := (Z₀).L)) (unitCarrierPassage (H := (Z₀).L)) (placeSlice μ)
    intro a b x
    simp [passageBlock_unitCarrierPassage, Matrix.one_apply]
  | succ n ih =>
    rw [chartWord_past_succ]
    exact successiveCablePassage_readerNatural hμ ih

/-- Naturality of the regular action for each code of the joint family. -/
theorem chart_regular_slices_natural (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hμ : FrobCodeFamily.Carrier.Hom ((U₀).tensor U₀) U₀ μ) (n : ℕ) (s : Bool ⊕ PartCIndex) :
    PassReaderNatural ((wc (zw n)).pass s) ((wc (zw n)).pass s) (placeSlice (MW μ n)) := by
  induction n generalizing s with
  | zero =>
    rw [chart_regular_slice_zero]
    change PassReaderNatural ((wc []).pass s) ((wc []).pass s) (fun _ => (1 : Matrix Unit Unit ℂ))
    intro a b x
    simp [liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc]
    split <;> simp [Matrix.one_apply, ite_smul]
  | succ n ih =>
    rw [chart_regular_slice_succ]
    exact chart_string_tensor_natural U₀ (wc (zw n)) U₀ (wc (zw n))
      (placeSlice μ) (placeSlice (MW μ n)) (XX n) (passReaderNatural_of_tensorHom hμ) ih
      (chart_regular_cross_hom M xfer roots conj keep positive d lxfer hpc n) s

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
  {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
  {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
  (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
    (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
  (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)

include hU hml in
/-- The unscaled bundled product acts naturally on the chart bundle. -/
theorem chart_regular_mul_hom :
    FrobCodeFamily.Carrier.Hom ((U₀).tensor U₀) U₀ (ml * Uᴴ) :=
  bundleJointCarrier_productMap_hom M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) Z₀ hU
    ⟨1, one_ne_zero, by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc⟩ hml

include hU hml in
/-- The left regular action of a word is natural for the numbering. -/
theorem chart_regular_num_natural (n : ℕ) :
    PassReaderNatural (wordNumPass M xfer roots conj keep positive d lxfer hpc R n).c
      (wordNumPass M xfer roots conj keep positive d lxfer hpc R n).c (placeSlice (MW (ml * Uᴴ) n)) :=
  carrierPass_chart_natural R (wc (zw n)) (wc (zw n)) (placeSlice (MW (ml * Uᴴ) n))
    (chart_regular_slices_natural M xfer roots conj keep positive d lxfer hpc _
      (chart_regular_mul_hom M xfer roots conj keep positive d lxfer hpc hU hml) n)

include lxfer hU hml in
/-- A word of chart bundles passes the left action of the unscaled bundled product. -/
theorem chart_regular_pass_natural (n : ℕ) :
    PassReaderNatural (XX n) (XX n) (placeSlice (ml * Uᴴ)) :=
  chart_regular_pass_of_cross M xfer roots conj keep positive d hpc _
    (chart_regular_cross_natural M xfer roots conj keep positive d lxfer hpc hU hml) n

end SymPlGH.Paper.Section15Steps
