module

public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit
public import SymPlGH.Paper.Section15PiecesChartSignedUnit
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE

/-!
# The explicit lifted unit as a map from the empty word

The word lift condition permits rescaling by a nonzero scalar. This
removes the scalar in the realisation of the lifted unit, giving the
actual column before application of the cut.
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

/-- Scaling a map of lifts by a nonzero scalar preserves all four defining conditions. -/
theorem chart_word_lift_smul {U V : List LO} {g : Matrix (LL V) (LL U) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) {a : ℂ} (ha : a ≠ 0) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (a • g) := by
  obtain ⟨hW, hl', hr', hp⟩ := hg
  refine ⟨?_, fun z => ?_, fun z => ?_, fun Z => ?_⟩
  · rcases hW with h | h
    · exact Or.inl (by rw [h, smul_zero])
    · exact Or.inr (liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R h ha)
  · rw [Matrix.smul_mul, Matrix.mul_smul, hl']
  · rw [Matrix.smul_mul, Matrix.mul_smul, hr']
  · rw [liftWordProd_smul_left, liftWordProd_smul_right, Matrix.mul_smul, Matrix.smul_mul, hp]

/-- The column of the numbering unit tensored with any vector is the identity
of the numbering beside the ordinary column of the vector. -/
theorem chart_vecCol_pure (U : List LO) (u : WL U → ℂ) :
    vc U (chartPure (frobRegAlg R).unit u) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (Matrix.of fun (p : WL U) (_ : WL []) => u p) := by
  ext p r
  unfold chartPure
  rw [vecCol, Matrix.of_apply, kron_mulVec_prodVec,
    StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R), Matrix.one_mulVec]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.single_apply]

/-- For one letter the unit vector of the string has the ordinary singleton column. -/
theorem chart_regular_unit_col_eq (u : (Z₀).L → ℂ) :
    vc [Z₀] (chartPure (frobRegAlg R).unit (Su u 1)) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc Z₀ u := by
  rw [chart_vecCol_pure]
  ext p r
  simp [Matrix.kroneckerMap_apply, singleCol, stringUnitVec]

include hfl in
/-- The unscaled one-letter unit column is a map of the lifts. -/
theorem chart_regular_unit_col_lift :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (vc [Z₀] (chartPure (frobRegAlg R).unit (Su (uF) 1))) := by
  obtain ⟨a, ha, h⟩ := unitCol_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper Z₀
    (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl R
  have h' := chart_word_lift_smul M xfer roots conj keep positive d lxfer hpc hper R h (inv_ne_zero ha)
  rw [Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ ha, one_smul] at h'
  rw [chart_regular_unit_col_eq]
  exact h'

include hfl in
/-- The cut of the one-letter unit column belongs to the signed calculus. -/
theorem chart_regular_unit_col_mem (e : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        vc [Z₀] (chartPure (frobRegAlg R).unit (Su (uF) 1)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] [Z₀] :=
  Submodule.subset_span ⟨_, chart_regular_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl, rfl⟩

/-- At the empty word the column of the chosen string unit is the identity. -/
theorem chart_regular_unit_col_nil (u : (Z₀).L → ℂ) :
    vc [] (chartPure (frobRegAlg R).unit (Su u 0)) = 1 := by
  rw [chart_vecCol_pure]
  have e : (Matrix.of fun (p : WL []) (_ : WL []) => Su u 0 p) = (1 : Matrix (WL []) (WL []) ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [stringUnitVec]
  rw [e, Matrix.one_kronecker_one]

/-- In particular the unit on the empty word is a map of the lifts. -/
theorem chart_regular_unit_col_nil_lift (u : (Z₀).L → ℂ) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (vc [] (chartPure (frobRegAlg R).unit (Su u 0))) := by
  rw [chart_regular_unit_col_nil]
  exact isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R []

/-- Reading the column of a pure unit vector at the numbering unit recovers that vector. -/
theorem chart_mapUnitVec_pure (U : List LO) (u : WL U → ℂ) :
    mapUnitVec M xfer roots conj keep positive d lxfer hpc R
      (vc U (chartPure (frobRegAlg R).unit u)) = chartPure (frobRegAlg R).unit u := by
  rw [chart_vecCol_pure, mapUnitVec]
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sum_wordL_nil M xfer roots conj keep positive d hpc, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, chartPure]
  exact mul_comm _ _

end SymPlGH.Paper.Section15Steps
