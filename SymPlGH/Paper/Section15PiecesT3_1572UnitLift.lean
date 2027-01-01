module

public import SymPlGH.Paper.Section15PiecesT3_1572CellInputs
public import SymPlGH.Paper.Section15Lemma1575LiftPasses
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit

/-!
# Lemma 15.76 ((T3) insertion): the unit of `𝖠₀` as a lifted map

* `zeroWordUnitCol_succ`: the column of the unit of `𝖠₀` on a word of `n + 1` letters is the product over `𝒩` of
  the column on one letter and that on the rest;
* `bundleUnitVec_pass_block`: the unit `bundleUnitVec Z₀ fl` passes `Vᵛ V`;
* `t3UnitLift_exists`: a unit `u` of `𝖠₀` passing `Vᵛ V`, with `∑ u_l B_l = 1`, whose columns on the words of every
  length are maps of the lifts passed by the pieces.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2c).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

/-- **The column of the unit of `𝖠₀` on a word of `n + 1` letters** is the product of the column on the first letter
and that on the rest. -/
theorem zeroWordUnitCol_succ (u : (Z₀).L → ℂ) (n : ℕ) :
    (Matrix.of fun (p : WL (zw (n + 1))) (_ : WL []) => Su u (n + 1) p) =
      wordTensor M xfer roots conj keep positive d hpc (Matrix.of fun (p : WL [Z₀]) (_ : WL []) => Su u 1 p)
        (Matrix.of fun (p : WL (zw n)) (_ : WL []) => Su u n p) := by
  ext ⟨l, w⟩ t
  simp only [wordTensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  change u l * Su u n w = (u l * 1) * Su u n w
  rw [mul_one]

include lxfer in
/-- **The unit `bundleUnitVec Z₀ fl` of `𝖠₀` passes `Vᵛ V`**, in block form, for a lift `fl` of the unit. -/
theorem bundleUnitVec_pass_block {fl : Matrix (Z₀).L (unitBundle M xfer roots conj keep positive d hpc).L ℂ}
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base (Z₀).base
      (pairsUnit₀ d true (Z₀).X.incl) fl) :
    ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
      ∑ l, bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl l () *
          bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
        if y = y'' then bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl l'' () else 0 := by
  intro y y'' l''
  have h := congrFun ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer (Z₀) (Z₀)
    (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.1 [false, true] (Pi.single y'' 1)) (y, l'')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul] at h
  simp only [bundleUnitVec, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_one]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (hper : 2 < period)

/-- **The unit of `𝖠₀` as a lifted map** (Lemma 15.76, the proof; Lemma 15.75 (T2c)): there is a unit `u` of `𝖠₀`
passing `Vᵛ V` unchanged, with `∑ u_l B_l = 1`, whose column `1_𝒩 ⊗ u^{⊗ n}` on the word of every length `n` is a map
of the lifts passed by the pieces. -/
theorem t3UnitLift_exists :
    ∃ u : (Z₀).L → ℂ,
      (∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
        ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
          if y = y'' then u l'' else 0) ∧
      ∑ l, u l • B₀ l = 1 ∧
      ∀ n : ℕ,
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
          (vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) (chartPure (frobRegAlg R).unit (Su u n))) ∧
        PassesPieces M xfer roots conj keep positive d lxfer hpc R
          (vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) (chartPure (frobRegAlg R).unit (Su u n))) := by
  obtain ⟨fl, hfl⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := unitBundle M xfer roots conj keep positive d hpc) (B' := Z₀)
    ⟨1, one_ne_zero, by rw [one_smul]; exact chartUnit_F0 M xfer roots conj keep positive d hpc⟩
  set u : (Z₀).L → ℂ := fun y => bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl y () with hudef
  refine ⟨u, fun y y'' l'' => ?_, chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc hfl,
    fun n => ⟨?_, ?_⟩⟩
  · have h := congrFun ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer (Z₀) (Z₀)
      (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.1 [false, true] (Pi.single y'' 1)) (y, l'')
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul] at h
    simp only [hudef, bundleUnitVec, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_one]
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · induction n with
    | zero =>
      erw [chart_regular_unit_col_nil]
      exact isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R []
    | succ n ih =>
      have h1 := chart_regular_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl
      have h2 := isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R h1 ih
      rw [chart_vecCol_pure, chart_vecCol_pure, liftWordProd_one_kron_both] at h2
      rw [chart_vecCol_pure, zeroWordUnitCol_succ]
      exact h2
  · have hlift : ∀ m : ℕ, IsLiftedWordMap M xfer roots conj keep positive d hpc
        (Matrix.of fun (p : WL (zw (m + 1))) (_ : WL []) => Su u (m + 1) p) := by
      intro m
      induction m with
      | zero =>
        have e : (Matrix.of fun (p : WL (zw (0 + 1))) (_ : WL []) => Su u (0 + 1) p) =
            singleCol M xfer roots conj keep positive d hpc (Z₀)
              (bundleUnitVecL M xfer roots conj keep positive d hpc (Z₀) fl) := by
          ext ⟨l, w⟩ t
          simp [singleCol, bundleUnitVecL, hudef, bundleUnitVec, stringUnitVec]
        rw [e]
        exact IsLiftedWordMap.unit (Z₀) (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl
      | succ m ih =>
        rw [zeroWordUnitCol_succ]
        refine IsLiftedWordMap.tensor ?_ ih
        have e : (Matrix.of fun (p : WL [Z₀]) (_ : WL []) => Su u 1 p) =
            singleCol M xfer roots conj keep positive d hpc (Z₀)
              (bundleUnitVecL M xfer roots conj keep positive d hpc (Z₀) fl) := by
          ext ⟨l, w⟩ t
          simp [singleCol, bundleUnitVecL, hudef, bundleUnitVec, stringUnitVec]
        rw [e]
        exact IsLiftedWordMap.unit (Z₀) (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl
    rcases n with _ | m
    · erw [chart_regular_unit_col_nil]
      exact passesPieces_one M xfer roots conj keep positive d lxfer hpc R []
    · rw [chart_vecCol_pure]
      exact passesPieces_of_lifted M xfer roots conj keep positive d lxfer hpc R (hlift m)

end SymPlGH.Paper.Section15Steps
