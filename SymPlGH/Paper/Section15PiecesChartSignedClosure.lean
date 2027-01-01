module

public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnitCol
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# The closure of a cut piece as a map of the lifts, read as the trace (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at a central projection `e` with signed coordinates
`K` of the calculus of the lifts at `e`: the closure by the cups of the piece, from the right, is a map of the lifts from
`𝖠₀` to the unit. On the algebra `𝖠` it is the pairing with the unit, `y ↦ ⟨u, y⟩` (the inner product of `𝖠` being
the closure of `ch(a)^† ch(a')`, and `ch(u)` the identity of the cut piece), that is a multiple of the adjoint of the
unit `u : [] → [𝖠₀]` beside `𝒩`.

* `pqChart_trace_eq_dot`: in a chart of `A` as the matrices of `ℂ^{p|q}` the trace is the pairing with the unit,
  `tr Φ⁻¹(y) = ⟨u, y⟩`;
* `zeroPairCounit`: the adjoint `(1_𝒩 ⊗ u)^*` of the unit of `𝖠₀` beside `𝒩`, `[𝖠₀] → []`;
* `zeroPairUnit_isWordLiftMap`, `zeroPairCounit_isWordLiftMap`: both are maps of the lifts;
* `zeroPairCounit_mem_cutLiftCalc`: cut by `e`, a multiple of the counit is a map of the calculus at `e`;
* `zeroPairCounit_reading`: **the reading of the closure through the signed image is the trace**: with
  `u_A = c J^* ω(u)` the unit of an algebra `A` on the signed image, `ω(L_e (c̄ (1 ⊗ u)^*)) J y` summed over the unit
  is `tr Φ⁻¹(y)` in every chart `Φ` of `A`.

Paper: Lemma 15.72(ii), the paragraph *closures are traces*; Lemma 15.71 (Step 8, the unit and the inner product of
`𝖠`); Theorem 13.32.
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
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **In a chart as the matrices of `ℂ^{p|q}` the trace is the pairing with the unit**: `tr Φ⁻¹(y) = ⟨u, y⟩`. -/
theorem pqChart_trace_eq_dot {A : FinSuperStarAlgebra} {p q : ℕ} (Φ : PQChart A p q) (y : Fin A.N → ℂ) :
    (Φ.Φ.symm y).trace = star A.u ⬝ᵥ y := by
  have h := Φ.inner_eq 1 (Φ.Φ.symm y)
  rw [Φ.one, LinearEquiv.apply_symm_apply, Matrix.conjTranspose_one, Matrix.one_mul] at h
  exact h.symm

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
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "uc" => zeroPairUnitCol M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The counit of `𝖠₀` beside `𝒩`**: the adjoint `(1_𝒩 ⊗ u)^*` of the unit of `𝖠₀` on the words, `[𝖠₀] → []`. -/
def zeroPairCounit : Matrix (LL k []) (LL k [Z₀]) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)ᴴ

include hper in
/-- **The unit of `𝖠₀` beside `𝒩` is a map of the lifts.** -/
theorem zeroPairUnit_isWordLiftMap :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) := by
  have h := chart_regular_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R
    (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [chart_regular_unit_col_eq] at h
  exact h

include hper in
/-- **The counit of `𝖠₀` beside `𝒩` is a map of the lifts.** -/
theorem zeroPairCounit_isWordLiftMap :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) :=
  isWordLiftMap_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R
    (zeroPairUnit_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R)

/-- **A multiple of the counit, cut by `e`, is a map of the calculus of the lifts at `e`.** -/
theorem zeroPairCounit_mem_cutLiftCalc (e : Fin k → ℂ) (l : ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [] e *
        (l • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [Z₀] [] := by
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ l (Submodule.subset_span
    ⟨_, zeroPairCounit_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R, rfl⟩)

/-- The unit of `𝖠₀` beside `𝒩`, cut by `e`, is a map of the calculus of the lifts at `e`. -/
theorem zeroPairUnit_mem_cutLiftCalc (e : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] [Z₀] :=
  Submodule.subset_span ⟨_, zeroPairUnit_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R, rfl⟩

/-- **The counit cut by a self-adjoint `e` is the adjoint of the unit cut by `e`**:
`(L_e ⊗ 1)(1 ⊗ u)^* = ((L_e ⊗ 1)(1 ⊗ u))^*`. -/
theorem wordLeft_mul_zeroPairCounit {e : Fin k → ℂ} (he : regAlgStar (frobRegAlg R) e = e) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [] e *
        zeroPairCounit M xfer roots conj keep positive d hpc (k := k) =
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc))ᴴ := by
  rw [Matrix.conjTranspose_mul, zeroPairCounit]
  unfold wordLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The reading of the closure through the signed image is the trace** (Lemma 15.72(ii), *closures are traces*):
for a self-adjoint `e` and an algebra `A` on the signed image `J` whose unit is `c J^* ω(u)`, the multiple
`κ = c̄ (1 ⊗ u)^*` of the counit has `∑_t (ω(L_e κ) J y)_t = tr Φ⁻¹(y)` in every chart `Φ` of `A` as the matrices of
`ℂ^{p|q}`: an identity of linear forms on `End(ℂ^{p|q})`. -/
theorem zeroPairCounit_reading {e : Fin k → ℂ} (he : regAlgStar (frobRegAlg R) e = e)
    (K : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    {A : FinSuperStarAlgebra} (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (c : ℂ)
    (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q') (y : Fin A.N → ℂ) :
    ∑ t, ((K.ω [Z₀] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e *
        (star c • zeroPairCounit M xfer roots conj keep positive d hpc (k := k))) * J) *ᵥ y) t =
      (Φ.Φ.symm y).trace := by
  set U₀ := wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)
    with hU₀
  have hmem : U₀ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] [Z₀] :=
    zeroPairUnit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e
  rw [Matrix.mul_smul, wordLeft_mul_zeroPairCounit M xfer roots conj keep positive d lxfer hpc R he, ← hU₀,
    map_smul, K.adj U₀ hmem, pqChart_trace_eq_dot, hu]
  set w : K.S [Z₀] → ℂ := fun s => ∑ t, K.ω [] [Z₀] U₀ s t with hw
  rw [star_smul, smul_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec]
  simp only [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [← Matrix.mulVec_mulVec]
  generalize J *ᵥ y = v
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hw, Pi.star_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

end SymPlGH.Paper.Section15Steps
