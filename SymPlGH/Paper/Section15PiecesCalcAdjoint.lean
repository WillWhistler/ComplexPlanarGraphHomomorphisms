module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesT2_1572String
public import SymPlGH.Paper.Section15NumberingRealisable
public import SymPlGH.Paper.Section15CutsNumberingAlgebra

/-!
# The maps of the calculus of the lifts at a self-adjoint cut are closed under adjoints

* `wordLeft_conjTranspose`, `wordRight_conjTranspose`: the adjoints of the two actions of `𝒩` on the lifts of a word;
* `liftWordProd_one_right_conjTranspose`, `liftWordProd_one_left_conjTranspose`: adjoints of `g ⊗_𝒩 1`, `1 ⊗_𝒩 g`;
* `isWordLiftMap_conjTranspose`: the adjoint of a map of the lifts of words is a map of the lifts;
* `cutLiftCalc_adj_mem`: the maps of the calculus at a self-adjoint cut are closed under adjoints.

Paper: Lemma 15.75 (T2e); Theorem 13.32.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

/-! ### Adjoints of the maps of the calculus at a cut -/

/-- The adjoint of the left action of `𝒩` on the lifts of a word: `(L_z ⊗ 1)^* = L_{z^*} ⊗ 1`. -/
theorem wordLeft_conjTranspose (U : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    (Lf U z)ᴴ = Lf U (regAlgStar (frobRegAlg R) z) := by
  unfold wordLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj]

/-- The adjoint of the right action of `𝒩` on the lifts of a word: `ρ(w)^* = ρ(w^♯)`. -/
theorem wordRight_conjTranspose (U : List (LiftObj M xfer roots conj keep positive d hpc)) (w : Fin k → ℂ) :
    (Rt U w)ᴴ = Rt U (rightStar (frobRegAlg R) w) := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) w
  unfold wordRight
  rw [numberedRightAct_eq_conj, numberedRightAct_eq_conj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR,
    Matrix.mul_assoc]
  rfl

/-- The adjoint of `f ⊗_𝒩 1` is `f^* ⊗_𝒩 1`. -/
theorem liftWordProd_one_right_conjTranspose {U U' V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f : Matrix (LL k U') (LL k U) ℂ) :
    (LWP f (1 : Matrix (LL k V) (LL k V) ℂ))ᴴ = LWP fᴴ (1 : Matrix (LL k V) (LL k V) ℂ) := by
  unfold liftWordProd
  rw [carriedPast_one, carriedPast_one, Matrix.mul_one, Matrix.mul_one, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The adjoint of `1 ⊗_𝒩 g` is `1 ⊗_𝒩 g^*`. -/
theorem liftWordProd_one_left_conjTranspose {U V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (LL k V') (LL k V) ℂ) :
    (LWP (1 : Matrix (LL k U) (LL k U) ℂ) g)ᴴ = LWP (1 : Matrix (LL k U) (LL k U) ℂ) gᴴ := by
  unfold liftWordProd carriedPast
  simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.one_kronecker_one, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc]

/-- **The adjoint of a map of the lifts of words is a map of the lifts.** -/
theorem isWordLiftMap_conjTranspose {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (LL k U') (LL k U) ℂ} (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R gᴴ := by
  obtain ⟨hre, hl, hr, hp⟩ := hg
  refine ⟨?_, fun z => ?_, fun w => ?_, fun Z => ?_⟩
  · rcases hre with h0 | h
    · left; rw [h0, Matrix.conjTranspose_zero]
    · right; exact liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R h
  · have h := hl (regAlgStar (frobRegAlg R) z)
    rw [← wordLeft_conjTranspose, ← wordLeft_conjTranspose] at h
    have h' := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h'
    exact h'.symm
  · have h := hr (rightStar (frobRegAlg R) w)
    rw [← wordRight_conjTranspose, ← wordRight_conjTranspose] at h
    have h' := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h'
    exact h'.symm
  · have hZ := hp Z
    obtain ⟨u1, u2⟩ := liftWordCross_unitary M xfer roots conj keep positive d lxfer hpc (k := k) U [Z]
    obtain ⟨v1, v2⟩ := liftWordCross_unitary M xfer roots conj keep positive d lxfer hpc (k := k) U' [Z]
    have e1 : LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) =
        (liftWordCross M xfer roots conj keep positive d hpc (k := k) U' [Z])ᴴ *
          LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g * liftWordCross M xfer roots conj keep positive d hpc U [Z] := by
      rw [Matrix.mul_assoc, ← hZ, ← Matrix.mul_assoc, v1, Matrix.one_mul]
    have e2 := congrArg Matrix.conjTranspose e1
    rw [liftWordProd_one_right_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, liftWordProd_one_left_conjTranspose] at e2
    rw [e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u2, Matrix.one_mul]

/-- **The maps of the calculus at a self-adjoint cut are closed under adjoints**: the adjoint of `(L_e ⊗ 1) g`, `g`
a map of the lifts, is `(L_e ⊗ 1) g^*`. -/
theorem cutLiftCalc_adj_mem (hs : regAlgStar (frobRegAlg R) e = e)
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {h : Matrix (LL k U') (LL k U) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') :
    hᴴ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U' U := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hg' := isWordLiftMap_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R hg
    refine Submodule.subset_span ⟨gᴴ, hg', ?_⟩
    rw [Matrix.conjTranspose_mul, wordLeft_conjTranspose, hs, hg'.2.1 e]
  | zero => rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

end SymPlGH.Paper.Section15Steps
