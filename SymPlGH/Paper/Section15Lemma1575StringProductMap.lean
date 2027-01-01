module

public import SymPlGH.Paper.Section15PiecesChartProduct
public import SymPlGH.Paper.Section13CompletionActions
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsAlg

/-!
# Lemma 15.75 (T2e): the product of a string read as a map of the lifts

* `liftChartProduct_eq_rightAct`: the product `a b` of two vectors of `𝒩 ⊗ H`, formed with the passage of the
  numbering of `b` through `a`, is `∑ μ(t, l) (a · b_l)`, the vector `a` acted on from the right by the numbering of
  `b` at each coordinate `l`, followed by the product `μ` of the coordinates.

Paper: Lemma 15.75 (T2e), the proof, *the algebra of a string*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record

variable {Λ H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype H] [DecidableEq H]

/-- Six nested sums, reordered. -/
theorem sum_six_perm {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (F : α → β → γ → δ → ε → ζ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f = ∑ f, ∑ d, ∑ c, ∑ a, ∑ b, ∑ e, F a b c d e f := by
  have h1 : ∀ a b c d, ∑ e, ∑ f, F a b c d e f = ∑ f, ∑ e, F a b c d e f := fun _ _ _ _ => Finset.sum_comm
  simp only [h1]
  have h2 : ∀ a b c, ∑ d, ∑ f, ∑ e, F a b c d e f = ∑ f, ∑ d, ∑ e, F a b c d e f := fun _ _ _ => Finset.sum_comm
  simp only [h2]
  have h3 : ∀ a b, ∑ c, ∑ f, ∑ d, ∑ e, F a b c d e f = ∑ f, ∑ c, ∑ d, ∑ e, F a b c d e f :=
    fun _ _ => Finset.sum_comm
  simp only [h3]
  have h4 : ∀ a, ∑ b, ∑ f, ∑ c, ∑ d, ∑ e, F a b c d e f = ∑ f, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e f :=
    fun _ => Finset.sum_comm
  simp only [h4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h5 : ∀ a b, ∑ c, ∑ d, ∑ e, F a b c d e f = ∑ d, ∑ c, ∑ e, F a b c d e f := fun _ _ => Finset.sum_comm
  simp only [h5]
  have h6 : ∀ a, ∑ b, ∑ d, ∑ c, ∑ e, F a b c d e f = ∑ d, ∑ b, ∑ c, ∑ e, F a b c d e f := fun _ => Finset.sum_comm
  simp only [h6]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h7 : ∀ a, ∑ b, ∑ c, ∑ e, F a b c d e f = ∑ c, ∑ b, ∑ e, F a b c d e f := fun _ => Finset.sum_comm
  simp only [h7]
  rw [Finset.sum_comm]

/-- **The product of two vectors of `𝒩 ⊗ H` through the right action** (Lemma 15.75, *the algebra of a string*):
`a b = ∑_{t, l} μ(t, l) ∑_n b(n, l) (a · δ_n)(·, t)`. -/
theorem liftChartProduct_eq_rightAct (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ) (μ : Matrix H (H × H) ℂ)
    (a b : Λ × H → ℂ) :
    liftChartProduct A Q μ a b = fun p => ∑ t, ∑ l, μ p.2 (t, l) *
      ∑ n, b (n, l) * (SymPlGH.Paper.numberedRightAct A Q (Pi.single n 1) *ᵥ a) (p.1, t) := by
  funext ⟨x, j⟩
  simp only [liftChartProduct, liftChartPair, chartPure, SymPlGH.Paper.numberedRightAct, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (sum_six_perm (fun i h n l r t => a (i, h) * b (n, l) *
    (Q.cinv (r, t) (h, n) * (A.mul x (i, r) * μ j (t, l))))).trans ?_
  iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end SymPlGH.Paper.Section15Steps

/-! ### Maps of the calculus from the unit -/

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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

/-- **The maps of the calculus at a cut commute with the right actions.** -/
theorem cutLiftCalc_comm_wordRight {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {h : Matrix (LL k U') (LL k U) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') (z : Fin k → ℂ) :
    h * Rt U z = Rt U' z * h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc, hg.2.2.1 z, ← Matrix.mul_assoc, wordLeft_wordRight_comm, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- **The maps of the calculus at a central cut commute with the left actions.** -/
theorem cutLiftCalc_comm_wordLeft (hcen : RegAlgCentral (frobRegAlg R) e)
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {h : Matrix (LL k U') (LL k U) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') (z : Fin k → ℂ) :
    h * Lf U z = Lf U' z * h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc,
      wordLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R U' hcen z, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- The column of a vector, at the unit, is the vector. -/
theorem vecCol_mulVec_unitVecNil (U : List (LiftObj M xfer roots conj keep positive d hpc)) (v : LL k U → ℂ) :
    vecCol M xfer roots conj keep positive d lxfer hpc R U v *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R = v := by
  have h : vecCol M xfer roots conj keep positive d lxfer hpc R U v *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R =
      (leftMulR (frobRegAlg R) (frobRegAlg R).unit ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ v := by
    rw [leftMulR_eq_sum_single M xfer roots conj keep positive d lxfer hpc R (frobRegAlg R).unit]
    funext p
    simp only [vecCol, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, unitVecNil,
      sum_wordL_nil M xfer roots conj keep positive d hpc, Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [h, leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- On the unit of `𝒩`, the right action of `z` is the left action of `z`. -/
theorem wordRight_nil_unitVecNil (z : Fin k → ℂ) :
    Rt [] z *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R =
      Lf [] z *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R := by
  have hR : Rt [] z = rightMulR (frobRegAlg R) z ⊗ₖ
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc []) (wordL M xfer roots conj keep positive d hpc []) ℂ) := by
    exact SignedCoordsAt.wordRight_nil_eq M xfer roots conj keep positive d lxfer hpc R z
  rw [hR]
  funext ⟨i, t⟩
  simp only [wordLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, unitVecNil,
    sum_wordL_nil M xfer roots conj keep positive d hpc, Matrix.kroneckerMap_apply, one_wordL_nil, mul_one,
    leftMulR, rightMulR, Matrix.of_apply, Finset.sum_mul]
  have h1 : ∀ b, ∑ a, (frobRegAlg R).mul i (a, b) * z b * (frobRegAlg R).unit a = z b * if i = b then 1 else 0 := by
    intro b
    rw [← (frobRegAlg R).unit_mul i b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ a, ∑ b, (frobRegAlg R).mul i (a, b) * z a * (frobRegAlg R).unit b = z a * if i = a then 1 else 0 := by
    intro a
    rw [← frobRegAlg_mul_unit R i a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2]

/-- **The value at the unit of a map of the calculus from the unit has equal actions**: `(R_z ⊗ 1) v = (L_z ⊗ 1) v`,
and `(L_e ⊗ 1) v = v`. -/
theorem cutLiftCalc_unit_actions (he : regAlgProd (frobRegAlg R) e e = e)
    {U : List (LiftObj M xfer roots conj keep positive d hpc)} {v : LL k U → ℂ}
    (hv : vecCol M xfer roots conj keep positive d lxfer hpc R U v ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] U) :
    (∀ z, Rt U z *ᵥ v = Lf U z *ᵥ v) ∧ Lf U e *ᵥ v = v := by
  refine ⟨fun z => ?_, ?_⟩
  · have h1 := congrArg (· *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R)
      (cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hv z)
    have h2 := congrArg (· *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R)
      (vecCol_leftLinear M xfer roots conj keep positive d lxfer hpc R U v z)
    simp only [← Matrix.mulVec_mulVec, vecCol_mulVec_unitVecNil, wordRight_nil_unitVecNil] at h1 h2
    rw [← h1, h2]
  · have h := congrArg (· *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R)
      (cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R he hv)
    simpa only [← Matrix.mulVec_mulVec, vecCol_mulVec_unitVecNil] using h


/-- **The product of the word of `n` bundles of `𝖠₀` as a matrix** `[𝖠₀ⁿ, 𝖠₀ⁿ] → [𝖠₀ⁿ]` of the bundles, formed with the
passages of the factors through one another. -/
def strProdMat (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (n : ℕ) :
    Matrix (wordL M xfer roots conj keep positive d hpc (zw n)) (wordL M xfer roots conj keep positive d hpc (zw n ++ zw n)) ℂ :=
  fun w p => stringMul M xfer roots conj keep positive d hpc μ n w (wordAppend M xfer roots conj keep positive d hpc (zw n) (zw n) p)

/-- **The product of the algebra of a string cut by `e`** (Lemma 15.75 (T2e)), on the lifts:
`(L_e ⊗ 1)(1_𝒩 ⊗ m)`, `m` the product of the word. -/
def strProdMap (e : Fin k → ℂ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (n : ℕ) :
    Matrix (LL k (zw n)) (LL k (zw n ++ zw n)) ℂ :=
  Lf (zw n) e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ strProdMat M xfer roots conj keep positive d hpc μ n)

/-- **The product of a string reads the product of two maps of the calculus from the unit** (Lemma 15.75 (T2e),
*the algebra of a string*): `(L_e ⊗ m)(v ⊗_𝒩 w) = v w` for vectors `v`, `w` whose columns are maps of the calculus
at a central cut `e`. -/
theorem strProdMap_vecCol (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (n : ℕ) {v w : LL k (zw n) → ℂ}
    (hv : vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) v ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n))
    (hw : vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) w ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n)) :
    strProdMap M xfer roots conj keep positive d lxfer hpc R e μ n *
        LWP (vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) v)
          (vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) w) =
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw n)
        (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R n)
          (stringMul M xfer roots conj keep positive d hpc μ n) v w) := by
  set f := vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) v with hf
  set g := vecCol M xfer roots conj keep positive d lxfer hpc R (zw n) w with hg
  set X := strProdMat M xfer roots conj keep positive d hpc μ n
  have hfl := cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hv
  have hfr := cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hv
  have hgl := cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hw
  have hcut : Lf (zw n) e * f = f := cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R he hv
  -- the cut by `e` is absorbed by the product of the two columns
  have hE : Lf (zw n ++ zw n) e * LWP f g = LWP f g := by
    rw [wordLeft_append, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ f 1 g hfr
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), hcut, Matrix.one_mul]
  have hK : ∀ z : Fin k → ℂ, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * Lf (zw n ++ zw n) z =
      Lf (zw n) z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) := by
    intro z
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hA : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ n * LWP f g =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * LWP f g := by
    unfold strProdMap
    rw [← hK e, Matrix.mul_assoc, hE]
  have hP := fun z => liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hfl hfr hgl z
  have hlin : ∀ z, (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * LWP f g) * Lf ([] ++ []) z =
      Lf (zw n) z * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * LWP f g) := by
    intro z
    rw [Matrix.mul_assoc, hP z, ← Matrix.mul_assoc, hK z, Matrix.mul_assoc]
  rw [hA, ← vecCol_unit_eq M xfer roots conj keep positive d lxfer hpc R (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) * LWP f g) hlin]
  congr 1
  -- the value at the unit
  have hspl : LWP f g = LWP f (1 : Matrix (LL k (zw n)) (LL k (zw n)) ℂ) *
      (show Matrix (LL k ([] ++ zw n)) (LL k ([] ++ [])) ℂ from g) := by
    rw [liftWordProd_split M xfer roots conj keep positive d lxfer hpc R f g,
      liftWordProd_nil_left M xfer roots conj keep positive d lxfer hpc R g]
  have hgu : (show Matrix (LL k ([] ++ zw n)) (LL k ([] ++ [])) ℂ from g) *ᵥ
      unitVecNil M xfer roots conj keep positive d lxfer hpc R = w :=
    vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R (zw n) w
  rw [hspl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgu,
    liftChartProduct_eq_rightAct]
  have hact := (cutLiftCalc_unit_actions M xfer roots conj keep positive d lxfer hpc hper R he hv).1
  have hact' : ∀ z, SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R n) z *ᵥ v =
      Lf (zw n) z *ᵥ v := hact
  funext ⟨x, j⟩
  simp only [hact']
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, liftWordProd_one_right_apply,
    wordAppend_nil_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    hf, vecCol, Matrix.of_apply, X, strProdMat, wordLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hb)) (by simp)]
  simp only [if_true, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  conv_rhs => rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (wordAppend M xfer roots conj keep positive d hpc (zw n) (zw n)) _ _ fun x2 => ?_
  congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The coordinates of the lift of the word of `T₁ T′` as those of the word of `T₁` followed by that of `T′`. -/
abbrev zwCast (xs ys : List (Cs.X pieceSort)) : LL k (zw (xs ++ ys).length) ≃ LL k (zw xs.length ++ zw ys.length) :=
  Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))

/-- **The display `ch_T(u₁ ⊗ x′)` with the full unit of `T₁`** (Lemma 15.75 (T2e), *the rest of a string*): the chart
of `T = T₁ T′` takes the same value on `a ⊗_𝒩 x′` and on `P₁ a ⊗_𝒩 x′`, for the projection `P₁` onto the algebra of
`T₁` when the projection of `T` is `P₁ ⊗_𝒩 Q` and the chart of `T` factors through it. With `a` the full unit and
`P₁ a` the unit of the algebra of `T₁`, the display holds with either unit. -/
theorem chart_tensor_proj_left (e : Fin k → ℂ) (xs ys : List (Cs.X pieceSort))
    (pairs : Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ)
    (P₁ : Matrix (LL k (zw xs.length)) (LL k (zw xs.length)) ℂ) (Q : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ)
    (hfac : ∀ v, pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs *ᵥ v) =
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) v)
    (hsplit : (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix
        (zwCast M xfer roots conj keep positive d lxfer hpc xs ys).symm
        (zwCast M xfer roots conj keep positive d lxfer hpc xs ys).symm = LWP P₁ Q)
    (hidem : P₁ * P₁ = P₁) (hP₁l : ∀ z, P₁ * Lf (zw xs.length) z = Lf (zw xs.length) z * P₁)
    (hP₁r : ∀ w, P₁ * Rt (zw xs.length) w = Rt (zw xs.length) w * P₁)
    (hQl : ∀ z, Q * Lf (zw ys.length) z = Lf (zw ys.length) z * Q)
    (a : LL k (zw xs.length) → ℂ)
    (har : ∀ w, vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) a * Rt [] w =
      Rt (zw xs.length) w * vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) a)
    (x' : Matrix (LL k (zw ys.length)) (LL k []) ℂ) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
        (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
          ((LWP (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (P₁ *ᵥ a)) x').submatrix
            (zwCast M xfer roots conj keep positive d lxfer hpc xs ys) id)) =
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
        (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
          ((LWP (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) a) x').submatrix
            (zwCast M xfer roots conj keep positive d lxfer hpc xs ys) id)) := by
  set C := zwCast M xfer roots conj keep positive d lxfer hpc xs ys
  set P := stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs
  set f := vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) a
  have h1 : vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (P₁ *ᵥ a) = P₁ * f := by
    ext p ⟨r, t⟩
    have h := congrArg (· *ᵥ a) (hP₁l (Pi.single r 1))
    simp only [← Matrix.mulVec_mulVec] at h
    change (Lf (zw xs.length) (Pi.single r 1) *ᵥ (P₁ *ᵥ a)) p = (P₁ * f) p (r, t)
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, f, vecCol, Matrix.of_apply]
    rfl
  have h2 : LWP (P₁ * f) x' = LWP P₁ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) * LWP f x' := by
    have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R P₁ f 1 x' har
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
    rwa [Matrix.one_mul] at h
  have h3 : LWP P₁ Q * LWP P₁ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) = LWP P₁ Q := by
    rw [← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R P₁ P₁ Q 1 hP₁r hQl, hidem, Matrix.mul_one]
  have hP : P = (LWP P₁ Q).submatrix C C := by
    rw [← hsplit, Matrix.submatrix_submatrix]
    simp
  have hPA : P * (LWP P₁ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ)).submatrix C C = P := by
    rw [hP, Matrix.submatrix_mul_equiv, h3]
  rw [h1, h2]
  unfold mapUnitVec
  rw [show ((LWP P₁ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) * LWP f x').submatrix C id :
      Matrix (LL k (zw (xs ++ ys).length)) (LL k []) ℂ) =
      (LWP P₁ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ)).submatrix C C *
        (LWP f x').submatrix C id from by rw [Matrix.submatrix_mul_equiv],
    ← Matrix.mulVec_mulVec, ← hfac, Matrix.mulVec_mulVec, hPA, hfac]

end SymPlGH.Paper.Section15Steps
