module

public import SymPlGH.Paper.Section15PiecesChartSignedProduct
public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc
public import SymPlGH.Paper.Section15PiecesChartSummandDimLift
public import SymPlGH.Paper.Section15CutsGradeCornerF0
public import SymPlGH.Paper.Section15StepsLiftsInverseProof
public import SymPlGH.Paper.Section15StepsLiftsRuleProduct
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# The relations of Step 3 for the product of `𝔄̲` in the calculus of the lifts at a cut (Lemma 15.72, Step 8)

The product `m̲` of the bundle `𝔄̲` of the grade-zero algebra on the words, cut by `e`, `μ = L_e (1 ⊗ m̲)`, is a map
of the calculus of the lifts at `e`. For a bundled map `Ẑ̲` of `𝔄̲` with `m̲ (1 ⊗ Ẑ̲) m̲^* = r · 1` (the column of Step 3,
lifted), and `Ẑ = L_e (1 ⊗ Ẑ̲ ⊗ 1)`:

* `zeroAlgCode_column`: **the column of the bundled code from the column of `𝔄`** (rule (L2)): for a map `D₀` of
  `𝔄`, a nonzero multiple of a map of `𝔉₀`, with the lift `D̲`, `m₀ (1 ⊗ D₀) m₀^* = r · 1` gives
  `m̲ (1 ⊗ D̲) m̲^* = r · 1`;
* `zeroMulWord_special`, `zeroMulWord_column`: the two relations on the words;
* `zeroMul_cut_special`: **`μ μ^* = 1_e`**;
* `zeroMul_cut_mem`, `zeroMul_cut_adj_mem`: `μ` and `μ^*` are maps of the calculus at the cut;
* `zeroMul_cut_column`: **`μ (1_e ⊗_𝒩 Ẑ) μ^* = r · 1_e`**.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the facts that Step 3 provides hold for the bundled maps with
the numbering adjoined); Lemma 15.63 (Step 3); rule (L2).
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
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "mA" => zeroMulWord M xfer roots conj keep positive d hpc

/-- **The column of the bundled code of `𝔄` from the column of `𝔄`** (Lemma 15.72, Step 8; rule (L2)): for a map `D₀`
of `𝔄` whose nonzero multiple is a map of `𝔉₀`, with a lift `D̲`, the column `m₀ (1 ⊗ D₀) m₀^* = r · 1` of the
normalised product `m₀` of `𝔄` gives the column `m̲ (1 ⊗ D̲) m̲^* = r · 1` of the bundled product. -/
theorem zeroAlgCode_column (D₀ : Matrix (BA).X.Xo (BA).X.Xo ℂ) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hD₀ : F0Map (BA).X (BA).X (c₀ • D₀)) {Dl : Matrix (BA).L (BA).L ℂ}
    (hDl : IsLiftOf (BA).base (BA).base D₀ Dl) (r : ℂ)
    (h : zeroAlgMul M xfer roots conj keep positive d hpc * ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ D₀) *
      (zeroAlgMul M xfer roots conj keep positive d hpc)ᴴ = r • 1) :
    (zeroAlgCode M xfer roots conj keep positive d hpc).m * ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ Dl) *
      (zeroAlgCode M xfer roots conj keep positive d hpc).mᴴ = r • 1 := by
  have hj := (BA).juxt_isJuxt (BA)
  have hF1 := F0Map_one (BA).X
  have hFt := F0Map.juxt' hF1 hD₀ hj hj
  have e1 : (1 : Matrix ((BA).X.Xo × (BA).X.Xo) ((BA).X.Xo × (BA).X.Xo) ℂ)ᴴ *
      ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ (c₀ • D₀)) * 1 = c₀ • ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ D₀) := by
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_smul]
  obtain ⟨Fl', hFl'⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := (BA).juxt (BA)) (B' := (BA).juxt (BA)) ⟨1, one_ne_zero, by rw [one_smul]; exact hFt⟩
  have hU := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have hUF' := rule_L2_tensor_shore hpc (BA).base (BA).base ((BA).juxt (BA)).base (BA).base (BA).base
    ((BA).juxt (BA)).base 1 1 _ _ 1 (c₀ • D₀) 1 (c₀ • Dl) Fl' hj hj hU hU hF1 hD₀ (isLiftOf_one_lift _)
    (isLiftOf_smul_lift c₀ hDl) hFl'
  rw [e1] at hFl'
  have hFl := isLiftOf_smul_lift c₀⁻¹ hFl'
  rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hFl
  rw [Matrix.kronecker_smul, Matrix.smul_mul] at hUF'
  exact liftedProduct_column hpc hU (zeroAlgMl_spec M xfer roots conj keep positive d hpc) hFl
    (by rw [Matrix.mul_smul, hUF', smul_smul, inv_mul_cancel₀ hc₀, one_smul]) r h

/-- **The product of `𝔄̲` on the words is special**: `m̲ m̲^* = 1`. -/
theorem zeroMulWord_special : mA * (mA)ᴴ = (1 : ℂ) • 1 := by
  unfold zeroMulWord prodWord
  exact besideOne_special _ 1 (by rw [(zeroAlgCode M xfer roots conj keep positive d hpc).frob.special, one_smul])

/-- **The column of `m̲` on the words**: `m̲ (1 ⊗ Ẑ̲) m̲^* = r · 1` for the bundled product gives the relation on the
words, `Ẑ̲` beside the identity of the empty word. -/
theorem zeroMulWord_column (Zb : Matrix (BA).L (BA).L ℂ) (r : ℂ)
    (h : (zeroAlgCode M xfer roots conj keep positive d hpc).m * ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ Zb) *
      (zeroAlgCode M xfer roots conj keep positive d hpc).mᴴ = r • 1) :
    mA * pairOneKron M xfer roots conj keep positive d hpc (BA) (Zb ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) * (mA)ᴴ =
      r • 1 := by
  unfold zeroMulWord prodWord pairOneKron
  exact besideOne_column _ Zb r h

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

/-- **The special relation of the product of `𝔄̲` at the cut** (Lemma 15.72, Step 8): `μ μ^* = 1_e` for
`μ = L_e (1 ⊗ m̲)`. -/
theorem zeroMul_cut_special (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA)ᴴ =
      (1 : ℂ) • wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e :=
  cutOneKron_special M xfer roots conj keep positive d lxfer hpc R he hs mA 1
    (zeroMulWord_special M xfer roots conj keep positive d hpc)

/-- **The column of the product of `𝔄̲` at the cut** (Lemma 15.72, Step 8): `m̲ (1 ⊗ Ẑ̲) m̲^* = r · 1` gives
`μ (1_e ⊗_𝒩 Ẑ) μ^* = r · 1_e` for `μ = L_e (1 ⊗ m̲)` and `Ẑ = L_e (1 ⊗ Ẑ̲ ⊗ 1)`. -/
theorem zeroMul_cut_column (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (Zb : Matrix (BA).L (BA).L ℂ) (r : ℂ)
    (h : (zeroAlgCode M xfer roots conj keep positive d hpc).m * ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ Zb) *
      (zeroAlgCode M xfer roots conj keep positive d hpc).mᴴ = r • 1) :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e)
          (cutOneKron M xfer roots conj keep positive d lxfer hpc R e (Zb ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ))) *
        (cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA)ᴴ =
      r • wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e :=
  cutOneKron_column M xfer roots conj keep positive d lxfer hpc R he hs hc hC (BA) mA _ r
    (zeroMulWord_column M xfer roots conj keep positive d hpc Zb r h)

/-- **The product of `𝔄̲` at the cut is a map of the calculus**: `μ = L_e (1 ⊗ m̲)`. -/
theorem zeroMul_cut_mem :
    cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps ([BA] ++ [BA]) [BA] :=
  zeroMulWord_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

/-- **The adjoint of the product of `𝔄̲` at a self-adjoint cut is a map of the calculus**: `μ^*`. -/
theorem zeroMul_cut_adj_mem (hs : regAlgStar (frobRegAlg R) e = e) :
    (cutOneKron M xfer roots conj keep positive d lxfer hpc R e mA)ᴴ ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [BA] ([BA] ++ [BA]) :=
  cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs
    (zeroMul_cut_mem M xfer roots conj keep positive d lxfer hpc hper R)

end SymPlGH.Paper.Section15Steps
