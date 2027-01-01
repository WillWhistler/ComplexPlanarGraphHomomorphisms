module

public import SymPlGH.Paper.Section15ConjPairsBundle
public import SymPlGH.Paper.Section15SecondWireConjHatMul
public import SymPlGH.Paper.Section15BundlesLabelsActUnit

/-!
# Lemma 15.68 for `J′ = J̄`: the scalars of the product, the unit and the Gram of the action of `J̄`

For the bundle `J′ = J̄` with the conjugate inclusion `ῑ` (Lemma 15.66), with `s = c^{1/2}` the square root of the scale
of the product of `J`:

* `conjPairsBundleMul_smul`: `s m′ = conj(m₀)`, the product read through the conjugate chart;
* `conjPairsBundleUnit_vec`: the unit is `u′ = s ῑ^* 𝟙`;
* `conjHatAct_conjPairs_unit`: `Σ_x (ῑ^* 𝟙)_x a′(x) = 1`, `a′ = conjHatAct ῑ`;
* `conjHatAct_conjPairs_gram`: `Σ_x a′(x) a′(x)^* = c 1`;
* `conjHatAct_conjPairs_mul`: `Σ_x (s m′)(x; k, x') a′(x) = Σ_{x, z, w'} c̄ · a′(x) (y̌(w')ᵀ ⊗ y̌(z₂))`.

Paper: Lemma 15.68; Lemmas 15.61, 15.66, 15.67; Lemma 15.17(a).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => conjPairsBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιJ" => ((BJ).X.incl : Matrix (stringWire d (pairWord true)) (BJ).X.Xo ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sJ" => (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))

/-- The inclusion of `J′` is the entrywise conjugate of that of `J`. -/
theorem conjPairs_incl_eq : (BC).X.incl = ((BJ).X.incl).map star := rfl

/-- **The product of `J′` read through the conjugate chart**: `s m′ = conj(m₀)`, `m₀ = ι^* v (ι ⊗ ι)`. -/
theorem conjPairsBundleMul_smul :
    sJ • conjPairsBundleMul M xfer roots conj keep positive d hpc = (pairsMul₀ d true (BJ).X.incl).map star := by
  have hs := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hst : star sJ = sJ := Complex.conj_ofReal _
  ext x p
  simp only [conjPairsBundleMul, pairLoopsBundleMul, entryConj_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, star_mul', star_inv₀, hst, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- **The unit of `J′`** is `u′ = s ῑ^* 𝟙`. -/
theorem conjPairsBundleUnit_vec :
    conjPairsBundleUnit M xfer roots conj keep positive d hpc *ᵥ
        ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) =
      sJ • ((BC).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) := by
  have hst : star sJ = sJ := Complex.conj_ofReal _
  have h1 : (1 : Matrix (stringWire d []) (stringWire d []) ℂ) default PUnit.unit = 1 := Matrix.one_apply_eq _
  funext x
  show ((entryConj (sJ • pairsUnit₀ d true (BJ).X.incl)) *ᵥ
    ((1 : Matrix (stringWire d []) (stringWire d []) ℂ)ᴴ *ᵥ fun _ => (1 : ℂ))) x =
      (sJ • (((BJ).X.incl.map star)ᴴ *ᵥ fun _ => (1 : ℂ))) x
  simp only [Matrix.mulVec, dotProduct, pairsUnit₀, h1, hst, Matrix.mul_apply, Finset.mul_sum, entryConj_apply,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.map_apply, star_star, pairOnes,
    Matrix.of_apply, mul_one, star_mul', star_one, Finset.univ_unique, Finset.sum_singleton, star_sum]
  rfl

/-- **The vector `ῑ^* 𝟙` acts on `V Vᵛ` by `1`** through the conjugate hats. -/
theorem conjHatAct_conjPairs_unit :
    ∑ x, ((BC).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) x • conjHatAct d (BC).X.incl x = 1 := by
  have hfix : ((BJ).X.incl * (BJ).X.inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [pairLoopsRange_range xfer conj keep true]
    exact (pairLoopsProj_spec d true).2.2.2.2
  let ι : Matrix (stringWire d (pairWord true)) (BJ).X.Xo ℂ := (BJ).X.incl
  have hfix' : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := hfix
  show ∑ x, ((ι.map star)ᴴ *ᵥ fun _ => (1 : ℂ)) x • conjHatAct d (ι.map star) x = 1
  calc ∑ x, ((ι.map star)ᴴ *ᵥ fun _ => (1 : ℂ)) x • conjHatAct d (ι.map star) x
      = (∑ x, (ιᴴ * pairOnes d true) x () • pairHatAct d true ι x).map star := by
        ext o i
        simp only [conjHatAct_map_star, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          star_sum, star_mul', Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, pairOnes,
          Matrix.of_apply, mul_one, star_star]
    _ = 1 := by
        rw [pairHatAct_unit d true ι hfix']
        ext o i
        simp [Matrix.one_apply]

/-- **The Gram of the action of `J′` through the conjugate hats**: `Σ_x a′(x) a′(x)^* = c 1`, `c` the scale of the
product of `J`. -/
theorem conjHatAct_conjPairs_gram :
    ∑ x, conjHatAct d (BC).X.incl x * (conjHatAct d (BC).X.incl x)ᴴ =
      ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) • 1 :=
  conjHatAct_gram d S.charts.rightForm S.charts.leftForm (BJ).X.incl (BJ).X.iso
    (pairLoopsRange_range xfer conj keep true) (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
    (pairLoopsBundle_gram M xfer roots conj keep positive d hpc true).choose_spec.2

/-- **The action of `J′` carries the product to the products of the actions** (the product clause of Lemma 15.68
for `J′`): `Σ_x (s m′)(x; k, x') a′(x) = Σ_{x, z, w'} c̄ · a′(x) (y̌(w')ᵀ ⊗ y̌(z₂))`. -/
theorem conjHatAct_conjPairs_mul (k x' : (BC).X.Xo) :
    ∑ x, (sJ • conjPairsBundleMul M xfer roots conj keep positive d hpc) x (k, x') • conjHatAct d (BC).X.incl x =
      ∑ x, ∑ z, ∑ w', star (ιJ z x' *
          (HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
            (β := Matrix (stringWire d (pairWord true) × stringWire d (loopWord true))
              ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo) ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (loopWord true) × stringWire d (pairWord true)) ℂ)
              (β := Matrix (stringWire d (loopWord true) × stringWire d (pairWord true))
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ (ιJ)ᴴ)
              (stringCross d (pairWord true) (loopWord true)))
            (ιJ ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
          (w', x) (k, (pairSplit d true z).1)) •
        (conjHatAct d (BC).X.incl x * ((conjLoopHat d w')ᵀ ⊗ₖ conjLoopHat d (pairSplit d true z).2)) := by
  rw [conjPairsBundleMul_smul, conjPairs_incl_eq]
  exact conjHatAct_pairsMul₀ d S.charts.rightForm S.charts.leftForm (BJ).X.iso
    (pairLoopsRange_range xfer conj keep true) k x'

end SymPlGH.Paper.Section15Steps
