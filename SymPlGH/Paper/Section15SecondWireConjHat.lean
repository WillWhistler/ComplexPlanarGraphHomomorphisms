module

public import SymPlGH.Paper.Section15BundlesLabelsActPairMul
public import SymPlGH.Paper.Section15PairsOfLoopsHatGram

/-!
# Lemma 15.68 for `J′ = J̄`: the conjugate chart and the action of the pairs on `V Vᵛ`

The second structure of piece labels is the conjugate `J̄` of `J` (Lemma 15.66). A coordinate `w` of the algebra `C̄`
acts through the entrywise conjugate of its matrix, `y̌ = f^{-1/2} χ̄(y)` (`conjLoopHat`), and a vector of the object
acts on `V Vᵛ` by the recipe of `â` with these matrices (`conjHatAct`), the first loop on `V`, the second on `Vᵛ`.
The action at the conjugate inclusion is the entrywise conjugate of the action of the pairs of `J`
(`conjHatAct_map_star`).

Paper: Lemma 15.68; Lemma 15.66; Lemma 15.61.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The conjugate chart of a coordinate of `C`** (Lemma 15.61, `χ̄`): the entrywise conjugate of `ŵ`. -/
def conjLoopHat (w : stringWire d (loopWord true)) : Matrix (Fin q) (Fin q) ℂ :=
  (loopHat d true w).map star

/-- **The action of a vector of `J̄` on `V Vᵛ`** (Lemma 15.68 for `J′`): each coordinate `w₁ ⊗ w₂` acts by the
conjugate chart, the first loop on `V` and the second on `Vᵛ`. -/
def conjHatAct (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (x : Xo) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => ∑ z, ι z x * conjLoopHat d (pairSplit d true z).1 i.1 o.1 *
    conjLoopHat d (pairSplit d true z).2 o.2 i.2

/-- **The action of `J̄` is the sum of the actions of the coordinates**:
`conjHatAct ι x = Σ_t ι(t, x) y̌(t₁)ᵀ ⊗ y̌(t₂)`. -/
theorem conjHatAct_eq_coord_sum (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (x : Xo) :
    conjHatAct d ι x =
      ∑ t, ι t x • ((conjLoopHat d (pairSplit d true t).1)ᵀ ⊗ₖ conjLoopHat d (pairSplit d true t).2) := by
  ext o i
  rw [conjHatAct, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul, mul_assoc]

/-- **The action of `J̄` at the conjugate inclusion is the conjugate of the action of `J`**:
`conjHatAct (ι̅) = conj (â)`. -/
theorem conjHatAct_map_star (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (x : Xo) :
    conjHatAct d (ι.map star) x = (pairHatAct d true ι x).map star := by
  ext o i
  simp only [conjHatAct, pairHatAct, conjLoopHat, Matrix.of_apply, Matrix.map_apply, star_sum, star_mul']


/-- **The Gram of the action of `J̄`** (Lemma 15.68 for `J′`): at the conjugate inclusion of `J`,
`Σ_x a′(x) a′(x)^* = c`, the conjugate of the Gram of the action of the pairs of `J`. -/
theorem conjHatAct_gram (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) {r : ℕ}
    (ι : Matrix (stringWire d (pairWord true)) (Fin r) ℂ) (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true)
    {c : ℝ} (hc : 0 < c) (hg : pairsMul₀ d true ι * (pairsMul₀ d true ι)ᴴ = (c : ℂ) • 1) :
    ∑ x, conjHatAct d (ι.map star) x * (conjHatAct d (ι.map star) x)ᴴ = (c : ℂ) • 1 := by
  have h := congrArg (fun A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ => A.map star)
    (pairHatAct_gram d true F G ι hι hp hc hg)
  simp only [conjHatAct_map_star]
  ext i j
  have k := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at k ⊢
  rw [k]
  split_ifs <;> simp [Complex.conj_ofReal]

end Hat

end SymPlGH.Paper.Section15Steps
