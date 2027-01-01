module

public import SymPlGH.Paper.Section15BundlesLabelsActPairMul

/-!
# Lemma 15.68 for `J′ = J̄`: the action through the conjugate chart is multiplicative for `m̄₀`

For the mirror `J′ = J̄`, an element `y` of `𝖢 = F_R F_L` acts through the conjugate chart `f^{-1/2} χ̄(y)`, and the
product of `J′` is the conjugate `m̄₀` of the product of `J`. The action of a vector of `J′` at the junction of the
doubled wire is the entrywise conjugate of the action `â` of `J`, and its product clause is the entrywise conjugate
of that of `J` (`pairHatAct_pairsMul₀`): the actions of the coordinates stay on the right of the action of the
pairs, the form of the product clause of `act_mul_of_reads`.

* `matMap_star_sum`, `matMap_star_smul`, `matMap_star_mul`, `matMap_star_kronecker`: entrywise conjugation of matrices;
* `pairHatAct_pairsMul₀_conj`: `Σ_x m̄₀(x; k, x') ā(x) = Σ_{x, z, w'} c̄ · ā(x) (w̄'ᵀ ⊗ w̄₂(z))`, `ā = â̄`.

Paper: Lemma 15.68; Lemma 15.61; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Conj

variable {l m n p ι : Type} [Fintype ι]

/-- The entrywise conjugate of a finite sum of matrices is the sum of the conjugates. -/
theorem matMap_star_sum (A : ι → Matrix m n ℂ) : (∑ i, A i).map star = ∑ i, (A i).map star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, star_sum]

/-- The entrywise conjugate of a multiple of a matrix. -/
theorem matMap_star_smul (c : ℂ) (A : Matrix m n ℂ) : (c • A).map star = star c • A.map star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

/-- The entrywise conjugate of a product of matrices is the product of the conjugates. -/
theorem matMap_star_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

/-- The entrywise conjugate of a Kronecker product is the Kronecker product of the conjugates. -/
theorem matMap_star_kronecker (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, star_mul']

end Conj

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The action of `J′ = J̄` carries the product `m̄₀` of `J′` to the product of the actions** (Lemma 15.68 for
`J′`, the entrywise conjugate of `pairHatAct_pairsMul₀`): for an isometry `ι` onto `J`, with `ā(x) = â(x)‾`,
`Σ_x m̄₀(x; k, x') ā(x) = Σ_{x, z, w'} c̄ · ā(x) (w̄'ᵀ ⊗ w̄₂(z))`, where
`c = ι(z, x') ((1 ⊗ ι^*) c_{𝖢𝖢,𝖢} (ι ⊗ 1))((w', x), (k, z₁))` and `w̄` is the entrywise conjugate of `ŵ`: the
actions of the coordinates multiply the action of the pairs from the right. -/
theorem pairHatAct_pairsMul₀_conj (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true)
    (k x' : Xo) :
    ∑ x, (pairsMul₀ d true ι).map star x (k, x') • (pairHatAct d true ι x).map star =
      ∑ x, ∑ z, ∑ w', star (ι z x' * (((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ
          ιᴴ) * stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
          (w', x) (k, (pairSplit d true z).1)) •
        ((pairHatAct d true ι x).map star *
          (((loopHat d true w').map star)ᵀ ⊗ₖ (loopHat d true (pairSplit d true z).2).map star)) := by
  have h := congrArg (fun A => A.map star) (pairHatAct_pairsMul₀ d F G true hι hp k x')
  simp only [matMap_star_sum, matMap_star_smul, matMap_star_mul, matMap_star_kronecker, Matrix.transpose_map] at h
  simp only [Matrix.map_apply]
  exact h

end Hat

end SymPlGH.Paper.Section15Steps
