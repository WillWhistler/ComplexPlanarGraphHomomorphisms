module

public import SymPlGH.Evaluation.Ordinary.OddSplitCentral
public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint
/-!
# The odd extras pass the total-grade-zero words, and the odd strand embeds in the pair

Lemma 17.16 (a larger category containing `𝒟`, with the central functor from the zero-grade part
`ℰ` and all objects embedded in finite sums of words in `V`; the map `J_f`) and Lemma 17.7.

* `oddExtras_centralPasses`: for every odd extra `g : X → Y` of the first opening of an ordinary
  sheet and every word `W` of strands, the total-grade-zero projector `E` of `W` satisfies
  `c_(W, Y) (E ⊗ g) = (g ⊗ 1) c_(W, X) (E ⊗ 1)`. This is the naturality of the half-braiding of
  the zero-grade words through the extras.
* `splitTilde_gram`, `leftActDualTilde_cogram`: the range projections of the presentations `j` of
  `X` and `jᵛ` of `Xᵛ` on the pair are `split* split` and `λ λ*` of the extras, so with the extras
  the odd strand and its dual are ranges of generated projections on the pair word, presented by
  the isometries `j` and `jᵛ` (`oddIso_isometry`, `oddDualIso_isometry`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Ranges

variable {n : ℕ} (D : TriangleData n) {φ : Fin n → ℂ}

/-- The class copy is an isometry. -/
theorem classCopy_isometry : (classCopy (n := n))ᴴ * classCopy (n := n) = 1 := by
  ext C C'
  simp only [classCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite_odd, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : C = C' <;> simp [h, eq_comm]

/-- The class left action is a coisometry. -/
theorem classLeftAct_coisometry : classLeftAct (n := n) * (classLeftAct (n := n))ᴴ = 1 := by
  ext C C'
  simp only [classLeftAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite_odd, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h : C = C' <;> simp [h, eq_comm]

/-- **The range of `j` is `split* split`**: the split tilde is a partial isometry with initial
projection `j j*`. -/
theorem splitTilde_gram (hφ : ∑ b, star (φ b) * φ b = 1) :
    (splitTilde D φ)ᴴ * splitTilde D φ = oddIso D φ * (oddIso D φ)ᴴ := by
  have hj := oddIso_isometry D hφ
  simp only [splitTilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((oddIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), ← mul_kronecker_mul, hj,
    Matrix.mul_one, one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc (classCopy (n := n))ᴴ,
    classCopy_isometry, Matrix.one_mul]

/-- **The range of `jᵛ` is `λ λ*`** for the left action tilde on `Xᵛ`. -/
theorem leftActDualTilde_cogram (hφ : ∑ b, star (φ b) * φ b = 1) :
    leftActDualTilde D φ * (leftActDualTilde D φ)ᴴ = oddDualIso D φ * (oddDualIso D φ)ᴴ := by
  have hj := oddDualIso_isometry D hφ
  simp only [leftActDualTilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (oddDualIso D φ)ᴴ),
    ← mul_kronecker_mul, hj, Matrix.mul_one, one_kronecker_one, Matrix.one_mul,
    ← Matrix.mul_assoc (classLeftAct (n := n)), classLeftAct_coisometry, Matrix.one_mul]

end Ranges

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **hZ for every odd extra** (Lemmas 17.7 and 17.16): on the first opening
of an ordinary sheet, with the abelian law of the atoms given by their fusion input, the
total-grade-zero projector of every word of strands passes every odd extra centrally. -/
theorem oddExtras_centralPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput) {r₀ : ℕ}
    (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (W : Word Unit) {X Y : Word Unit} (g : OddExtra L X Y) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    CentralPasses (D := triangleDataOfLift L hdiag) (PK := codePK (codeAtomsOf (liftCodeModel L frt)))
      W (gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (codeAtomsOf (liftCodeModel L frt)) W 0) (oddExtraMat L hdiag frt r₀ c₀ g) := by
  let _ := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
  cases g with
  | field r hr hrh hW => exact fieldState_centralPasses L hdiag scale frt h hr hrh hW W
  | split => exact splitTilde_centralPasses L hdiag scale frt h hr₀ hrh₀ hc₀ hW₀ W
  | leftAct => exact leftActDualTilde_centralPasses L hdiag scale frt h hr₀ hrh₀ hc₀ hW₀ W

end SymPlGH.Evaluation.Ordinary
