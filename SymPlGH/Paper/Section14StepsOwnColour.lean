module

public import SymPlGH.Paper.Section14StepsFromRight
public import SymPlGH.Paper.Section14StepsDisplacementRuns
public import SymPlGH.Core.MixedProbeCopyNaturality

/-!
# The passage of the own colour through a displacement wire (Section 14.6, Step 4)

The passage of the colour of the side through a displacement wire `𝕄 = W 𝒜` has the entries
`(P_{zx}[𝕄])_{gg'} = n conj(X_g(x, z)) X_{g'}(x, z)` (`StepsFromRight.passM`). Each entry is zero or a projection
of rank one, and the entries have the sum `I` in every row and column (`passM_blocks`): the passage is a magic
array of orthogonal projections, as a passage of a colour must be (Lemma 13.4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOwnColour

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFromRight
  SymPlGH.Paper.StepsDisplacementRuns
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  (M : DisplacementWire A)

local notation "nn" => (Fintype.card ι : ℂ)

theorem pass_herm (z x : ι) : (StepsDisplacement.pass M z x).IsHermitian := by
  ext g g'
  simp only [conjTranspose_apply, StepsDisplacement.pass, Matrix.of_apply, star_mul', Complex.star_def,
    Complex.conj_conj, Complex.conj_natCast]
  ring

theorem pass_idem (z x : ι) :
    StepsDisplacement.pass M z x * StepsDisplacement.pass M z x = StepsDisplacement.pass M z x := by
  ext g g'
  have hs := basis_inner_col M x z x
  simp only [and_true] at hs
  by_cases hp : A.part x = M.τ (A.part z)
  · rw [if_pos hp] at hs
    have hn : nn ≠ 0 := SymPlGH.Paper.StepsRuns.card_ne_zero_of_had (ι := ι) x
    rw [Matrix.mul_apply]
    simp only [StepsDisplacement.pass, Matrix.of_apply]
    calc ∑ h, nn * conj (basis M g x z) * basis M h x z * (nn * conj (basis M h x z) * basis M g' x z)
        = nn * nn * conj (basis M g x z) * basis M g' x z * ∑ h, conj (basis M h x z) * basis M h x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hs]; field_simp
  · have hv : ∀ h, basis M h x z = 0 := fun h => by
      rw [basis, Matrix.smul_apply, WE_vanish M h x z hp, smul_zero]
    simp [Matrix.mul_apply, StepsDisplacement.pass, hv]

theorem card_inv_mul (A : SideAlgebra ι r d) (x : ι) : nn * ((r : ℂ) * d)⁻¹ = 1 := by
  rw [card_eq A]
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hd : (d : ℂ) ≠ 0 := by
    have : 0 < d := Fin.pos (A.part x)
    exact_mod_cast this.ne'
  exact mul_inv_cancel₀ (mul_ne_zero hr hd)

/-- `∑_z conj X_g(x, z) X_{g'}(x, z) = [g = g'] (r d)⁻¹`. -/
theorem basis_row_inner (g g' : Fin r) (x : ι) :
    ∑ z, conj (basis M g x z) * basis M g' x z = if g = g' then ((r : ℂ) * d)⁻¹ else 0 := by
  have herm : ∀ h, (A.E h)ᴴ = A.E h := fun h => by
    ext a b; simp only [conjTranspose_apply]; exact E_conj h b a
  have e : (basis M g' * (basis M g)ᴴ) x x = ∑ z, conj (basis M g x z) * basis M g' x z := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [conjTranspose_apply, mul_comm]; rfl
  have prod : basis M g' * (basis M g)ᴴ = (d : ℂ)⁻¹ • (M.W * (A.E g' * A.E g) * M.Wᴴ) := by
    simp only [basis, conjTranspose_smul, conjTranspose_mul, herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀]
    rw [show star (sqd d) = sqd d from conj_sqd, ← mul_inv, sqd_sq]
    simp only [Matrix.mul_assoc]
  rw [← e, prod, A.orth]
  split_ifs with h1 h2 h2
  · subst h1
    rw [M.conjE, Matrix.smul_apply, E_diag, smul_eq_mul, mul_inv]; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **The passage of the own colour is a magic array of orthogonal projections.** -/
theorem passM_blocks : CheckerboardBlockProjections (passM M) := by
  have rowSum : ∀ z, ∑ x, passageBlock (passM M) z x = 1 := fun z => by
    ext g g'
    simp only [passageBlock_passM, Matrix.sum_apply, StepsDisplacement.pass, Matrix.of_apply, Matrix.one_apply]
    have := basis_col_inner M g g' z
    rw [show (∑ x, nn * conj (basis M g x z) * basis M g' x z) = nn * ∑ x, conj (basis M g x z) * basis M g' x z by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, this]
    split_ifs
    · exact card_inv_mul A z
    · simp
  have colSum : ∀ x, ∑ z, passageBlock (passM M) z x = 1 := fun x => by
    ext g g'
    simp only [passageBlock_passM, Matrix.sum_apply, StepsDisplacement.pass, Matrix.of_apply, Matrix.one_apply]
    have := basis_row_inner M g g' x
    rw [show (∑ z, nn * conj (basis M g x z) * basis M g' x z) = nn * ∑ z, conj (basis M g x z) * basis M g' x z by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, this]
    split_ifs
    · exact card_inv_mul A x
    · simp
  refine ⟨fun a x => pass_herm M a x, fun a x z => ?_, fun x a c => ?_, rowSum, colSum⟩
  · exact product_eq_of_projection_sum (fun x => passageBlock (passM M) a x) (fun x => pass_herm M a x)
      (fun x => pass_idem M a x) (rowSum a) x z
  · exact product_eq_of_projection_sum (fun a => passageBlock (passM M) a x) (fun a => pass_herm M a x)
      (fun a => pass_idem M a x) (colSum x) a c

end SymPlGH.Paper.StepsOwnColour
