module

public import SymPlGH.Paper.Section14StepsDisplacement
public import SymPlGH.Paper.Section14StepsBothLegs

/-!
# Decomposition from the right (Lemma 14.29)

For a displacement wire `𝕄 = W 𝒜` of a side (`DisplacementWire`), the passage of the own colour through `𝕄`
has the blocks `P_{zx}[𝕄]` (`StepsDisplacement.pass`); as a passage matrix it is `passM`. The colour applied to
both legs of a matrix `Z` on the colours (`T^𝕄`, Lemma 14.27) sends `Z ⊗ X` to
`∑_{x', z'} T_Z(x', z') X ⊗ e_{x'} e_{z'}^*`, with `T_Z = carry passM Z`.

* `fromRight_general` (**Lemma 14.29**, the general statement): if `T^𝕄(Z ⊗ X) = ∑_l X'_l ⊗ Z_l`, then
  `∑_l X'_l Z_l = Z X`; here `∑_{x', z'} (T_Z(x', z') X) e_{x'} e_{z'}^* = Z X`.
* `fromRight` (**Lemma 14.29**, (14.fromright)): `ϑ = ϑ' ∘ T_𝕄` on `𝒜 ⊗ 𝕄`, where `ϑ(e_g ⊗ X) = E_g X` is the
  decomposition, `ϑ'(X ⊗ e_g) = X E_g` the multiplication from the right, and `e_g = E_g / √d`: a label that has
  passed the wire and is multiplied from the right does what the label did from the left.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFromRight

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsBothLegs
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  (M : DisplacementWire A)

/-- **The passage of the own colour through the displacement wire**, as a matrix from `ℂ^n ⊗ 𝕄` to
`𝕄 ⊗ ℂ^n` in the basis `(X_g)`, with the blocks `P_{zx}[𝕄]`. -/
def passM : Matrix (Fin r × ι) (ι × Fin r) ℂ := fun p q => pass M p.2 q.1 p.1 q.2

theorem passageBlock_passM (z x : ι) : passageBlock (passM M) z x = pass M z x := rfl

theorem elt_apply (c : Fin r → ℂ) (u v : ι) : elt M c u v = ∑ g, c g * basis M g u v := by
  simp [elt, Matrix.sum_apply]

/-- **Lemma 14.29 (decomposition from the right), the general statement**: for a matrix `Z` on the colours
and `X ∈ 𝕄`, `∑_{x', z'} (T_Z(x', z') X) e_{x'} e_{z'}^* = Z X`. -/
theorem fromRight_general (Z : Matrix ι ι ℂ) (c : Fin r → ℂ) :
    ∑ x', ∑ z', elt M (carry (passM M) Z x' z' *ᵥ c) * Matrix.single x' z' (1 : ℂ) = Z * elt M c := by
  ext u w
  have single_col : ∀ x', (∑ z', elt M (carry (passM M) Z x' z' *ᵥ c) * Matrix.single x' z' (1 : ℂ)) u w =
      elt M (carry (passM M) Z x' w *ᵥ c) u x' := fun x' => by
    rw [Matrix.sum_apply, Finset.sum_eq_single w]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x']
      · simp [Matrix.single_apply]
      · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
      · simp
    · intro z' _ hz
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ => by simp [Matrix.single_apply, hz]
    · simp
  rw [Matrix.sum_apply]
  simp only [single_col]
  have expand : ∀ x', elt M (carry (passM M) Z x' w *ᵥ c) u x' =
      ∑ z, Z u z * elt M (pass M w z *ᵥ c) u x' := fun x' => by
    have lin : ∀ x z, elt M ((pass M x' x * pass M w z) *ᵥ c) u x' =
        if u = x then elt M (pass M w z *ᵥ c) x x' else 0 := fun x z => by
      rw [← mulVec_mulVec, pass_apply_col]
    have hv : carry (passM M) Z x' w *ᵥ c =
        fun g => ∑ x, ∑ z, Z x z * ((pass M x' x * pass M w z) *ᵥ c) g := by
      funext g
      simp only [carry, passageBlock_passM, Matrix.sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hv, elt_apply]
    calc ∑ g, (∑ x, ∑ z, Z x z * ((pass M x' x * pass M w z) *ᵥ c) g) * basis M g u x'
        = ∑ x, ∑ z, Z x z * ∑ g, ((pass M x' x * pass M w z) *ᵥ c) g * basis M g u x' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x, ∑ z, Z x z * elt M ((pass M x' x * pass M w z) *ᵥ c) u x' := by simp only [elt_apply]
      _ = ∑ z, Z u z * elt M (pass M w z *ᵥ c) u x' := by
          simp only [lin, mul_ite, mul_zero]
          rw [Finset.sum_eq_single u (fun x _ hx => Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx])
            (by simp)]
          simp
  simp only [expand]
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h := congrFun (pass_mulVec_one M w z c) u
  simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h
  exact h

/-- **Lemma 14.29 (decomposition from the right), (14.fromright)**: with `e_g = E_g / √d`, the decomposition
`ϑ(e_g ⊗ X) = E_g X` is `ϑ' ∘ T_𝕄`, where `ϑ'(X' ⊗ e_{g'}) = X' E_{g'}`: if `T^𝕄(e_g ⊗ X)` is
`∑_{x', z'} X'_{x'z'} ⊗ e_{x'} e_{z'}^*`, then `√d ∑_{x', z'} X'_{x'z'} e_{x'} e_{z'}^* = E_g X`. -/
theorem fromRight (g : Fin r) (c : Fin r → ℂ) :
    sqd d • ∑ x', ∑ z', elt M (carry (passM M) ((sqd d)⁻¹ • A.E g) x' z' *ᵥ c) * Matrix.single x' z' (1 : ℂ) =
      A.E g * elt M c := by
  rw [fromRight_general, Matrix.smul_mul, smul_smul]
  by_cases hd : sqd d = 0
  · -- `d = 0`: there are no colours
    have : d = 0 := by
      have h := sqd_sq (d := d)
      rw [hd, zero_mul] at h
      exact_mod_cast h.symm
    subst this
    have : IsEmpty ι := ⟨fun x => (A.part x).elim0⟩
    exact Subsingleton.elim _ _
  · rw [mul_inv_cancel₀ hd, one_smul]

end SymPlGH.Paper.StepsFromRight
