module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidSlices

/-!
# The slices of an action of coordinates multiply when the action carries the product (Lemma 15.17)

Lemma 15.17 (the product of `J`: the first pair passes the third letter, then the products on
the nested word).

For an action `A_w` of the coordinates `w` of an opened word in the middle of a pair, the inclusion `i` of a code, its
passage `p` through the first letter and its passage `q` through the coordinates crossed by its half-passage, the
action **carries the product** (`hAM`) when the double action of two vectors of the code, the first passed through
the coordinates of the second by `q`, is the action of their product:
`Σ_(y, v, w, w₁) i(v, y) i(w, y₂) q(w₁, y | y₁, w) A_v A_(w₁) = Σ_(w') (Σ_g m(g | y₁, y₂) i(w', g)) A_(w')`.
With the half square and the multiplicativity of `p`, the slices `Θ_h` then multiply by `m`
(`coordMidSlice_mul_of_act`). A representation `mA` of the coordinates carried to `m` through `q` gives `hAM`
(`coordMidAct_of_rep`). When the action depends on its pin only through the collapse `C_t` to one pin
(`A_(t, a, b) = Σ_a' C_t(a', a) R_(a') ⊗ L_b`), the legs `R`, `L` represent products `μ₁`, `μ₂` and the product
collapsed to that pin is the nested product of the collapsed factors, the action carries the product
(`coordMidAct_of_pinForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {H W Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The slices of an action of coordinates multiply by the product of the code when the action carries the product
(2)** (Lemma 15.17). -/
theorem coordMidSlice_mul_of_act (p : Matrix (Y₁ × H) (H × Y₁) ℂ) (i : Matrix W H ℂ)
    (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (q : Matrix (W × H) (H × W) ℂ) (m : Matrix H (H × H) ℂ)
    (hAM : ∀ y₁ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w')
    (hpM : ∀ y h h', ∑ g, m g (h, h') • passageBlock p y g =
      ∑ y₁, ∑ y₂, m y (y₁, y₂) • (passageBlock p y₁ h * passageBlock p y₂ h'))
    (hsq : ∀ y h w, (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * A w =
      ∑ y₂, ∑ w₁, q (w₁, y) (y₂, w) • (A w₁ * (passageBlock p y₂ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))))
    (h h' : H) :
    coordMidSlice p i A h * coordMidSlice p i A h' = ∑ g, m g (h, h') • coordMidSlice p i A g := by
  set Ψ : H → H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
    fun y₁ y₂ => (passageBlock p y₁ h * passageBlock p y₂ h') ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) with hΨ
  have hB : ∀ y₁ y₂, (passageBlock p y₁ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (passageBlock p y₂ h' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      Ψ y₁ y₂ := fun y₁ y₂ => by
    rw [hΨ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have key : ∀ v y w y', A v * (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
      (A w * (passageBlock p y' h' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      ∑ y₂, ∑ w₁, q (w₁, y) (y₂, w) • (A v * A w₁ * Ψ y₂ y') := by
    intro v y w y'
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock p y h ⊗ₖ _), hsq]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hB]
  have hL : coordMidSlice p i A h * coordMidSlice p i A h' =
      ∑ y', ∑ w, ∑ y, ∑ v, ∑ y₂, ∑ w₁, (i v y * i w y' * q (w₁, y) (y₂, w)) • (A v * A w₁ * Ψ y₂ y') := by
    rw [coordMidSlice_eq, coordMidSlice_eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, key, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
    congr 1
    ring
  have hR : ∑ g, m g (h, h') • coordMidSlice p i A g =
      ∑ w', ∑ y₁, ∑ y₂, (∑ y, m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) := by
    have e1 : ∀ w' y, ∑ g, m g (h, h') • (i w' y • (A w' * (passageBlock p y g ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) =
        ∑ y₁, ∑ y₂, (m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) := by
      intro w' y
      have e : ∑ g, m g (h, h') • (i w' y • (A w' * (passageBlock p y g ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) =
          i w' y • (A w' * ((∑ g, m g (h, h') • passageBlock p y g) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
        simp only [sum_kronecker_coordMid, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum,
          smul_smul]
        exact Finset.sum_congr rfl fun g _ => by rw [mul_comm]
      rw [e, hpM]
      simp only [sum_kronecker_coordMid, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum,
        smul_smul, hΨ]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    simp only [coordMidSlice_eq, Finset.smul_sum]
    rw [Finset.sum_comm]
    calc ∑ y, ∑ g, ∑ w', m g (h, h') • (i w' y • (A w' * (passageBlock p y g ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))))
        = ∑ y, ∑ w', ∑ y₁, ∑ y₂, (m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w' _ => e1 w' y
      _ = ∑ w', ∑ y₁, ∑ y₂, ∑ y, (m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl
          fun y₂ _ => (Finset.sum_smul ..).symm
  have hR' : ∑ w', ∑ y₁, ∑ y₂, (∑ y, m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) =
      ∑ y₁, ∑ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁ * Ψ y₁ y₂) := by
    have e2 : ∀ y₁ y₂, ∑ w', (∑ y, m y (y₁, y₂) * i w' y) • (A w' * Ψ y₁ y₂) =
        ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁ * Ψ y₁ y₂) := by
      intro y₁ y₂
      have e := congrArg (fun M => M * Ψ y₁ y₂) (hAM y₁ y₂)
      simp only [Finset.sum_mul, Matrix.smul_mul] at e
      exact e.symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y₂ _ => e2 y₁ y₂
  rw [hL, hR, hR']
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun t => (t.2.2.2.2.1, t.1, t.2.2.1, t.2.2.2.1, t.2.1, t.2.2.2.2.2)
      invFun := fun t => (t.2.1, t.2.2.2.2.1, t.2.2.1, t.2.2.2.1, t.1, t.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun t => rfl

/-- The Kronecker product distributes over a finite sum in the second factor. -/
theorem kronecker_sum_coordMid {ι : Type} (s : Finset ι) {a b c e : Type} (N : Matrix a b ℂ)
    (M : ι → Matrix c e ℂ) : N ⊗ₖ (∑ i ∈ s, M i) = ∑ i ∈ s, N ⊗ₖ M i := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

end SymPlGH.Evaluation.Odd.Codes
