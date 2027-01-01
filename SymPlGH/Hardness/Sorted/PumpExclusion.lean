module

public import SymPlGH.Hardness.Sorted.PumpLines
public import SymPlGH.Hardness.Sorted.PumpCube

/-!
# Corollary 29.8 and Lemma 29.9 at the weighted cube

Lemma 29.9, at the fixed pump of Section 28,
`R = κ • (I_k ⊗ D ⊗ J_a)` (`Channel.cubeR`). The compression at the fixed
block `l` sums both `u` labels in that block (`blockComp`, as in Theorem 29.2); it sends `R` to `κ a² D`
(`blockComp_cubeR`). If every actual
table compresses onto the lines of Corollary 29.8 and Lemma 29.9 and `R` lies in the polynomial
closure of the actual tables, this is impossible
(`not_cube_of_onPumpLines`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted

open Channel

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The compression at the block `l`**: both `u` labels summed. -/
def blockComp (lab : ι ≃ Lab k e × Fin a) (l : Fin k) :
    (ι × ι → ℂ) →ₗ[ℂ] ((Fin e → Bool) × (Fin e → Bool) → ℂ) where
  toFun G p := ∑ u, ∑ u', G (lab.symm ((l, p.1), u), lab.symm ((l, p.2), u'))
  map_add' G G' := by
    funext p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  map_smul' c G := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- The block compression of a scaled weighted cube matrix is the scaled frame table. -/
theorem blockComp_cubeR (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (l : Fin k) (κ : ℂ)
    (x y : Fin e → Bool) :
    blockComp lab l (fun p => κ * cubeR lab ρ p.1 p.2) (x, y) =
      (κ * (a : ℂ) ^ 2) * (frameTable ρ x y : ℂ) := by
  simp only [blockComp, LinearMap.coe_mk, AddHom.coe_mk, cubeR, Matrix.of_apply,
    Equiv.apply_symm_apply, cubeT, ↓reduceIte]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **(Lemma 29.9), the contradiction at the weighted cube.** -/
theorem not_cube_of_onPumpLines (lab : ι ≃ Lab k e × Fin a) (l : Fin k) (he : 0 < e)
    (ha : 0 < a) {ρ : Fin e → ℝ} (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1) {A : Set (ι × ι → ℂ)}
    (hA : ∀ G ∈ A, OnPumpLines (blockComp lab l G)) {κ : ℂ} (hκ : κ ≠ 0)
    (hR : (fun p : ι × ι => κ * cubeR lab ρ p.1 p.2) ∈ SymPlGH.polynomialClosure A) : False :=
  not_frame_of_onPumpLines (blockComp lab l) hA hR ⟨0, he⟩ hρ
    (mul_ne_zero hκ (pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne'))) (blockComp_cubeR lab ρ l κ)

end SymPlGH.Hardness.Sorted
