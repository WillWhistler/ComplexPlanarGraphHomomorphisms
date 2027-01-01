module

public import PlanarHom.BooleanPDNormalization
public import PlanarHom.PositiveDefiniteDichotomyAssembly

/-!
# Balanced positive Boolean tensors

Equal diagonals in each positive-definite Boolean factor put the
tensor into the standard Ising form. The overall scalar absorbs the
positive diagonal of every factor, including the empty product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean
open PlanarHom.CubeTensorExponential
open PlanarHom.BooleanPDNormalization

/-- A positive-definite Boolean matrix with equal diagonals is a
positive scalar times the usual one-parameter Ising matrix. -/
theorem balancedFactor_eq_scaled_W
    (A : Matrix Bool Bool ℝ) (hpd : A.PosDef)
    (hpos : ∀ i j, 0 < A i j)
    (hbal : A false false = A true true) :
    0 < A false false ∧
    0 < A false true / A false false ∧
    A false true / A false false < 1 ∧
    A = A false false • W (A false true / A false false) := by
  have ha := hpos false false
  have hb := hpos false true
  have hsym : A true false = A false true := by
    simpa only [star_trivial] using hpd.1.apply false true
  have hdet := offDiagonal_sq_lt_diagonal_product A hpd
  rw [← hbal] at hdet
  have hlt : A false true < A false false := by nlinarith
  refine ⟨ha, div_pos hb ha, (div_lt_one ha).mpr hlt, ?_⟩
  have hne : A true true ≠ 0 := ne_of_gt (hpos true true)
  ext i j
  cases i <;> cases j <;>
    simp [W, hbal, hsym, smul_eq_mul] <;> field_simp [hne]

/-- A balanced positive-definite tensor has the usual positive
Ising-parameter form, with every parameter strictly below one. -/
theorem balancedTensor_positiveDefiniteTensorForm
    {q d : ℕ} (N : Matrix (Fin q) (Fin q) ℝ)
    (e : Fin q ≃ Cube d)
    (γ : ℝ) (hγ : 0 < γ)
    (F : Fin d → Matrix Bool Bool ℝ)
    (hpd : ∀ r, (F r).PosDef)
    (hpos : ∀ r i j, 0 < F r i j)
    (hbal : ∀ r, F r false false = F r true true)
    (hsource : Matrix.reindex e e N = γ • tensor F) :
    PlanarHom.AlgebraicProductInterpolation.RealLanguage.PositiveDefiniteTensorForm N := by
  let scale (r : Fin d) := F r false false
  let ρ (r : Fin d) := F r false true / scale r
  have hf (r : Fin d) := balancedFactor_eq_scaled_W
    (F r) (hpd r) (hpos r) (hbal r)
  have hρ : ∀ r, 0 < ρ r ∧ ρ r < 1 :=
    fun r => ⟨(hf r).2.1, (hf r).2.2.1⟩
  have hfactor (r : Fin d) : F r = scale r • W (ρ r) :=
    (hf r).2.2.2
  refine ⟨d, e, γ * ∏ r, scale r, ρ,
    mul_pos hγ (Finset.prod_pos (fun r _ => (hf r).1)), hρ, ?_⟩
  rw [hsource]
  ext x y
  change γ * (∏ r, F r (x r) (y r)) =
    (γ * ∏ r, scale r) * ∏ r, W (ρ r) (x r) (y r)
  have he : (∏ r, F r (x r) (y r)) =
      (∏ r, scale r) * ∏ r, W (ρ r) (x r) (y r) := by
    simp_rw [hfactor]
    change (∏ r, scale r * W (ρ r) (x r) (y r)) =
      (∏ r, scale r) * ∏ r, W (ρ r) (x r) (y r)
    exact Finset.prod_mul_distrib
  rw [he]
  ring

end SymPlGH.GHStatement
