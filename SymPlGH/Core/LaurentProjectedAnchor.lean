module

public import SymPlGH.Core.LaurentCompressionScalarGram
public import SymPlGH.Core.GramComponentIntertwining

/-!
# Extending a top-space anchor across a Laurent family

The two top projectors intertwine the interaction on an exact
coordinate box. The equality holds everywhere on the torus, and
scalar Gram makes the projected interaction proportional to one
reference matrix. A nonzero projection of the original block then
has the same entry support as the reference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Matrix

variable {τ : Type*} [Fintype τ] {m n r : ℕ}

omit [Fintype τ] in
private theorem map_constMatrix_eval {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (z : τ → ℂ) :
    (M.map (C : ℂ →+* MvPolynomial τ ℂ)).map (eval z) = M := by
  funext i j
  exact eval_C (M i j)

private theorem finiteLaurent_intertwines_of_box
    (phase : Fin m → Fin n → ℂ) (exponent : Fin m → Fin n → τ → ℤ)
    (L : Matrix (Fin m) (Fin m) ℂ) (R : Matrix (Fin n) (Fin n) ℂ)
    (real imag : τ → Set ℝ) (realInfinite : ∀ t, (real t).Infinite)
    (imagInfinite : ∀ t, (imag t).Infinite) (realNonzero : ∀ t, 0 ∉ real t) :
    let D (z : τ → ℂ) := Matrix.of (finiteLaurentRowTable phase exponent z)
    (∀ u v : τ → ℝ, (∀ t, u t ∈ real t) → (∀ t, v t ∈ imag t) →
      let z (t : τ) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      L * D z = D z * R) →
    ∀ z : τ → ℂ, (∀ t, z t ≠ 0) → L * D z = D z * R := by
  intro D equality
  let A := Matrix.of (finiteLaurentClearedPolynomial phase exponent)
  let P := L.map (C : ℂ →+* MvPolynomial τ ℂ) * A
  let Q := A * R.map (C : ℂ →+* MvPolynomial τ ℂ)
  have evalP (z : τ → ℂ) (live : ∀ t, z t ≠ 0) :
      P.map (eval z) = finiteLaurentClearingScalar exponent z • (L * D z) := by
    unfold P
    rw [Matrix.map_mul, map_constMatrix_eval, finiteLaurentClearedMatrix_eval _ _ _ live, Matrix.mul_smul]
  have evalQ (z : τ → ℂ) (live : ∀ t, z t ≠ 0) :
      Q.map (eval z) = finiteLaurentClearingScalar exponent z • (D z * R) := by
    unfold Q
    rw [Matrix.map_mul, map_constMatrix_eval, finiteLaurentClearedMatrix_eval _ _ _ live, Matrix.smul_mul]
  have identity : P = Q := by
    funext i j
    apply rename_injective (Sum.inl : τ → τ ⊕ τ) Sum.inl_injective
    apply mvPolynomial_eq_of_eval_conjugate_box _ _ real imag realInfinite imagInfinite
    intro u v hu hv
    let z (t : τ) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
    have live (t : τ) : z t ≠ 0 := by
      intro zero
      have re : (z t).re = u t := by simp [z, Complex.mul_re]
      exact realNonzero t (by simpa only [← re, zero, Complex.zero_re] using hu t)
    have both := (evalP z live).trans <|
      (congrArg (finiteLaurentClearingScalar exponent z • ·) (equality u v hu hv)).trans
        (evalQ z live).symm
    change eval (Sum.elim z (star ∘ z)) (rename Sum.inl (P i j)) =
      eval (Sum.elim z (star ∘ z)) (rename Sum.inl (Q i j))
    rw [eval_rename, eval_rename]
    exact congrArg (fun M : Matrix (Fin m) (Fin n) ℂ => M i j) both
  intro z live
  have scaled := (evalP z live).symm.trans ((congrArg (Matrix.map · (eval z)) identity).trans (evalQ z live))
  exact smul_right_injective (M := Matrix (Fin m) (Fin n) ℂ)
    (finiteLaurentClearingScalar_ne_zero exponent z live) scaled

/-- Extend the projection identity and anchor a Laurent family's
nonzero projective values at the original table. -/
theorem finiteLaurent_projectedAnchor_of_box
    (phase : Fin m → Fin n → ℂ) (exponent : Fin m → Fin n → τ → ℤ)
    (V : Matrix (Fin m) (Fin r) ℂ) (W : Matrix (Fin n) (Fin r) ℂ)
    (a : Fin r) (isoV : Vᴴ * V = 1) (isoW : Wᴴ * W = 1)
    (real imag : τ → Set ℝ) (realInfinite : ∀ t, (real t).Infinite)
    (imagInfinite : ∀ t, (imag t).Infinite) (realNonzero : ∀ t, 0 ∉ real t) :
    let D (z : τ → ℂ) := Matrix.of (finiteLaurentRowTable phase exponent z)
    let P := V * Vᴴ
    let Q := W * Wᴴ
    (∀ u v : τ → ℝ, (∀ t, u t ∈ real t) → (∀ t, v t ∈ imag t) →
      let z (t : τ) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      P * D z = D z * Q ∧ ∃ top : ℂ, top ≠ 0 ∧ (D z * (D z)ᴴ) * V = top • V) →
    ∀ z₀ : τ → ℂ, (∀ t, z₀ t ≠ 0) → IsUnit (Vᴴ * D z₀ * W) →
      (∀ i j, (P * D z₀) i j ≠ 0) → P * D 1 ≠ 0 →
      (∀ i j, (P * D 1) i j ≠ 0) ∧
      ∀ z : τ → ℂ, (∀ t, z t ≠ 0) →
        P * D z = D z * Q ∧ ∃ c : ℂ, P * D z = c • (P * D 1) := by
  intro D P Q box z₀ live₀ unit₀ free₀ baseNonzero
  have link (z : τ → ℂ) (live : ∀ t, z t ≠ 0) : P * D z = D z * Q :=
    finiteLaurent_intertwines_of_box phase exponent P Q real imag
      realInfinite imagInfinite realNonzero (fun u v hu hv => (box u v hu hv).1) z live
  have reconstruct (z : τ → ℂ) (live : ∀ t, z t ≠ 0) :
      P * D z = V * (Vᴴ * D z * W) * Wᴴ := by
    have fixed : (P * D z) * Q = P * D z := by
      rw [link z live]
      change (D z * (W * Wᴴ)) * (W * Wᴴ) = D z * (W * Wᴴ)
      rw [Matrix.mul_assoc (D z), show (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ from by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, isoW, Matrix.one_mul]]
    rw [← fixed]
    change (V * Vᴴ * D z) * (W * Wᴴ) = V * (Vᴴ * D z * W) * Wᴴ
    simp only [Matrix.mul_assoc]
  have smallGram (u v : τ → ℝ) (hu : ∀ t, u t ∈ real t) (hv : ∀ t, v t ∈ imag t) :
      let z (t : τ) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      let A := Vᴴ * D z * W
      ∃ c : ℂ, A * Aᴴ = c • 1 := by
    obtain ⟨same, top, _, eigen⟩ := box u v hu hv
    exact ⟨top, Core.compressedGram_of_intertwining V W _ top isoV same eigen⟩
  have projective (z : τ → ℂ) (live : ∀ t, z t ≠ 0) :
      ∃ c : ℂ, P * D z = c • (P * D z₀) := by
    obtain ⟨c, read⟩ := finiteLaurentCompression_smul_of_scalarGram_box_core phase exponent
      Vᴴ W a real imag realInfinite imagInfinite realNonzero smallGram z₀ live₀ unit₀ z live
    change Vᴴ * D z * W = c • (Vᴴ * D z₀ * W) at read
    refine ⟨c, ?_⟩
    rw [reconstruct z live, reconstruct z₀ live₀, read, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨c, base⟩ := projective 1 (fun _ => one_ne_zero)
  have cLive : c ≠ 0 := by
    intro zero
    exact baseNonzero (by rw [base, zero, zero_smul])
  refine ⟨fun i j => ?_, fun z live => ⟨link z live, ?_⟩⟩
  · rw [base, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero cLive (free₀ i j)
  · obtain ⟨b, read⟩ := projective z live
    refine ⟨b / c, ?_⟩
    rw [read, base, smul_smul, div_mul_cancel₀ _ cLive]

end SymPlGH
