module

public import SymPlGH.Paper.Section15Lemma1575KoszulGlue
public import SymPlGH.Paper.Section15PiecesChartSignedPQ

/-!
# Reading a signed letter with its unit multiplier

A chart of the standard algebra identifies the physical unit up to a
nonzero factor. Multiplying the reading by this factor restores the unit.
The remaining factor in multiplication acts trivially on the identity
matrix by idempotence, hence on every matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar
open scoped Matrix

variable {X XX : Type} [Fintype X] [DecidableEq X] [Fintype XX]
    {p q : ℕ} (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix X (Fin Sg.N) ℂ)

/-- After scaling by the unit multiplier, the reading is a unital multiplicative
bijection on the projected space. This also covers an empty matrix index type. -/
theorem chart_dual_letter_algebra {Q : Matrix X X ℂ} {m : Matrix X XX ℂ} {sp : XX ≃ X × X}
    {u : X → ℂ} {c : ℂ} (hJ1 : Jᴴ * J = 1) (hJ2 : J * Jᴴ = Q)
    (hc : c ≠ 0) (hu : J *ᵥ Sg.u = c • u) (hcol : mulBy m sp u u = u)
    (hmul : ∃ d : ℂ, d ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ,
      Sg.mul y y' = d • (Jᴴ *ᵥ mulBy m sp (J *ᵥ y) (J *ᵥ y'))) :
    let Ξ := c • (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ)
    Set.BijOn Ξ (LinearMap.range (Matrix.toLin' Q)) Set.univ ∧
      (∀ x ∈ LinearMap.range (Matrix.toLin' Q), ∀ y ∈ LinearMap.range (Matrix.toLin' Q),
        Ξ (mulBy m sp x y) = Ξ x * Ξ y) ∧
      Ξ u = 1 := by
  intro Ξ
  have hΞ (x) : Ξ x = c • Φ.Φ.symm (Jᴴ *ᵥ x) := rfl
  have hin (y) : J *ᵥ y ∈ LinearMap.range (Matrix.toLin' Q) := by
    refine ⟨J *ᵥ y, ?_⟩
    change Q *ᵥ (J *ᵥ y) = J *ᵥ y
    rw [← hJ2, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec y Jᴴ J, hJ1, Matrix.one_mulVec]
  have hproj (x) (hx : x ∈ LinearMap.range (Matrix.toLin' Q)) : J *ᵥ (Jᴴ *ᵥ x) = x := by
    obtain ⟨z, rfl⟩ := hx
    change J *ᵥ (Jᴴ *ᵥ (Q *ᵥ z)) = Q *ᵥ z
    rw [← hJ2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ J, hJ1, Matrix.one_mul]
  have hJu : c • (Jᴴ *ᵥ u) = Sg.u := by
    rw [← Matrix.mulVec_smul, ← hu, Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec]
  have hone : Ξ u = 1 := by
    rw [hΞ, ← map_smul, hJu, ← Φ.one, LinearEquiv.symm_apply_apply]
  refine ⟨?_, ?_, hone⟩
  · refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy hxy => ?_, fun X _ => ?_⟩
    · rw [hΞ, hΞ] at hxy
      have h := Φ.Φ.symm.injective (smul_right_injective _ hc hxy)
      rw [← hproj x hx, ← hproj y hy, h]
    · refine ⟨_, hin (Φ.Φ (c⁻¹ • X)), ?_⟩
      rw [hΞ, Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec, LinearEquiv.symm_apply_apply,
        smul_smul, mul_inv_cancel₀ hc, one_smul]
  · obtain ⟨d, _, hd⟩ := hmul
    have hprod (x) (hx : x ∈ LinearMap.range (Matrix.toLin' Q))
        (y) (hy : y ∈ LinearMap.range (Matrix.toLin' Q)) :
        Ξ x * Ξ y = (c * d) • Ξ (mulBy m sp x y) := by
      have h : Φ.Φ.symm (Jᴴ *ᵥ x) * Φ.Φ.symm (Jᴴ *ᵥ y) =
          d • Φ.Φ.symm (Jᴴ *ᵥ mulBy m sp x y) := by
        apply Φ.Φ.injective
        rw [← Φ.mul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hd, hproj x hx, hproj y hy]
      rw [hΞ, hΞ, hΞ, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, smul_smul,
        mul_right_comm c c d]
    have hmem : u ∈ LinearMap.range (Matrix.toLin' Q) := by
      have h := Submodule.smul_mem _ c⁻¹ (hin Sg.u)
      rwa [hu, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    have hid := hprod u hmem u hmem
    rw [hcol, hone, Matrix.one_mul] at hid
    intro x hx y hy
    rw [hprod x hx y hy]
    simpa only [Matrix.smul_mul, Matrix.one_mul] using
      congrArg (fun A => A * Ξ (mulBy m sp x y)) hid

/-- The scalar multiplying a signed reading commutes with the grading action. -/
theorem chart_dual_letter_parity (c : ℂ) {par : X → ZMod 2}
    (hγ : parityOpS par * J = J * Sg.γ) :
    let Ξ := c • (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ)
    ∀ x, Ξ (parityOpS par *ᵥ x) = parityOpS (pqPar p q) * Ξ x * parityOpS (pqPar p q) := by
  intro Ξ x
  have hΞ (y) : Ξ y = c • Φ.Φ.symm (Jᴴ *ᵥ y) := rfl
  have hgrad : pqGrading p q = parityOpS (pqPar p q) := by
    unfold pqGrading SymPlGH.Algebra.Super.gradingOp parityOpS
    congr 1
    funext i
    rw [zSign_eq_pow]
    rfl
  have hp : (parityOpS par)ᴴ = parityOpS par := by
    unfold parityOpS
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [star_pow]
  have hj := congrArg Matrix.conjTranspose hγ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Sg.γ_herm, hp] at hj
  rw [hΞ, hΞ, Matrix.mulVec_mulVec, hj, ← Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (c • ·)
  apply Φ.Φ.injective
  rw [LinearEquiv.apply_symm_apply, ← hgrad, ← Φ.parity, LinearEquiv.apply_symm_apply]

end SymPlGH.Paper.Section15Steps
