module

public import SymPlGH.Evaluation.Odd.Codes.GramScalarCount

/-!
# The scalar of a Gram from the traces of the family (Lemma 15.17(b), Step 6)

For a family `F_h` of operators on a strand `Y` whose combination `Σ_h η_h F_h` is the identity, the Gram applied to
`η` is the vector of the conjugate traces, `(Gr η)_h = conj tr F_h` (`famGram_mulVec_unit`). If the Gram is `ξ` times
an orthogonal projection with `ξ` real, then `Σ_h |tr F_h|² = ξ |Y|` (`famGram_trace_count`): the identity of the strand
lies in the span of the family, and applying the Gram to it counts the traces.

Paper: Lemma 15.17(b); Section 15.12, Step 6 ("applying the Gram to it gives `Σ_λ |tr ρ_λ|² = ξ n²`").
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The Gram applied to a unit combination is the vector of the conjugate traces.** -/
theorem famGram_mulVec_unit (F : H → Matrix Y Y ℂ) (η : H → ℂ) (hη : ∑ h, η h • F h = 1) (h : H) :
    (famGram F *ᵥ η) h = star (F h).trace := by
  have e : (famGram F *ᵥ η) h = ((F h)ᴴ * ∑ h', η h' • F h').trace := by
    simp only [Matrix.mulVec, dotProduct, famGram, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, hη, Matrix.mul_one, Matrix.trace_conjTranspose]

/-- **The traces of a family whose Gram is a real multiple of an orthogonal projection**: if `Σ_h η_h F_h = 1` and
`Gr = ξ P`, then `Σ_h |tr F_h|² = ξ |Y|`. -/
theorem famGram_trace_count (F : H → Matrix Y Y ℂ) {ξ : ℝ} {Pm : Matrix H H ℂ} (hP : IsOrthProjection Pm)
    (hg : famGram F = (ξ : ℂ) • Pm) (η : H → ℂ) (hη : ∑ h, η h • F h = 1) :
    ∑ h, star (F h).trace * (F h).trace = (ξ : ℂ) * (Fintype.card Y : ℂ) := by
  set v := famGram F *ᵥ η with hv
  have hvt : ∀ h, v h = star (F h).trace := famGram_mulVec_unit F η hη
  have hvP : v = (ξ : ℂ) • (Pm *ᵥ η) := by rw [hv, hg, Matrix.smul_mulVec]
  -- `η^* Gr η = |Y|`
  have h1 : star η ⬝ᵥ v = (Fintype.card Y : ℂ) := by
    have e : star η ⬝ᵥ v = star (∑ h, η h * (F h).trace) := by
      simp only [dotProduct, hvt, Pi.star_apply, star_sum, star_mul']
    have e2 : ∑ h, η h * (F h).trace = (Fintype.card Y : ℂ) := by
      have := congrArg Matrix.trace hη
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one] at this
      exact this
    rw [e, e2, star_natCast]
  -- `v^* v = ξ η^* v`
  have hPη : star (Pm *ᵥ η) ⬝ᵥ (Pm *ᵥ η) = star η ⬝ᵥ (Pm *ᵥ η) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP.hermitian, Matrix.mulVec_mulVec, hP.idempotent]
  have h2 : star v ⬝ᵥ v = (ξ : ℂ) * (star η ⬝ᵥ v) := by
    rw [hvP, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul, hPη, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
  have h3 : ∑ h, star (F h).trace * (F h).trace = star v ⬝ᵥ v := by
    simp only [dotProduct, Pi.star_apply, hvt, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h3, h2, h1]

/-- **The scalar of the Gram from the first count through an insertion** (Step 6, "so that `ξ = d`"): for a family
`F_λ` with `Σ η_λ F_λ = 1` and Gram `ξ P`, a map `f` with `f^* f = ct` whose range contains the conjugate traces of
the family, and the family `Z_a = Σ_λ f(λ, a) F_λ` read through `f` with `Σ_a |tr Z_a|² = |Y| d ct`, `ξ = d`. -/
theorem gramScalar_eq_of_insertion {A : Type} [Fintype A] [DecidableEq A] (F : H → Matrix Y Y ℂ) {ξ : ℝ}
    {Pm : Matrix H H ℂ} (hP : IsOrthProjection Pm) (hg : famGram F = (ξ : ℂ) • Pm) (η : H → ℂ)
    (hη : ∑ h, η h • F h = 1) (f : Matrix H A ℂ) {ct d : ℂ} (hct : ct ≠ 0) (hff : fᴴ * f = ct • 1)
    (w : A → ℂ) (hw : (fun h => star (F h).trace) = f *ᵥ w)
    (hcount : ∑ a, star (∑ h, f h a • F h).trace * (∑ h, f h a • F h).trace = (Fintype.card Y : ℂ) * (d * ct))
    (hY : (Fintype.card Y : ℂ) ≠ 0) : (ξ : ℂ) = d := by
  set v : H → ℂ := fun h => star (F h).trace with hvdef
  -- the traces of the read family are the entries of `f^* v`
  have htz : ∀ a, star (∑ h, f h a • F h).trace = (fᴴ *ᵥ v) a := fun a => by
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, star_sum, star_mul', Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, hvdef]
  have hL : ∑ a, star (∑ h, f h a • F h).trace * (∑ h, f h a • F h).trace = star (fᴴ *ᵥ v) ⬝ᵥ (fᴴ *ᵥ v) := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← htz a, star_star, mul_comm]
  have hnorm : star (fᴴ *ᵥ v) ⬝ᵥ (fᴴ *ᵥ v) = ct * (star v ⬝ᵥ v) := by
    by_cases hA : Nonempty A
    · obtain ⟨a⟩ := hA
      have hreal : star ct = ct := by
        have e := congrArg Matrix.conjTranspose hff
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hff] at e
        have e1 := congrFun (congrFun e a) a
        simp at e1
        exact e1.symm
      rw [hw, Matrix.mulVec_mulVec, hff, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.star_mulVec, star_smul,
        smul_dotProduct, dotProduct_smul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hff, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [hreal]
    · haveI : IsEmpty A := not_nonempty_iff.1 hA
      have hv0 : v = 0 := by rw [hw]; funext h; simp [Matrix.mulVec, dotProduct]
      simp [dotProduct, hv0]
  have hT := famGram_trace_count F hP hg η hη
  have hv2 : star v ⬝ᵥ v = (ξ : ℂ) * (Fintype.card Y : ℂ) := by
    rw [← hT]
    simp only [dotProduct, Pi.star_apply, hvdef, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hL, hnorm, hv2] at hcount
  have : ct * (Fintype.card Y : ℂ) * ((ξ : ℂ) - d) = 0 := by linear_combination hcount
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hct hY)
  · exact sub_eq_zero.1 h

end SymPlGH.Paper.Section15Steps
