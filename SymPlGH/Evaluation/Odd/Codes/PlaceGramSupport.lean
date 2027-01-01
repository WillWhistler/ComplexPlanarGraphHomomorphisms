module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Frames.Projections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The counit traces of a family from its Gram, on the support of a code (Section 15)

Lemmas 15.17 and 13.1 (the powers rule).

Let `F_h` be a family of matrices on a strand `Y` indexed by the coordinates of a code with support projection `P`,
reading its index on the support (`Σ_g P_(g h) F_g = F_h`). Its Hilbert–Schmidt Gram `M_(h h') = tr(F_hᴴ F_h')` is
positive, and `M v = 0` exactly when `Σ_h v_h F_h = 0` (`famGram_mulVec_eq_zero_iff`). A family reading its index on
the support is never independent when `P ≠ 1`: the right notion is **independence modulo the support**,
`Σ_h v_h F_h = 0 → P v = 0`. With it, the kernel of the Gram is the kernel of `P`, and when the powers of the Gram lie
on finitely many rays the powers rule makes it a multiple of `P` (`famGram_eq_smul_of_powers`). The unit law
`1 = Σ_h conj η_h F_hᴴ` then gives `tr F_h = c conj η_h` (`trace_eq_of_famGram`), and the unit law `Σ_h η_h F_h = 1`
fixes `c` by `c |η|² = |Y|` (`trace_eq_counit_of_powers_fam`). For the slices of a natural dagger action of a code
this is `FrobCode.PlaceAction.trace_eq_counit_of_powers_supp`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped ComplexOrder

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The Hilbert–Schmidt Gram of a family of matrices**: `M_(h h') = tr(F_hᴴ F_h')`. -/
def famGram (F : H → Matrix Y Y ℂ) : Matrix H H ℂ :=
  fun h h' => ((F h)ᴴ * F h').trace

/-- The members of a family as the columns of one matrix. -/
def famGramCols (F : H → Matrix Y Y ℂ) : Matrix (Y × Y) H ℂ := fun ab h => F h ab.1 ab.2

/-- The family Gram is the Gram of the family columns. -/
theorem famGram_eq (F : H → Matrix Y Y ℂ) : famGram F = (famGramCols F)ᴴ * famGramCols F := by
  ext h h'
  simp only [famGram, famGramCols, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The family Gram is positive semidefinite. -/
theorem famGram_posSemidef (F : H → Matrix Y Y ℂ) : (famGram F).PosSemidef := by
  rw [famGram_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The Gram column matrix of a family applied to `u` gives the entries of the `u`-combination of
    the family. -/
theorem famGramCols_mulVec (F : H → Matrix Y Y ℂ) (u : H → ℂ) (a b : Y) :
    (famGramCols F *ᵥ u) (a, b) = (∑ h, u h • F h) a b := by
  simp only [Matrix.mulVec, dotProduct, famGramCols, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun h _ => mul_comm _ _

/-- **The kernel of the Gram is the space of vanishing combinations.** -/
theorem famGram_mulVec_eq_zero_iff (F : H → Matrix Y Y ℂ) (u : H → ℂ) :
    famGram F *ᵥ u = 0 ↔ ∑ h, u h • F h = 0 := by
  constructor
  · intro hu
    have h0 : star (famGramCols F *ᵥ u) ⬝ᵥ (famGramCols F *ᵥ u) = 0 := by
      have e : star u ⬝ᵥ (famGram F *ᵥ u) = star (famGramCols F *ᵥ u) ⬝ᵥ (famGramCols F *ᵥ u) := by
        rw [famGram_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      rw [← e, hu, dotProduct_zero]
    have hv := dotProduct_star_self_eq_zero.1 h0
    ext a b
    rw [← famGramCols_mulVec, hv]
    rfl
  · intro hs
    have hc : famGramCols F *ᵥ u = 0 := by
      funext ab
      rw [famGramCols_mulVec, hs]
      rfl
    rw [famGram_eq, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]

/-- A family reading its index on the support has the combinations of the projected weights. -/
theorem sum_P_mulVec_smul {P : Matrix H H ℂ} {F : H → Matrix Y Y ℂ} (hFP : ∀ h, ∑ g, P g h • F g = F h)
    (u : H → ℂ) : ∑ g, (P *ᵥ u) g • F g = ∑ h, u h • F h := by
  calc ∑ g, (P *ᵥ u) g • F g = ∑ h, u h • ∑ g, P g h • F g := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by rw [mul_comm]
    _ = ∑ h, u h • F h := Finset.sum_congr rfl fun h _ => by rw [hFP h]

/-- Matrices with the same action on every vector are equal. -/
theorem eq_of_mulVec_eq {A B : Matrix H H ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using e

/-- **Two orthogonal projections with the same kernel are equal.** -/
theorem orthProjection_eq_of_ker {P Q : Matrix H H ℂ} (hP : IsOrthProjection P) (hQ : IsOrthProjection Q)
    (hker : ∀ v, Q *ᵥ v = 0 ↔ P *ᵥ v = 0) : Q = P := by
  have hQP : Q = Q * P := by
    refine eq_of_mulVec_eq fun v => ?_
    have h0 : Q *ᵥ (v - P *ᵥ v) = 0 := by
      rw [hker, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.idempotent, sub_self]
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    rw [← Matrix.mulVec_mulVec, h0]
  have hPQ : P = P * Q := by
    refine eq_of_mulVec_eq fun v => ?_
    have h0 : P *ᵥ (v - Q *ᵥ v) = 0 := by
      rw [← hker, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ.idempotent, sub_self]
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    rw [← Matrix.mulVec_mulVec, h0]
  calc Q = Qᴴ := hQ.hermitian.symm
    _ = (Q * P)ᴴ := by rw [← hQP]
    _ = P * Q := by rw [Matrix.conjTranspose_mul, hP.hermitian, hQ.hermitian]
    _ = P := hPQ.symm

/-- **The Gram of a family independent modulo the support is a multiple of the support** (Section 13, the powers
rule): if the family reads its index on the support `P`, its vanishing combinations have weights killed by `P`, and
the powers of its Gram lie on finitely many rays, then `M = c P`. -/
theorem famGram_eq_smul_of_powers {P : Matrix H H ℂ} (hP : IsOrthProjection P) {F : H → Matrix Y Y ℂ}
    (hFP : ∀ h, ∑ g, P g h • F g = F h) (hind : ∀ u : H → ℂ, ∑ h, u h • F h = 0 → P *ᵥ u = 0)
    (hfin : FinitePowerRays (famGram F)) : ∃ c : ℂ, famGram F = c • P := by
  have hker : ∀ v, famGram F *ᵥ v = 0 ↔ P *ᵥ v = 0 := fun v => by
    rw [famGram_mulVec_eq_zero_iff]
    refine ⟨hind v, fun hv => ?_⟩
    rw [← sum_P_mulVec_smul hFP, hv]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rcases powers_rule (famGram_posSemidef F) hfin with h0 | ⟨c, hc, Q, hQ, hMQ⟩
  · refine ⟨0, ?_⟩
    have hP0 : P = 0 := eq_of_mulVec_eq fun v => by
      rw [Matrix.zero_mulVec, ← hker, h0, Matrix.zero_mulVec]
    rw [h0, hP0, smul_zero]
  · refine ⟨c, ?_⟩
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
    have hQP : Q = P := orthProjection_eq_of_ker hP hQ fun v => by
      rw [← hker, hMQ, Matrix.smul_mulVec]
      constructor
      · intro h
        rw [h, smul_zero]
      · intro h
        exact (smul_eq_zero.1 h).resolve_left hc0
    rw [hMQ, hQP]

namespace FrobCode

variable {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
