module

public import SymPlGH.Evaluation.Odd.Fine.LiftProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum pair inside the total-zero pair of a fine strand (Lemma 15.16)

Lemma 15.16 (short calculation: `P_DD = ∑_g P_gᵀ ⊗ P_g`, the atoms `P_g` of `K_D`, with
`P_g η = [g = 0] η`), Lemma 15.16 (the total-zero projection of the word `D D`) and Lemma 15.16
(the vacuum atom `P_0`).

* `FineCodeData.totalZeroPair_mul_vacuum`: **`P_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀`**: the atoms of the maximal code are orthogonal
  idempotents, so only the vacuum atom survives on `P₀ ⊗ P₀`, and `P₀ᵀ = P₀`;
* `FineCodeData.totalZeroPair_star_mul_vacuum`: the same for the conjugate pair, `P_DD` with conjugated entries (the
  total-zero pair of the mirror shore), `P₀` being real.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **`P_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀`** (Lemma 15.16): in `∑ₓ (P_xᵀ P₀) ⊗ (P_x P₀)` only the vacuum atom survives,
the atoms being orthogonal idempotents, and `P₀ᵀ P₀ = P₀`. -/
theorem totalZeroPair_mul_vacuum (i : Bool) :
    d.totalZeroPair i * (d.vacuumProj i ⊗ₖ d.vacuumProj i) = d.vacuumProj i ⊗ₖ d.vacuumProj i := by
  have hT := d.vacuumProj_transpose i
  have hI := (d.vacuumProj_idem i).eq
  unfold totalZeroPair
  rw [Finset.sum_mul]
  simp_rw [← Matrix.mul_kronecker_mul]
  rw [Finset.sum_eq_single (d.root i)]
  · change ((d.vacuumProj i)ᵀ * d.vacuumProj i) ⊗ₖ (d.vacuumProj i * d.vacuumProj i) = _
    rw [hT, hI]
  · intro x _ hx
    have h0 : (d.D i).codeAtom x * d.vacuumProj i = 0 := by
      change (d.D i).codeAtom x * (d.D i).codeAtom (d.root i) = 0
      simp only [(d.D i).codeAtom_mul, hx, ↓reduceIte]
    rw [h0, Matrix.kronecker_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The conjugate pair: `P̄_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀`**, `P₀` being real (`P₀ᴴ = P₀ = P₀ᵀ`). -/
theorem totalZeroPair_star_mul_vacuum (i : Bool) :
    (d.totalZeroPair i).map star * (d.vacuumProj i ⊗ₖ d.vacuumProj i) = d.vacuumProj i ⊗ₖ d.vacuumProj i := by
  have hR : (d.vacuumProj i).map star = d.vacuumProj i := by
    ext a b
    have hh := congrFun (congrFun (d.vacuumProj_hermitian i).eq b) a
    have ht := congrFun (congrFun (d.vacuumProj_transpose i) b) a
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hh ht
    simp only [Matrix.map_apply]
    rw [hh]
    exact ht.symm
  have hK : (d.vacuumProj i ⊗ₖ d.vacuumProj i).map star = d.vacuumProj i ⊗ₖ d.vacuumProj i := by
    ext ⟨a, b⟩ ⟨c, e⟩
    have h₁ := congrFun (congrFun hR a) c
    have h₂ := congrFun (congrFun hR b) e
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, star_mul'] at h₁ h₂ ⊢
    rw [h₁, h₂]
  have e := congrArg (fun A => A.map (starRingEnd ℂ)) (d.totalZeroPair_mul_vacuum i)
  simp only [Matrix.map_mul] at e
  change (d.totalZeroPair i).map star * (d.vacuumProj i ⊗ₖ d.vacuumProj i).map star =
    (d.vacuumProj i ⊗ₖ d.vacuumProj i).map star at e
  rwa [hK] at e

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
