module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStepStar

/-!
# The step at the first code from the merged code passage and the comparison at independent positions
(Section 15)

Lemma 15.17 (the crossing at independent slots is the restriction of the passage through the
physical word), Lemma 15.17 (the merges made one pair at a time), Lemma 15.16.

Let `st` be the step merge at the first pair `d`, `O` the relative passage of the first code, `E₀` its inclusion,
`J = (stᴴ ⊗ 1)(1 ⊗ E₀)` the merged inclusion and `M = (stᴴ ⊗ 1)(1 ⊗ O E₀)` the merged relative passage.

* `step_of_cross_algebra` (matrix algebra): **from `M = G J`, `A J = J` (the merged code), the comparison
  `G A D = K A D` at the independent positions and the support `D J Z = J Z` of the merged vector of the later codes,
  the step at the first code holds**: `M Z = G J Z = G A D J Z = K A D J Z = K J Z`, then the reshapes of
  `step_of_star_algebra`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section StepCross

variable {T Pp Xc Wu Wr H C C' : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc]
  [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype Wr] [DecidableEq Wr] [Fintype H] [DecidableEq H]
  [Fintype C] [DecidableEq C] [Fintype C']

/-- **The step at the first code from the merged code passage, the comparison at independent positions and the
support of the merged later vector** (matrix algebra, Lemma 15.17). -/
theorem step_of_cross_algebra (st : Matrix (T × Pp) T ℂ) (O : Matrix ((Pp × Xc) × Wu) ((Pp × Wu) × Xc) ℂ)
    (E₀ : Matrix ((Pp × Wu) × Xc) (H × Xc) ℂ) (Lt G : Matrix (T × (Xc × Wu)) (T × (Wu × Xc)) ℂ)
    (A D : Matrix (T × (Wu × Xc)) (T × (Wu × Xc)) ℂ)
    (W : Matrix (T × (H × Xc)) (Wr × C) ℂ) (L0 R0 : Matrix (T × (Wu × (Xc × Wr))) C ℂ)
    (Gk : Matrix (T × (Wu × (Xc × Wr))) (T × (Wu × (Xc × Wr))) ℂ) (P' : Matrix C C' ℂ)
    (hL : ∀ a w xx wr c, L0 (a, (w, (xx, wr))) c =
      ∑ a₁ : T, ∑ U : Pp, star (st (a₁, U) a) * ∑ h' : H, ∑ x₁ : Xc, (O * E₀) ((U, xx), w) (h', x₁) *
        W (a₁, (h', x₁)) (wr, c))
    (hR : ∀ a w xx wr c, R0 (a, (w, (xx, wr))) c =
      ∑ a₁ : T, ∑ U : Pp, star (st (a₁, U) a) * ∑ h' : H, ∑ x₁ : Xc, E₀ ((U, w), xx) (h', x₁) *
        W (a₁, (h', x₁)) (wr, c))
    (hGk : ∀ a w xx wr a' w' xx' wr', Gk (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
      Lt (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0)
    (hM : (stᴴ ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ (O * E₀)).submatrix
        (fun r : (T × Pp) × (Xc × Wu) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      G * ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : A * ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      (stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hX : G * A * D = Lt * A * D)
    (hD : D * stepRowsR (R0 * P') = stepRowsR (R0 * P')) :
    L0 * P' = Gk * (R0 * P') := by
  set PW := (1 : Matrix Wr Wr ℂ) ⊗ₖ P' with hPW
  set J := (stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
    ((1 : Matrix T T ℂ) ⊗ₖ E₀).submatrix (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id
    with hJ
  have hsub : ∀ {A' B' Cc D' : Type} [Fintype B'] (M : Matrix A' B' ℂ) (g : D' → A') (N : Matrix B' Cc ℂ),
      M.submatrix g id * N = (M * N).submatrix g id := by
    intro A' B' Cc D' _ M g N
    ext i j
    simp [Matrix.mul_apply]
  have hLZ : stepRowsL (L0 * P') = (G * J) * (W * PW) := by
    have h1 : stepRowsL L0 = (stᴴ ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ (O * E₀)).submatrix
            (fun r : (T × Pp) × (Xc × Wu) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id * W) := by
      ext ⟨a, xx, w⟩ ⟨wr, c⟩
      rw [merge_kron_apply]
      exact hL a w xx wr c
    rw [stepRowsL_mul, h1, ← Matrix.mul_assoc, hM, Matrix.mul_assoc]
  have hRZ : stepRowsR (R0 * P') = J * (W * PW) := by
    have h1 : stepRowsR R0 = (stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ E₀) * W).submatrix
            (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
      ext ⟨a, w, xx⟩ ⟨wr, c⟩
      rw [merge_frame_apply]
      exact hR a w xx wr c
    rw [stepRowsR_mul, h1, ← hsub, hJ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hJA : A * J = J := hA
  have hstarZ : stepRowsL (L0 * P') = Lt * stepRowsR (R0 * P') := by
    have e1 : G * J * (W * PW) = G * A * D * stepRowsR (R0 * P') := by
      rw [Matrix.mul_assoc G A D, Matrix.mul_assoc G (A * D), Matrix.mul_assoc A D, hD, hRZ, ← Matrix.mul_assoc A,
        hJA, Matrix.mul_assoc]
    have e2 : Lt * A * D * stepRowsR (R0 * P') = Lt * stepRowsR (R0 * P') := by
      rw [Matrix.mul_assoc Lt A D, Matrix.mul_assoc Lt (A * D), Matrix.mul_assoc A D, hD, hRZ, ← Matrix.mul_assoc A,
        hJA]
    rw [hLZ, e1, hX, e2]
  ext ⟨a, w, xx, wr⟩ c
  have h := congrFun (congrFun hstarZ (a, (xx, w))) (wr, c)
  simp only [stepRowsL, stepRowsR, Matrix.of_apply, Matrix.mul_apply (M := Lt)] at h
  rw [show (L0 * P') (a, w, xx, wr) c = (L0 * P') (a, (w, (xx, wr))) c from rfl, h, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hGk, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end StepCross

end SymPlGH.Evaluation.Odd.Record
