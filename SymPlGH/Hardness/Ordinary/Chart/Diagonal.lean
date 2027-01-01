module

public import SymPlGH.Hardness.Ordinary.Chart.SignGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal cube: assembly of (Lemma 35.6)

See Lemma 35.6. From the hidden law
(Lemma 35.5) at the selected pump of a nonhard lift with normalized diagonal:
every diagonal middle block splits as `C_ii = D_κ (V_i ⊗ G_i) D_κ`
(`diagonal_block`); the chunk test shows `G_i = D_ε W(i)^{⊗e} D_ε`
(`graded_cube_eq_ising` with `gramTransitive_blockG`); the
sign gauge `σ = κ ε` fixes the pump and replaces `C_ij` by
`D_σ C_ij D_σ`, so that `C_ii((p, x), (r, y)) = V_i(p, r) i^{|x + y|}`
(`nonempty_diagonalHiddenLaw`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- A hidden label. -/
def a₀ : Fin H.h := ⟨0, by have := H.two_le_h; omega⟩

/-- A residual label. -/
def p₀ : Fin H.s := ⟨0, H.s_pos⟩

/-- With unit core diagonal, the diagonal middle matrices have unit diagonal. -/
theorem C_diag (hdiag : ∀ a, L.core a a = 1) (i : Fin H.h) (Z : Fin H.s × Cube H.e) :
    H.C i i Z Z = 1 := by
  have h := H.hidden (H.label.symm (i, Z.1, Z.2, H.a₀)) (H.label.symm (i, Z.1, Z.2, H.a₀))
  simp only [Equiv.apply_symm_apply, H.U_one, _root_.mul_one, hdiag] at h
  rw [← h, H.gauge_mul_self]

/-- The diagonal middle matrices are symmetric. -/
theorem C_symm (i : Fin H.h) (Z Z' : Fin H.s × Cube H.e) : H.C i i Z' Z = H.C i i Z Z' := by
  have := congrFun (congrFun (H.C_transpose i i) Z') Z
  simpa using this

/-- The diagonal entries of the middle blocks are roots of unity. -/
theorem c_diag_pow (i : Fin H.h) (Z Z' : Fin H.s × Cube H.e) :
    H.C i i Z Z' ^ (2 * L.period) = 1 := by
  have h := H.hidden (H.label.symm (i, Z.1, Z.2, H.a₀)) (H.label.symm (i, Z'.1, Z'.2, H.a₀))
  simp only [Equiv.apply_symm_apply, H.U_one, _root_.mul_one] at h
  rw [← h]
  set gu := H.gauge (H.label.symm (i, Z.1, Z.2, H.a₀))
  set gv := H.gauge (H.label.symm (i, Z'.1, Z'.2, H.a₀))
  have hg : (gu * gv) ^ 2 = 1 := by
    rw [mul_pow, sq, sq, H.gauge_mul_self, H.gauge_mul_self, _root_.mul_one]
  have hc := OrdinaryLift.core_torsion' (M := edge P) L (H.label.symm (i, Z.1, Z.2, H.a₀))
    (H.label.symm (i, Z'.1, Z'.2, H.a₀))
  calc (gu * gv * L.core _ _) ^ (2 * L.period) =
        ((gu * gv) ^ 2) ^ L.period * (L.core (H.label.symm (i, Z.1, Z.2, H.a₀))
          (H.label.symm (i, Z'.1, Z'.2, H.a₀)) ^ L.period) ^ 2 := by ring
    _ = 1 := by
        have hc' : L.core (H.label.symm (i, Z.1, Z.2, H.a₀)) (H.label.symm (i, Z'.1, Z'.2, H.a₀)) ^
            L.period = 1 := hc
        rw [hg, hc', one_pow, one_pow, _root_.mul_one]

/-- Every entry of the diagonal middle matrices is algebraic. -/
theorem c_algebraic (i : Fin H.h) (Z Z' : Fin H.s × Cube H.e) : IsAlgebraic ℚ (H.C i i Z Z') := by
  have hD := L.period_pos
  refine ⟨Polynomial.X ^ (2 * L.period) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
  simp [H.c_diag_pow]

end HiddenLaw

/-- **(Lemma 35.6)**: at a nonhard lift with normalized diagonal, the hidden
law of the selected pump can be gauged so that every diagonal middle block is
`V_i ⊗ W(i)^{⊗e}`. The hypothesis `hI1` is the planar nonnegative theorem for
actual class binaries Theorem 33.4 and Lemma 31.2. -/
theorem exists_diagonalHiddenLaw (H : HiddenLaw P L X) (hdiag : ∀ a, L.core a a = 1)
    (hX : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom)
    (hI1 : ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) →
          PlanarHom.Structures.NonnegativeClass Y) :
    ∃ D : DiagonalHiddenLaw P L X, ∃ (σ : Fin H.h → Fin H.s × Cube H.e → ℂ)
      (hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1), D.toHiddenLaw = H.signGauge σ hσ := by
  -- the diagonal blocks split
  have hb := fun i => diagonal_block (H.C i i) H.p₀ (H.C_unimodular i i) (H.C_hadamard i i)
    (H.C_symm i) (H.C_diag hdiag i) (H.αw i) (H.βw i) (H.Aw i) (H.Bw i) (H.αw_unimodular i)
    (H.βw_unimodular i) (H.Aw_unimodular i) (H.Bw_unimodular i) (H.Bw_graded i) (H.diag_factor i)
  choose κ hκ hsplit hVorth hGorth hGgraded using hb
  -- the chunk test: `G_i` is an Ising product up to signs
  have hc := fun i => graded_cube_eq_ising (G := H.blockG i H.p₀)
    (fun x y => H.C_unimodular i i _ _) (hGorth i) (fun x y => H.C_symm i _ _)
    (fun x => H.C_diag hdiag i _) (hGgraded i) (H.ρ_pos i) (H.ρ_lt_one i)
    (H.gramTransitive_blockG hX hI1 i H.p₀)
  choose ε hε hG using hc
  -- the sign gauge
  set σ : Fin H.h → Fin H.s × Cube H.e → ℂ := fun i Z => κ i Z * ε i Z.2
  have hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1 := fun i Z => sign_mul (hκ i Z) (hε i Z.2)
  have hσ2 : ∀ i Z, σ i Z * σ i Z = 1 := fun i Z => sign_mul_self (hσ i Z)
  have hσs : ∀ i Z, star (σ i Z) = σ i Z := fun i Z => star_sign (hσ i Z)
  refine ⟨{ H.signGauge σ hσ with
    V := fun (i : Fin H.h) => Matrix.of fun (p r : Fin H.s) => H.C i i (p, 0) (r, 0)
    V_unimodular := fun (i : Fin H.h) (p r : Fin H.s) => H.C_unimodular i i _ _
    V_hadamard := fun (i : Fin H.h) => by
      show (Matrix.of fun (p r : Fin H.s) => H.C i i (p, 0) (r, 0)) *
        (Matrix.of fun (p r : Fin H.s) => H.C i i (p, 0) (r, 0))ᴴ =
          ((H.s : ℂ)) • (1 : Matrix (Fin H.s) (Fin H.s) ℂ)
      ext p r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
      rw [hVorth i p r]
      split_ifs
      · simp
      · simp
    V_transpose := fun (i : Fin H.h) => by
      show (Matrix.of fun (p r : Fin H.s) => H.C i i (p, 0) (r, 0))ᵀ =
        Matrix.of fun (p r : Fin H.s) => H.C i i (p, 0) (r, 0)
      ext p r
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact H.C_symm i _ _
    V_diag := fun (i : Fin H.h) (p : Fin H.s) => H.C_diag hdiag i _
    V_algebraic := fun (i : Fin H.h) (p r : Fin H.s) => H.c_algebraic i _ _
    diag := fun (i : Fin H.h) (Z Z' : Fin H.s × Cube H.e) => ?_ }, σ, hσ, rfl⟩
  change σ i Z * σ i Z' * H.C i i Z Z' = H.C i i (Z.1, 0) (Z'.1, 0) * Complex.I ^ hamming (Z.2 + Z'.2)
  have hGZ := hG i Z.2 Z'.2
  simp only [HiddenLaw.blockG] at hGZ
  rw [hsplit i Z Z', hGZ]
  simp only [σ]
  set VI := H.C i i (Z.1, 0) (Z'.1, 0) * Complex.I ^ hamming (Z.2 + Z'.2)
  have h1 := sign_mul_self (hκ i Z)
  have h2 := sign_mul_self (hε i Z.2)
  have h3 := sign_mul_self (hκ i Z')
  have h4 := sign_mul_self (hε i Z'.2)
  linear_combination (VI * (κ i Z' * κ i Z') * (ε i Z'.2 * ε i Z'.2) * (ε i Z.2 * ε i Z.2)) * h1 +
    (VI * (κ i Z' * κ i Z') * (ε i Z'.2 * ε i Z'.2)) * h2 +
    (VI * (ε i Z'.2 * ε i Z'.2)) * h3 + VI * h4

/-- **(Lemma 35.6)**, existence form. -/
theorem nonempty_diagonalHiddenLaw (H : HiddenLaw P L X) (hdiag : ∀ a, L.core a a = 1)
    (hX : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom)
    (hI1 : ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) →
          PlanarHom.Structures.NonnegativeClass Y) :
    Nonempty (DiagonalHiddenLaw P L X) :=
  let ⟨D, _⟩ := exists_diagonalHiddenLaw H hdiag hX hI1
  ⟨D⟩

end SymPlGH.Hardness.Ordinary.Chart
