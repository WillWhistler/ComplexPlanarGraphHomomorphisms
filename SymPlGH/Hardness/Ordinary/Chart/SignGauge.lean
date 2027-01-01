module

public import SymPlGH.Hardness.Ordinary.Chart.DiagonalBlock
public import SymPlGH.Hardness.Ordinary.Chart.DiagonalTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sign gauges of the hidden law and the off-diagonal factor form

See Section 35. A sign gauge
`H ↦ D_σ H D_σ` with `σ` constant on the classes of `E` fixes the pump and
every even tensor, and replaces each middle block `C_ij` by `D_σ C_ij D_σ`
(`HiddenLaw.signGauge`). The factor form of Lemma 35.3 for all blocks, with
its grading (Lemma 35.4), is `OffDiagonalFactor`; sign gauges preserve it.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- A sign squares to one. -/
theorem sign_mul_self {z : ℂ} (h : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- A sign is real. -/
theorem star_sign {z : ℂ} (h : z = 1 ∨ z = -1) : star z = z := by
  rcases h with h | h <;> rw [h] <;> simp

/-- A product of two signs is a sign. -/
theorem sign_mul {z w : ℂ} (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) : z * w = 1 ∨ z * w = -1 := by
  rcases hz with h | h <;> rcases hw with h' | h' <;> rw [h, h'] <;> norm_num

/-- **The factor form of every middle block** (for Lemma 35.2):
`C_ij = D_β (A ⊗ B) D_β'` with unit phases and `B` graded. -/
def OffDiagonalFactor (H : HiddenLaw P L X) : Prop :=
  ∀ i j, ∃ (β β' : Fin H.s × Cube H.e → ℂ) (A : Matrix (Fin H.s) (Fin H.s) ℂ)
    (B : Matrix (Cube H.e) (Cube H.e) ℂ), (∀ Z, star (β Z) * β Z = 1) ∧
      (∀ Z, star (β' Z) * β' Z = 1) ∧ (∀ p r, star (A p r) * A p r = 1) ∧
      (∀ x y, star (B x y) * B x y = 1) ∧ IsGraded B ∧
      ∀ Z Z', H.C i j Z Z' = β Z * β' Z' * A Z.1 Z'.1 * B Z.2 Z'.2

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- **The sign gauge** `H ↦ D_σ H D_σ` with `σ` constant on the classes of
`E` Lemma 35.2. -/
def signGauge (σ : Fin H.h → Fin H.s × Cube H.e → ℂ) (hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1) :
    HiddenLaw P L X :=
  have hσ2 : ∀ i Z, σ i Z * σ i Z = 1 := fun i Z => sign_mul_self (hσ i Z)
  have hσs : ∀ i Z, star (σ i Z) = σ i Z := fun i Z => star_sign (hσ i Z)
  let σu : Fin L.order → ℂ := fun u => σ (H.label u).1 ((H.label u).2.1, (H.label u).2.2.1)
  { H with
    gauge := fun u => H.gauge u * σu u
    gauge_sign := fun u => sign_mul (H.gauge_sign u) (hσ _ _)
    C := fun i j => Matrix.of fun Z Z' => σ i Z * σ j Z' * H.C i j Z Z'
    C_unimodular := fun i j Z Z' => by
      simp only [Matrix.of_apply, star_mul', hσs]
      linear_combination (σ i Z * σ i Z * (σ j Z' * σ j Z')) * H.C_unimodular i j Z Z' +
        (σ j Z' * σ j Z') * hσ2 i Z + hσ2 j Z'
    C_hadamard := fun i j => by
      ext Z Z'
      have h := congrFun (congrFun (H.C_hadamard i j) Z) Z'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at h ⊢
      have hterm : ∀ Y, σ i Z * σ j Y * H.C i j Z Y * star (σ i Z' * σ j Y * H.C i j Z' Y) =
          σ i Z * σ i Z' * (H.C i j Z Y * star (H.C i j Z' Y)) := by
        intro Y
        simp only [star_mul', hσs]
        linear_combination (σ i Z * σ i Z' * H.C i j Z Y * star (H.C i j Z' Y)) * hσ2 j Y
      rw [Finset.sum_congr rfl fun Y _ => hterm Y, ← Finset.mul_sum, h]
      split_ifs with hZ
      · subst hZ; rw [hσ2]; ring
      · ring
    C_transpose := fun i j => by
      ext Z Z'
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [show H.C j i Z Z' = H.C i j Z' Z by
        rw [H.C_transpose i j]; rfl]
      ring
    hidden := fun u v => by
      have h := H.hidden u v
      simp only [σu, Matrix.of_apply]
      linear_combination (σ (H.label u).1 ((H.label u).2.1, (H.label u).2.2.1) *
        σ (H.label v).1 ((H.label v).2.1, (H.label v).2.2.1)) * h
    αw := fun i Z => σ i Z * H.αw i Z
    βw := fun i Z => σ i Z * H.βw i Z
    αw_unimodular := fun i Z => by
      simp only [star_mul', hσs]
      linear_combination (σ i Z * σ i Z) * H.αw_unimodular i Z + hσ2 i Z
    βw_unimodular := fun i Z => by
      simp only [star_mul', hσs]
      linear_combination (σ i Z * σ i Z) * H.βw_unimodular i Z + hσ2 i Z
    diag_factor := fun i Z Z' => by
      simp only [Matrix.of_apply]
      rw [H.diag_factor]; ring }

/-- The off-diagonal factor form is preserved by a sign gauge. -/
theorem OffDiagonalFactor.signGauge {H : HiddenLaw P L X} (hF : OffDiagonalFactor H)
    (σ : Fin H.h → Fin H.s × Cube H.e → ℂ) (hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1) :
    OffDiagonalFactor (H.signGauge σ hσ) := by
  intro (i : Fin H.h) (j : Fin H.h)
  obtain ⟨β, β', A, B, hβ, hβ', hA, hB, hg, hf⟩ := hF i j
  refine ⟨fun Z => σ i Z * β Z, fun Z => σ j Z * β' Z, A, B, fun Z => ?_, fun Z => ?_, hA, hB, hg,
    fun (Z Z' : Fin H.s × Cube H.e) => ?_⟩
  · simp only [star_mul', star_sign (hσ i Z)]
    linear_combination (σ i Z * σ i Z) * hβ Z + sign_mul_self (hσ i Z)
  · simp only [star_mul', star_sign (hσ j Z)]
    linear_combination (σ j Z * σ j Z) * hβ' Z + sign_mul_self (hσ j Z)
  · change σ i Z * σ j Z' * H.C i j Z Z' = _
    rw [hf]; ring

end HiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
