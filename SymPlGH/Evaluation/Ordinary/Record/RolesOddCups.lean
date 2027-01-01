module

public import SymPlGH.Evaluation.Ordinary.Record.RolesOdd

/-!
# The cups and caps of the odd strand are passed by the code

See Lemma 17.9. In physical coordinates
the cup `A → X Xᵛ` is `(j j* ⊗ jᵛ jᵛ*) cupTilde` (`cup_compress`), the cup `A → Xᵛ X` is the left action on
`Xᵛ` applied to the nested cup (`cupDualPlane_unbend`), and the caps are `capTilde (j j* ⊗ jᵛ jᵛ*)`
and its dual (`cap_compress`, `capDual_compress`); all are passed by the code (`cup_key`, `cap_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Kronecker

section Generic

variable {n : ℕ}

/-- The entries of the cup role through two embeddings. -/
theorem cup_entry (A B : Matrix (Fin n × Fin n) (Fin n) ℂ) (z₁ z₂ : Fin n × Fin n) (x₁ : Fin n) :
    ∑ C, A z₁ C * (B z₂ C * 1) * star ((1 : Matrix (Fin n) (Fin n) ℂ) x₁ C * 1) =
      ((A ⊗ₖ B) * classCopy (n := n)) (z₁, z₂) x₁ := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, classCopy, Fintype.sum_prod_type,
    Matrix.one_apply, mul_one, mul_ite, mul_zero, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single x₁]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The entries of the cap role through two embeddings. -/
theorem cap_entry (A B : Matrix (Fin n × Fin n) (Fin n) ℂ) (u : Unit) (x₁ x₂ : Fin n × Fin n) :
    ∑ p : Fin n × Fin n, (if p.1 = p.2 then (1 : ℂ) else 0) * star (A x₁ p.1 * (B x₂ p.2 * 1)) =
      (classCap (n := n) * (A ⊗ₖ B)ᴴ) u (x₁, x₂) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, classCap,
    mul_one]

variable (D : TriangleData n) {φ : Fin n → ℂ} (hφ : ∑ b, star (φ b) * φ b = 1)
include hφ

/-- The cup of orientation `true` in class coordinates. -/
theorem cupTrue_eq :
    (oddIso D φ ⊗ₖ oddDualIso D φ) * classCopy (n := n) =
      ((oddIso D φ * (oddIso D φ)ᴴ) ⊗ₖ (oddDualIso D φ * (oddDualIso D φ)ᴴ)) * cupTilde (n := n) := by
  rw [← cup_compress D hφ, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The cap of orientation `true` in class coordinates. -/
theorem capTrue_eq :
    classCap (n := n) * (oddIso D φ ⊗ₖ oddDualIso D φ)ᴴ =
      capTilde (n := n) * ((oddIso D φ * (oddIso D φ)ᴴ) ⊗ₖ (oddDualIso D φ * (oddDualIso D φ)ᴴ)) := by
  rw [← cap_compress D hφ, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The cap of orientation `false` in class coordinates. -/
theorem capFalse_eq :
    classCap (n := n) * (oddDualIso D φ ⊗ₖ oddIso D φ)ᴴ =
      capDualTilde (n := n) * ((oddDualIso D φ * (oddDualIso D φ)ᴴ) ⊗ₖ (oddIso D φ * (oddIso D φ)ᴴ)) := by
  rw [← capDual_compress D hφ, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

end Generic

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord
