module

public import SymPlGH.Evaluation.Odd.Structure.CornerIdentity

/-!
# The blocks of the charged passage into the copied point are the outer class projections (Section 44)

See Section 44.

In an S-form in the gauge `K_λ(r, J₀) = 1` (Corollary 15.10):

* `SForm.w_outPoint`: `w^λ_(I J₀)(A) = [A = I]` (the orthogonality of the columns of `K_λ`);
* `SForm.D_outPoint`, `SForm.Q_outPoint`: the magic block `Q_(I J₀)` from the class `I` into the point is the diagonal
  projection `outerProj I` onto the columns of the class `I`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Structure.SForm

open Matrix
open scoped Matrix BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]
  {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥}

/-- **`w^λ_(I J₀)(A) = [A = I]`.** -/
theorem w_outPoint (g : F.Gauged J₀) (l : Λ) (I A : 𝒥) : F.w l I J₀ A = if A = I then 1 else 0 := by
  have hρ : (Fintype.card ρ : ℂ) ≠ 0 := by
    have : Nonempty 𝒥 := ⟨J₀⟩
    rw [g.squareK]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK := congrFun (congrFun (F.colK l) A) I
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at hK
  have e : ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J₀)) = ∑ r, star (F.K l r A) * F.K l r I :=
    Finset.sum_congr rfl fun r _ => by rw [g.gauge]; simp
  unfold w
  rw [e, hK]
  split_ifs
  · field_simp
  · simp

/-- **The block-diagonal `⊕_λ |w^λ_(I J₀)⟩⟨w^λ_(I J₀)|` is the projection onto the class `I`.** -/
theorem D_outPoint (g : F.Gauged J₀) (I : 𝒥) :
    F.D I J₀ = Matrix.diagonal fun x => if x.2 = I then 1 else 0 := by
  ext x y
  simp only [D, Matrix.diagonal_apply, F.w_outPoint g]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = I <;> by_cases h3 : y.2 = I <;>
    simp_all [Prod.ext_iff, eq_comm]

/-- **`Q_(I J₀)` is the projection onto the columns of the outer class `I`** (Theorems 44.3 and 15.11). -/
theorem Q_outPoint (g : F.Gauged J₀) (I : 𝒥) : F.Q I J₀ = outerProj I := by
  by_cases empty : Fintype.card Λ = 0
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (g.squareA ▸ empty)
    ext ⟨A, s⟩
    exact isEmptyElim s
  have hΛ : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr empty
  ext ⟨A, s⟩ ⟨A', s'⟩
  have col := congrFun (congrFun (g.colA I) s) s'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at col
  simp only [Q, D_outPoint g, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, G, Matrix.diagonal_apply, outerProj]
  have inner : ∀ l : Λ, (∑ B : 𝒥, star (if B = A then F.A B l s else 0) * (if B = I then 1 else 0) *
      (if B = A' then F.A B l s' else 0)) =
      if A = I ∧ A' = I then star (F.A I l s) * F.A I l s' else 0 := by
    intro l
    rw [Finset.sum_eq_single A]
    · by_cases hA : A = I <;> by_cases hA' : A' = I <;> by_cases e : A = A' <;>
        simp_all
    · intro B _ hB
      simp [hB]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have inner2 : ∀ (x : Λ) (x₁ : 𝒥), (∑ x₂ : Λ, ∑ x₃ : 𝒥, star (if x₃ = A then F.A x₃ x₂ s else 0) *
      (if (x₂, x₃) = (x, x₁) then (if x₃ = I then (1 : ℂ) else 0) else 0)) =
      star (if x₁ = A then F.A x₁ x s else 0) * (if x₁ = I then 1 else 0) := by
    intro x x₁
    rw [← Fintype.sum_prod_type' (f := fun x₂ x₃ => star (if x₃ = A then F.A x₃ x₂ s else 0) *
      (if (x₂, x₃) = (x, x₁) then (if x₃ = I then (1 : ℂ) else 0) else 0)),
      Finset.sum_eq_single (x, x₁)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [inner2, inner]
  by_cases hA : A = I <;> by_cases hA' : A' = I
  · subst hA hA'
    simp only [and_self, ite_true, Prod.mk.injEq, true_and]
    rw [col]
    by_cases e : s = s' <;> simp [e, hΛ]
  all_goals
    simp_all [Prod.mk.injEq]
    try (intro h; exact absurd h.symm ‹_›)

end SymPlGH.Evaluation.Odd.Structure.SForm
