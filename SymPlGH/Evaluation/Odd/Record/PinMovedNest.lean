module

public import SymPlGH.Evaluation.Odd.Record.PinMovedRead
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The reading with the pin moved of a map after a map in the middle (Lemmas 15.17 and 13.25)

Lemmas 13.25 and 15.17 (the tensor rules of the reading).

A map `θ` from the pinned word `A · (Y₁ V) Y₂` after a map `G` in the middle, `Y₁ ◁ G ▷ Y₂`, read with the pin passed
through `Y₁` by `B` (`midNest`), is read with the pin moved as `θ` against the coordinates moved by `G`
(`pinMovedRead_mul_midNest`): the passage of the pin through `Y₁` before `G` cancels the inverse passage of the reading
with the pin moved, when `B` is unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {A Y₁ V V' Y₂ O : Type} [Fintype A] [DecidableEq A] [Fintype Y₁] [DecidableEq Y₁] [Fintype V]
  [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype Y₂] [DecidableEq Y₂]

/-- **A map in the middle of the pinned word `A · (Y₁ V) Y₂`**: the map `G` of the pinned coordinates of `V`, the pin
passed through `Y₁` by `B` before and back after, beside `Y₂`. -/
def midNest (B : Matrix (Y₁ × A) (A × Y₁) ℂ) (G : Matrix (A × V) (A × V') ℂ) (Y₂ : Type) [DecidableEq Y₂] :
    Matrix (A × ((Y₁ × V) × Y₂)) (A × ((Y₁ × V') × Y₂)) ℂ :=
  Matrix.of fun a b => ltensorMat B G (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix Y₂ Y₂ ℂ) a.2.2 b.2.2

/-- The entries of the left tensor matrix of `B` and `G` are sums of products of the entries of `B`,
its conjugate and `G`. -/
theorem ltensorMat_entry (B : Matrix (Y₁ × A) (A × Y₁) ℂ) (G : Matrix (A × V) (A × V') ℂ) (s : A) (y : Y₁) (v : V)
    (s₀ : A) (y₀ : Y₁) (v₀ : V') :
    ltensorMat B G (s, (y, v)) (s₀, (y₀, v₀)) =
      ∑ y', ∑ s₂, ∑ s₁, star (B (y', s₂) (s, y)) * G (s₂, v) (s₁, v₀) * B (y', s₁) (s₀, y₀) := by
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **A map of the pinned coordinates reindexed off the pins is carried past `Y₁` reindexed.** -/
theorem ltensorMat_submatrix_word {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (B : Matrix (Y₁ × A) (A × Y₁) ℂ) (G : Matrix (A × V) (A × V') ℂ)
    (e : W ≃ V) (e' : W' ≃ V') :
    ltensorMat B (G.submatrix (Prod.map id e) (Prod.map id e')) =
      (ltensorMat B G).submatrix (Prod.map id (Prod.map id e)) (Prod.map id (Prod.map id e')) := by
  ext ⟨s, y, w⟩ ⟨s₀, y₀, w₀⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, ltensorMat_entry]

/-- Two outer sums moved inside six others. -/
theorem sum_two_inward {X₁ X₂ R₁ R₂ R₃ R₄ R₅ R₆ : Type} [Fintype X₁] [Fintype X₂] [Fintype R₁] [Fintype R₂]
    [Fintype R₃] [Fintype R₄] [Fintype R₅] [Fintype R₆] (T : X₁ → X₂ → R₁ → R₂ → R₃ → R₄ → R₅ → R₆ → ℂ) :
    ∑ a, ∑ b, ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, T a b c₁ c₂ c₃ c₄ c₅ c₆ =
      ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, ∑ a, ∑ b, T a b c₁ c₂ c₃ c₄ c₅ c₆ := by
  have h := Fintype.sum_equiv
    ({ toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1,
          p.2.1)
       invFun := fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          p.2.2.2.2.2.1)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      X₁ × (X₂ × (R₁ × (R₂ × (R₃ × (R₄ × (R₅ × R₆)))))) ≃ R₁ × (R₂ × (R₃ × (R₄ × (R₅ × (R₆ × (X₁ × X₂)))))))
    (fun p => T p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
    (fun p => T p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1)
    (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- Five sums reordered: the last two move to the front, the last first. -/
theorem sum_five_reorder {P₁ P₂ P₃ P₄ P₅ : Type} [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype P₄]
    [Fintype P₅] (T : P₁ → P₂ → P₃ → P₄ → P₅ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, T a b c d e := by
  have h := Fintype.sum_equiv
    ({ toFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
       invFun := fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.2.1, q.1)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : P₁ × (P₂ × (P₃ × (P₄ × P₅))) ≃ P₅ × (P₄ × (P₁ × (P₂ × P₃))))
    (fun p => T p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun q => T q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.2.1 q.1)
    (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- **The reading with the pin moved of a map after a map in the middle** (Lemma 15.17): when the passage `B` of the
pins through `Y₁` is unitary, the reading with the pin moved of `M` after `Y₁ ◁ G ▷ Y₂` at the pinned coordinate
`(t, v₀)` of the source is the sum over the pinned coordinates `x` of `G x (t, v₀)` times the reading of `M` at `x`. -/
theorem pinMovedRead_mul_midNest (M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ)
    (B : Matrix (Y₁ × A) (A × Y₁) ℂ) (hB : B * Bᴴ = 1) (G : Matrix (A × V) (A × V') ℂ) (y' : Y₁ × Y₂) (y₁ : Y₁)
    (t : A) (v₀ : V') (y₂ : Y₂) :
    pinMovedRead (M * midNest B G Y₂) B y' ((y₁, (t, v₀)), y₂) =
      ∑ x : A × V, G x (t, v₀) * pinMovedRead M B y' ((y₁, x), y₂) := by
  have hBB : ∀ (y : Y₁) (s : A), ∑ s₀, ∑ y₀, B (y, s) (s₀, y₀) * star (B (y₁, t) (s₀, y₀)) =
      if y = y₁ ∧ s = t then 1 else 0 := by
    intro y s
    have e := congrFun (congrFun hB (y, s)) (y₁, t)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq] at e
    exact e
  simp only [pinMovedRead, Matrix.mul_apply, midNest, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ltensorMat_entry]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine (Finset.sum_congr rfl fun s' _ => sum_two_inward _).trans ?_
  simp only [← Finset.mul_sum, hBB, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum]
  refine (sum_five_reorder _).trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end SymPlGH.Evaluation.Odd.Record
