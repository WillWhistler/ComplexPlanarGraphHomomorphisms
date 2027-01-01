module

public import SymPlGH.Evaluation.Odd.Record.ActionReaderTwoSided

/-!
# The opened reader in the right-free coordinates

Lemma 13.23 (in the right-free coordinates `F(Y) = Y ⊗ K` given
by the passage of `K`, `Θ_i(y ⊗ k)` is the sum over `γ` of `E'_γ y ⊗ h_(i,γ) k`), Lemma 13.19 (the slot embedding
`γ_i` of an opened point passes every letter by the code passage).

For complex record data with its laws, a letter `a` with passage `c`, and a slot embedding `Γ` (the
columns `h_x = γ_i(e_x)`) passing `c` by a code passage `c_D` (`c (Γ ⊗ 1) = (1 ⊗ Γ) c_D`):

* `passage_leftMul`: `c (L(h_x) ⊗ 1) = (∑_x' B_(x'x) ⊗ L(h_x')) c` with the blocks
  `B_(x'x)(y', y) = c_D((y', x'), (x, y))` of the code passage, by the product law of `c`;
* `carried_of_star`: if `Θ c^* = ∑_x (L(h_x) ⊗ 1) c^* (ρ_x ⊗ 1)` (the right linearity of the opened
  action reader in the form proved for natural readers), then
  `c Θ c^* = ∑_x' E'_x' ⊗ L(h_x')` with the carried fibres `E'_x' = ∑_x B_(x'x) ρ_x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped Kronecker Matrix

variable {C : ComplexRecordData}

/-- The blocks of a code passage, `B_(x'x)(y', y) = c_D((y', x'), (x, y))`. -/
def codeBlock {Y X : Type} (cD : Matrix (Y × X) (X × Y) ℂ) (x' x : X) : Matrix Y Y ℂ :=
  Matrix.of fun y' y => cD (y', x') (x, y)

/-- The carried fibres `E'_x' = ∑_x B_(x'x) ρ_x`. -/
def carriedFibre {Y X : Type} [Fintype Y] [Fintype X] (cD : Matrix (Y × X) (X × Y) ℂ)
    (ρ : X → Matrix Y Y ℂ) (x' : X) : Matrix Y Y ℂ :=
  ∑ x, codeBlock cD x' x * ρ x

/-- **Left multiplication by a slot image passes the letter** by the code passage. -/
theorem passage_leftMul (laws : C.Laws) (a : Fin C.letters) {X : Type} [Fintype X] [DecidableEq X]
    (Γ : Matrix (Fin C.rdim) X ℂ) (cD : Matrix (Fin (C.letterDim a) × X) (X × Fin (C.letterDim a)) ℂ)
    (passes : C.passage a * (Γ ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) =
      ((1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ) ⊗ₖ Γ) * cD) (x : X) :
    C.passage a * (C.leftMul (fun t => Γ t x) ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) =
      (∑ x', codeBlock cD x' x ⊗ₖ C.leftMul (fun t => Γ t x')) * C.passage a := by
  have hp : ∀ y' t y₁, ∑ x₀, C.passage a (y', t) (x₀, y₁) * Γ x₀ x =
      ∑ x', Γ t x' * cD (y', x') (x, y₁) := by
    intro y' t y₁
    have e := congrFun (congrFun passes (y', t)) (x, y₁)
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    rw [e, Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  ext ⟨y', v⟩ ⟨y'', y⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply,
    codeBlock, of_apply, ComplexRecordData.leftMul]
  calc ∑ t, C.passage a (y', v) (t, y) * ∑ x₀, C.mul t (x₀, y'') * Γ x₀ x
      = ∑ x₀, Γ x₀ x * ∑ t, C.passage a (y', v) (t, y) * C.mul t (x₀, y'') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₀, Γ x₀ x * ∑ y₁, ∑ s, ∑ t, C.passage a (y₁, s) (y'', y) * C.passage a (y', t) (x₀, y₁) *
          C.mul v (t, s) := by
        simp only [laws.passage_mul]
    _ = ∑ y₁, ∑ s, C.passage a (y₁, s) (y'', y) *
          ∑ t, (∑ x₀, C.passage a (y', t) (x₀, y₁) * Γ x₀ x) * C.mul v (t, s) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1),
          fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ y₁, ∑ s, C.passage a (y₁, s) (y'', y) *
          ∑ t, (∑ x', Γ t x' * cD (y', x') (x, y₁)) * C.mul v (t, s) := by
        simp only [hp]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **(Lemma 13.23), the right-free form**: the opened reader conjugated by the passage is
`∑_x' E'_x' ⊗ L(h_x')` with the carried fibres `E'_x' = ∑_x B_(x'x) ρ_x`. -/
theorem carried_of_star (laws : C.Laws) (a : Fin C.letters) {X : Type} [Fintype X] [DecidableEq X]
    (Γ : Matrix (Fin C.rdim) X ℂ) (cD : Matrix (Fin (C.letterDim a) × X) (X × Fin (C.letterDim a)) ℂ)
    (passes : C.passage a * (Γ ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) =
      ((1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ) ⊗ₖ Γ) * cD)
    (ρ : X → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)
    (Θ : Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ)
    (star : Θ * (C.passage a)ᴴ = ∑ x, (C.leftMul (fun t => Γ t x) ⊗ₖ
      (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) * (C.passage a)ᴴ *
        (ρ x ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ))) :
    C.passage a * Θ * (C.passage a)ᴴ = ∑ x', carriedFibre cD ρ x' ⊗ₖ C.leftMul (fun t => Γ t x') := by
  have each : ∀ x, C.passage a * ((C.leftMul (fun t => Γ t x) ⊗ₖ
      (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)) * (C.passage a)ᴴ *
        (ρ x ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ))) =
      ∑ x', (codeBlock cD x' x * ρ x) ⊗ₖ C.leftMul (fun t => Γ t x') := by
    intro x
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, passage_leftMul laws a Γ cD passes x,
      Matrix.mul_assoc _ (C.passage a), laws.passage_unitary_right a, Matrix.mul_one, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, star, Matrix.mul_sum, Finset.sum_congr rfl fun x _ => each x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ext p q
  simp only [carriedFibre, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
