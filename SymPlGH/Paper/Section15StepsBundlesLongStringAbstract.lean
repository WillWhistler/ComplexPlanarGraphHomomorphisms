module

public import SymPlGH.Paper.Section15StepsBundlesLongCore

/-!
# Section 15.11, Lemma 15.56 (vi): the passage through a string beside a Frobenius algebra

The passage `R̃ = (β ⊗ 1)(1 ⊗ K)` of the proof of Lemma 15.43(iv) through a string `U`, for a contraction
`β : H ⊗ E → U ⊗ H` and a map `K : N ⊗ U → E ⊗ N`, read beside a Frobenius algebra `ℛ` (product `m`) that passes every
wire. Beside `ℛ` a map `f : A ⊗ B → C ⊗ D` is `f~ = m_{C,D}^* (f ⊗ 1) m_{A,B}`, with `m_{A,B} : (A ⊗ ℛ) ⊗ (B ⊗ ℛ) →
(A ⊗ B) ⊗ ℛ` the factor `ℛ` of `A` passing `B` and then multiplied with that of `B` (`longMul`).

* `longMul`: `m_{A,B}`; `absPiS β K`: the passage `R̃` in coordinates;
* `RightProductLaw`: the product law of a passage read rightwards;
* `longMul_absPiS`: **`m_{U,HN} (1 ⊗ m_{H,N}) R̃~ (m_{H,N}^* ⊗ 1) = (R̃ ⊗ 1) m_{HN,U}`**, for `β~`, `K~` beside `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Mult

variable {B R : Type} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

/-- **The multiplication beside `ℛ`**: `(A ⊗ ℛ) ⊗ (B ⊗ ℛ) → (A ⊗ B) ⊗ ℛ`, the factor `ℛ` of `A` passes `B` (by `Φ_B`)
and is multiplied with the factor of `B`. -/
def longMul (A : Type) [Fintype A] [DecidableEq A] (ΦB : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix ((A × B) × R) ((A × R) × (B × R)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then ∑ x, ΦB (p.1.2, x) (q.1.2, q.2.1) * m p.2 (x, q.2.2) else 0

/-- **The product law of a passage read rightwards**: `Φ (m ⊗ 1) = (1 ⊗ m)(Φ Φ)`, in coordinates. -/
def RightProductLaw (Φ : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ) : Prop :=
  ∀ (h₃ h₂ : B) (k k' u : R), ∑ s', Φ (h₃, k) (s', h₂) * m s' (k', u) =
    ∑ a, ∑ b, ∑ h₅, m k (a, b) * Φ (h₃, a) (k', h₅) * Φ (h₅, b) (u, h₂)

theorem longMul_apply (A : Type) [Fintype A] [DecidableEq A] (ΦB : Matrix (B × R) (R × B) ℂ)
    (m : Matrix R (R × R) ℂ) (a a' : A) (b b' : B) (r ra rb : R) :
    longMul A ΦB m ((a, b), r) ((a', ra), (b', rb)) =
      if a = a' then ∑ x, ΦB (b, x) (ra, b') * m r (x, rb) else 0 := rfl

theorem sum_unitary_contract (Φ : Matrix (B × R) (R × B) ℂ) (hΦ : Φ * Φᴴ = 1) (a a' : B) (k k' : R) :
    ∑ r, ∑ x, Φ (a, k) (r, x) * star (Φ (a', k') (r, x)) = if a = a' ∧ k = k' then 1 else 0 := by
  have := congrFun (congrFun hΦ (a, k)) (a', k')
  simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using this

theorem sum_coiso_contract (m : Matrix R (R × R) ℂ) (hSp : m * mᴴ = 1) (s s' : R) :
    ∑ x, ∑ y, m s (x, y) * star (m s' (x, y)) = if s = s' then 1 else 0 := by
  have := congrFun (congrFun hSp s) s'
  simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this

end Mult


section Reorder

/-- Sums in the order 5 4 3 1 2. -/
theorem lstr_perm5a {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ d, ∑ c, ∑ a, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ d, ∑ c, ∑ a, ∑ b, f a b c d e = ∑ p : F × D × C × A × B, f p.2.2.2.1 p.2.2.2.2 p.2.2.1 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.2.2.1, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 1 5 2 3 4. -/
theorem lstr_perm5b {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e = ∑ p : A × F × B × C × D, f p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 3 7 8 4 5 6 1 2. -/
theorem lstr_perm8a {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ c, ∑ i, ∑ l, ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ i, ∑ l, ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, f a b c d e g i l = ∑ p : C × I × L × D × F × G × A × B, f p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.1 p.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 3 4 2 1. -/
theorem lstr_perm4a {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ b, ∑ a, f a b c d = ∑ p : C × D × B × A, f p.2.2.2 p.2.2.1 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 5 6 7 8 4 3 1 2. -/
theorem lstr_perm8b {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ e, ∑ g, ∑ i, ∑ l, ∑ d, ∑ c, ∑ a, ∑ b, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ g, ∑ i, ∑ l, ∑ d, ∑ c, ∑ a, ∑ b, f a b c d e g i l = ∑ p : F × G × I × L × D × C × A × B, f p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.2.1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.1, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 3 1 4. -/
theorem lstr_perm4b {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ a, ∑ d, f a b c d = ∑ p : B × C × A × D, f p.2.2.1 p.1 p.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
      invFun := fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 1 4 2 3. -/
theorem lstr_perm4c {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ d, ∑ b, ∑ c, f a b c d = ∑ p : A × D × B × C, f p.1 p.2.2.1 p.2.2.2 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1)
      invFun := fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 3 1. -/
theorem lstr_perm3a {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ a, f a b c = ∑ p : B × C × A, f p.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 3 4 1 2. -/
theorem lstr_perm4d {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ a, ∑ b, f a b c d = ∑ p : C × D × A × B, f p.2.2.1 p.2.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 1 5 6 7 8 2 3 4. -/
theorem lstr_perm8c {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ a, ∑ e, ∑ g, ∑ i, ∑ l, ∑ b, ∑ c, ∑ d, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ e, ∑ g, ∑ i, ∑ l, ∑ b, ∑ c, ∑ d, f a b c d e g i l = ∑ p : A × F × G × I × L × B × C × D, f p.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 5 6 7 1 4 3. -/
theorem lstr_perm7a {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ b, ∑ e, ∑ g, ∑ i, ∑ a, ∑ d, ∑ c, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ e, ∑ g, ∑ i, ∑ a, ∑ d, ∑ c, f a b c d e g i = ∑ p : B × F × G × I × A × D × C, f p.2.2.2.2.1 p.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1, p.2.2.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.1, p.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 1 6 7 8 3 2 4 5. -/
theorem lstr_perm8d {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ a, ∑ g, ∑ i, ∑ l, ∑ c, ∑ b, ∑ d, ∑ e, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ g, ∑ i, ∑ l, ∑ c, ∑ b, ∑ d, ∑ e, f a b c d e g i l = ∑ p : A × G × I × L × C × B × D × F, f p.1 p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 4 2 1 3. -/
theorem lstr_perm4e {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ b, ∑ a, ∑ c, f a b c d = ∑ p : D × B × A × C, f p.2.2.1 p.2.1 p.2.2.2 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.2.1, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.1, p.2.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 5 4 3 6 1. -/
theorem lstr_perm6a {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ b, ∑ e, ∑ d, ∑ c, ∑ g, ∑ a, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ e, ∑ d, ∑ c, ∑ g, ∑ a, f a b c d e g = ∑ p : B × F × D × C × G × A, f p.2.2.2.2.2 p.1 p.2.2.2.1 p.2.2.1 p.2.1 p.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2.2, p.1, p.2.2.2.1, p.2.2.1, p.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


theorem regroupA {S E' Z : Type} [Fintype S] [Fintype E'] [Fintype Z] (g : S → ℂ) (b : E' → ℂ) (c : E' → Z → ℂ)
    (f : S → Z → ℂ) : ∑ s, g s * ∑ e', b e' * ∑ z, c e' z * f s z = ∑ e', ∑ z, b e' * c e' z * ∑ s, g s * f s z := by
  simp only [Finset.mul_sum]
  rw [lstr_perm3a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupB {E' Z N' S' : Type} [Fintype E'] [Fintype Z] [Fintype N'] [Fintype S'] (A : E' → Z → ℂ) (P : Z → ℂ)
    (S : N' → S' → ℂ) (Q : N' → S' → ℂ) :
    (∑ e', ∑ z, A e' z * P z) * (∑ n', ∑ s', S n' s' * Q n' s') =
      ∑ e', ∑ z, ∑ n', ∑ s', A e' z * Q n' s' * (P z * S n' s') := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm4d]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem regroupC {E E' Z N' S' A' U' : Type} [Fintype E] [Fintype E'] [Fintype Z] [Fintype N'] [Fintype S']
    [Fintype A'] [Fintype U'] (b : E' → ℂ) (c : E → E' → Z → ℂ) (k : E → N' → U' → ℂ) (W : U' → S' → ℂ)
    (d : Z → N' → A' → ℂ) (f : A' → S' → ℂ) :
    ∑ e, ∑ e', ∑ z, ∑ n', ∑ s', b e' * c e e' z * (∑ u₄, k e n' u₄ * W u₄ s') * ∑ a, d z n' a * f a s' =
      ∑ e', b e' * ∑ s', ∑ a, f a s' * ∑ u₄, (∑ e, ∑ n', (∑ z, c e e' z * d z n' a) * k e n' u₄) * W u₄ s' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm7a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem regroupD {E' N₅ U₅ K₂ S' A' U₄ Wt : Type} [Fintype E'] [Fintype N₅] [Fintype U₅] [Fintype K₂] [Fintype S']
    [Fintype A'] [Fintype U₄] [Fintype Wt] (b : E' → ℂ) (Kf : E' → N₅ → U₅ → ℂ) (Nf : N₅ → K₂ → ℂ)
    (Uf : U₅ → A' → K₂ → U₄ → ℂ) (f : A' → S' → ℂ) (V : U₄ → Wt → ℂ) (Y : S' → Wt → ℂ) :
    ∑ e', b e' * ∑ s', ∑ a, f a s' * ∑ u₄, (∑ n₅, ∑ u₅, Kf e' n₅ u₅ * ∑ k₂, Nf n₅ k₂ * Uf u₅ a k₂ u₄) *
        ∑ w, V u₄ w * Y s' w =
      ∑ e', b e' * ∑ n₅, ∑ u₅, Kf e' n₅ u₅ * ∑ k₂, Nf n₅ k₂ *
        ∑ a, ∑ s', ∑ u₄, ∑ w, f a s' * Uf u₅ a k₂ u₄ * (V u₄ w * Y s' w) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm8d]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupE {E' N₅ U₅ K₂ S' J : Type} [Fintype E'] [Fintype N₅] [Fintype U₅] [Fintype K₂] [Fintype S']
    [Fintype J] (b : E' → ℂ) (Kf : E' → N₅ → U₅ → ℂ) (Nf : N₅ → K₂ → ℂ) (Uj : U₅ → J → S' → ℂ) (Mj : J → ℂ)
    (Ms : S' → K₂ → ℂ) :
    ∑ e', b e' * ∑ n₅, ∑ u₅, Kf e' n₅ u₅ * ∑ k₂, Nf n₅ k₂ * ∑ s', (∑ j, Uj u₅ j s' * Mj j) * Ms s' k₂ =
      ∑ n₅, ∑ s', (∑ u₅, (∑ e', b e' * Kf e' n₅ u₅) * ∑ j, Uj u₅ j s' * Mj j) * ∑ k₂, Nf n₅ k₂ * Ms s' k₂ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm6a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Sums in the order 5 4 1 2 3. -/
theorem lstr_perm5c {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e = ∑ p : F × D × A × B × C, f p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


end Reorder

section Abstract

variable {U H E N R : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]
  [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq R]

/-- **The passage `R̃ = (β ⊗ 1)(1 ⊗ K)` in coordinates**: `(H ⊗ N) ⊗ U → U ⊗ (H ⊗ N)` for `β : H ⊗ E → U ⊗ H` and
`K : N ⊗ U → E ⊗ N`. -/
def absPiS (β : Matrix (U × H) (H × E) ℂ) (K : Matrix (E × N) (N × U) ℂ) : Matrix (U × (H × N)) ((H × N) × U) ℂ :=
  Matrix.of fun p q => ∑ e, β (p.1, p.2.1) (q.1.1, e) * K (e, p.2.2) (q.1.2, q.2)

/-- The product of `ℛ` through two passages of `N`, reassociated: the leftward multiplication through `N` after the
passage of `ℛ` through it. -/
theorem pair_law (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hRN : RightProductLaw ΦN m) (c : R → ℂ) (n n₁ : N) (r rh rn : R) :
    ∑ n₀, ∑ r₀, (∑ x, (∑ k, c k * ΦN (n, x) (k, n₀)) * m r (x, r₀)) * ∑ y, ΦN (n₀, y) (rh, n₁) * m r₀ (y, rn) =
      ∑ k, c k * ∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (k, rh) := by
  unfold RightProductLaw at hRN
  have e1 : ∀ (k x y : R) (n₀ : N), ∑ r₀, c k * ΦN (n, x) (k, n₀) * m r (x, r₀) * (ΦN (n₀, y) (rh, n₁) * m r₀ (y, rn)) =
      ∑ j, c k * m r (j, rn) * (m j (x, y) * ΦN (n, x) (k, n₀) * ΦN (n₀, y) (rh, n₁)) := by
    intro k x y n₀
    calc _ = c k * ΦN (n, x) (k, n₀) * ΦN (n₀, y) (rh, n₁) * ∑ r₀, m r (x, r₀) * m r₀ (y, rn) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← hAs r x y rn, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = ∑ n₀, ∑ r₀, ∑ y, ∑ x, ∑ k, c k * ΦN (n, x) (k, n₀) * m r (x, r₀) * (ΦN (n₀, y) (rh, n₁) * m r₀ (y, rn)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k, ∑ x, ∑ y, ∑ n₀, ∑ r₀, c k * ΦN (n, x) (k, n₀) * m r (x, r₀) * (ΦN (n₀, y) (rh, n₁) * m r₀ (y, rn)) := by
        rw [lstr_perm5a]
    _ = ∑ k, ∑ x, ∑ y, ∑ n₀, ∑ j, c k * m r (j, rn) * (m j (x, y) * ΦN (n, x) (k, n₀) * ΦN (n₀, y) (rh, n₁)) := by
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun n₀ _ => e1 k x y n₀
    _ = ∑ k, ∑ j, ∑ x, ∑ y, ∑ n₀, c k * m r (j, rn) * (m j (x, y) * ΦN (n, x) (k, n₀) * ΦN (n₀, y) (rh, n₁)) := by
        rw [lstr_perm5b]
    _ = ∑ k, c k * ∑ j, m r (j, rn) * ∑ x, ∑ y, ∑ n₀, m j (x, y) * ΦN (n, x) (k, n₀) * ΦN (n₀, y) (rh, n₁) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ k, c k * ∑ j, m r (j, rn) * ∑ s, ΦN (n, j) (s, n₁) * m s (k, rh) := by
        simp only [hRN]
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The multiplication through `H ⊗ N` after the multiplication through `N`, on entries. -/
theorem longMul_pair_apply (ΦH : Matrix (H × R) (R × H) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hRN : RightProductLaw ΦN m) (u u₁ : U) (h h₁ : H) (n n₁ : N) (r ru rh rn : R) :
    (longMul U (successiveCarrierPassage ΦH ΦN) m * ((1 : Matrix (U × R) (U × R) ℂ) ⊗ₖ longMul H ΦN m))
      ((u, (h, n)), r) ((u₁, ru), ((h₁, rh), (n₁, rn))) =
    if u = u₁ then ∑ k, ΦH (h, k) (ru, h₁) * ∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (k, rh) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, longMul, of_apply, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs
  · exact pair_law ΦN m hAs hRN _ n n₁ r rh rn
  · rfl

/-- **A map beside `ℛ`, on entries**: `f~ = m_{A,B}^* ... ` for `f : C ⊗ D → A ⊗ B`, `f~ = m^* (f ⊗ 1) m`. -/
theorem longTilde_apply {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] (ΦB : Matrix (B × R) (R × B) ℂ) (ΦD : Matrix (D × R) (R × D) ℂ)
    (m : Matrix R (R × R) ℂ) (f : Matrix (A × B) (C × D) ℂ) (a : A) (b : B) (c : C) (d : D) (ra rb rc rd : R) :
    ((longMul A ΦB m)ᴴ * ((f ⊗ₖ (1 : Matrix R R ℂ)) * longMul C ΦD m)) ((a, ra), (b, rb)) ((c, rc), (d, rd)) =
      ∑ b', ∑ r', (∑ x', star (ΦB (b', x') (ra, b)) * star (m r' (x', rb))) *
        ∑ d', f (a, b') (c, d') * ∑ z, ΦD (d', z) (rc, d) * m r' (z, rd) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, longMul, of_apply, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
    apply_ite star, star_zero, star_sum, star_mul',
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Stage one of `longMul_absPiS`: the multiplication through `U ⊗ H` cancels the splitting of `β~`. -/
theorem stepL_core (ΦH : Matrix (H × R) (R × H) ℂ) (hH : ΦH * ΦHᴴ = 1) (m : Matrix R (R × R) ℂ) (hSp : m * mᴴ = 1)
    (h : H) (g : R → ℂ) (Bf : H → R → ℂ) :
    ∑ ru, ∑ h₁, ∑ rh, (∑ k, ΦH (h, k) (ru, h₁) * ∑ s, g s * m s (k, rh)) *
        ∑ h', ∑ r', (∑ x', star (ΦH (h', x') (ru, h₁)) * star (m r' (x', rh))) * Bf h' r' =
      ∑ s, g s * Bf h s := by
  have e1 : ∀ (rh k s : R) (h' : H) (r' x' : R), ∑ ru, ∑ h₁, ΦH (h, k) (ru, h₁) * (g s * m s (k, rh)) *
      (star (ΦH (h', x') (ru, h₁)) * star (m r' (x', rh)) * Bf h' r') =
      g s * m s (k, rh) * (star (m r' (x', rh)) * Bf h' r') * (if h = h' ∧ k = x' then 1 else 0) := by
    intro rh k s h' r' x'
    rw [← sum_unitary_contract ΦH hH h h' k x', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ (s r' : R), ∑ k, ∑ rh, g s * m s (k, rh) * (star (m r' (k, rh)) * Bf h r') =
      g s * Bf h r' * (if s = r' then 1 else 0) := by
    intro s r'
    rw [← sum_coiso_contract m hSp s r', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = ∑ ru, ∑ h₁, ∑ rh, ∑ h', ∑ r', ∑ x', ∑ k, ∑ s, ΦH (h, k) (ru, h₁) * (g s * m s (k, rh)) *
        (star (ΦH (h', x') (ru, h₁)) * star (m r' (x', rh)) * Bf h' r') := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ rh, ∑ k, ∑ s, ∑ h', ∑ r', ∑ x', ∑ ru, ∑ h₁, ΦH (h, k) (ru, h₁) * (g s * m s (k, rh)) *
        (star (ΦH (h', x') (ru, h₁)) * star (m r' (x', rh)) * Bf h' r') := by rw [lstr_perm8a]
    _ = ∑ rh, ∑ k, ∑ s, ∑ h', ∑ r', ∑ x', g s * m s (k, rh) * (star (m r' (x', rh)) * Bf h' r') *
        (if h = h' ∧ k = x' then 1 else 0) :=
        Finset.sum_congr rfl fun rh _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun x' _ =>
            e1 rh k s h' r' x'
    _ = ∑ rh, ∑ k, ∑ s, ∑ r', g s * m s (k, rh) * (star (m r' (k, rh)) * Bf h r') := by
        simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ s, ∑ r', ∑ k, ∑ rh, g s * m s (k, rh) * (star (m r' (k, rh)) * Bf h r') := by rw [lstr_perm4a]
    _ = ∑ s, ∑ r', g s * Bf h r' * (if s = r' then 1 else 0) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r' _ => e2 s r'
    _ = _ := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Stage one**: the multiplication through `U ⊗ (H ⊗ N)` against `β~ ⊗ 1`. -/
theorem longMul_stepL (ΦH : Matrix (H × R) (R × H) ℂ) (ΦE : Matrix (E × R) (R × E) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ)
    (m : Matrix R (R × R) ℂ) (β : Matrix (U × H) (H × E) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) (hH : ΦH * ΦHᴴ = 1) (hRN : RightProductLaw ΦN m) :
    longMul U (successiveCarrierPassage ΦH ΦN) m * ((1 : Matrix (U × R) (U × R) ℂ) ⊗ₖ longMul H ΦN m) *
      (((longMul U ΦH m)ᴴ * ((β ⊗ₖ (1 : Matrix R R ℂ)) * longMul H ΦE m)) ⊗ₖ
        (1 : Matrix (N × R) (N × R) ℂ)).submatrix (Equiv.prodAssoc (U × R) (H × R) (N × R)).symm
        (Equiv.prodAssoc (H × R) (E × R) (N × R)).symm =
    Matrix.of fun (p : (U × (H × N)) × R) (q : (H × R) × ((E × R) × (N × R))) =>
      ∑ s, (∑ j, ΦN (p.1.2.2, j) (s, q.2.2.1) * m p.2 (j, q.2.2.2)) *
        ∑ e', β (p.1.1, p.1.2.1) (q.1.1, e') * ∑ z, ΦE (e', z) (q.1.2, q.2.1.1) * m s (z, q.2.1.2) := by
  ext ⟨⟨u, h, n⟩, r⟩ ⟨⟨h₂, rh₂⟩, ⟨⟨e, re⟩, ⟨n₂, rn₂⟩⟩⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply,
    longMul_pair_apply ΦH ΦN m hAs hRN, longTilde_apply, Prod.mk.injEq, of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact stepL_core ΦH hH m hSp h _ _

/-- The multiplication through `N` against the splitting through `N`: `m_{E,N} m_{E,N}^* = 1`, in the form used in
stage two of `longMul_absPiS`. -/
theorem stepM_split (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) (hN : ΦN * ΦNᴴ = 1) (hRN : RightProductLaw ΦN m) (n n' : N) (r z s' : R) :
    ∑ re, ∑ n₁, ∑ rn, (∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (z, re)) *
      (∑ x₂, star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn))) = ∑ a, ΦN (n, a) (z, n') * m r (a, s') := by
  unfold RightProductLaw at hRN
  have e0 : ∀ (re : R) (n₁ : N) (rn : R), ∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (z, re) =
      ∑ j, m r (j, rn) * ∑ a, ∑ b, ∑ h₅, m j (a, b) * ΦN (n, a) (z, h₅) * ΦN (h₅, b) (re, n₁) := by
    intro re n₁ rn
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← hRN n n₁ j z re, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∀ (j a b : R) (h₅ : N) (x₂ rn : R), ∑ re, ∑ n₁, m r (j, rn) * (m j (a, b) * (ΦN (n, a) (z, h₅) *
      (ΦN (h₅, b) (re, n₁) * (star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn)))))) =
      m r (j, rn) * m j (a, b) * ΦN (n, a) (z, h₅) * star (m s' (x₂, rn)) *
        (if h₅ = n' ∧ b = x₂ then 1 else 0) := by
    intro j a b h₅ x₂ rn
    rw [← sum_unitary_contract ΦN hN h₅ n' b x₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ (a b rn : R), ∑ j, m r (j, rn) * m j (a, b) * ΦN (n, a) (z, n') * star (m s' (b, rn)) =
      ∑ q, ΦN (n, a) (z, n') * m r (a, q) * (m q (b, rn) * star (m s' (b, rn))) := by
    intro a b rn
    calc _ = ΦN (n, a) (z, n') * star (m s' (b, rn)) * ∑ j, m r (j, rn) * m j (a, b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hAs r a b rn, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∀ (a q : R), ∑ b, ∑ rn, ΦN (n, a) (z, n') * m r (a, q) * (m q (b, rn) * star (m s' (b, rn))) =
      ΦN (n, a) (z, n') * m r (a, q) * (if q = s' then 1 else 0) := by
    intro a q
    rw [← sum_coiso_contract m hSp q s', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  calc _ = ∑ re, ∑ n₁, ∑ rn, (∑ j, m r (j, rn) * ∑ a, ∑ b, ∑ h₅, m j (a, b) * ΦN (n, a) (z, h₅) * ΦN (h₅, b) (re, n₁)) *
        (∑ x₂, star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn))) := by simp only [e0]
    _ = ∑ re, ∑ n₁, ∑ rn, ∑ x₂, ∑ j, ∑ a, ∑ b, ∑ h₅, m r (j, rn) * (m j (a, b) * (ΦN (n, a) (z, h₅) *
        (ΦN (h₅, b) (re, n₁) * (star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn)))))) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ a, ∑ b, ∑ h₅, ∑ x₂, ∑ rn, ∑ re, ∑ n₁, m r (j, rn) * (m j (a, b) * (ΦN (n, a) (z, h₅) *
        (ΦN (h₅, b) (re, n₁) * (star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn)))))) := by rw [lstr_perm8b]
    _ = ∑ j, ∑ a, ∑ b, ∑ h₅, ∑ x₂, ∑ rn, m r (j, rn) * m j (a, b) * ΦN (n, a) (z, h₅) * star (m s' (x₂, rn)) *
        (if h₅ = n' ∧ b = x₂ then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun h₅ _ => Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun rn _ =>
            e1 j a b h₅ x₂ rn
    _ = ∑ j, ∑ a, ∑ b, ∑ rn, m r (j, rn) * m j (a, b) * ΦN (n, a) (z, n') * star (m s' (b, rn)) := by
        simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ a, ∑ b, ∑ j, ∑ rn, m r (j, rn) * m j (a, b) * ΦN (n, a) (z, n') * star (m s' (b, rn)) := by
        rw [lstr_perm4b]
    _ = ∑ a, ∑ b, ∑ rn, ∑ j, m r (j, rn) * m j (a, b) * ΦN (n, a) (z, n') * star (m s' (b, rn)) := by
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ rn, ∑ q, ΦN (n, a) (z, n') * m r (a, q) * (m q (b, rn) * star (m s' (b, rn))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun rn _ => e2 a b rn
    _ = ∑ a, ∑ q, ∑ b, ∑ rn, ΦN (n, a) (z, n') * m r (a, q) * (m q (b, rn) * star (m s' (b, rn))) := by
        rw [lstr_perm4c]
    _ = ∑ a, ∑ q, ΦN (n, a) (z, n') * m r (a, q) * (if q = s' then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => e3 a q
    _ = _ := by simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `pair_law` at a single list. -/
theorem pair_law_point (ΦU : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hRU : RightProductLaw ΦU m) (u₅ u₂ : U) (k₂ r rn₂ r₃ : R) :
    ∑ a, ∑ s', ∑ u₄, ∑ w, m r (a, s') * ΦU (u₅, a) (k₂, u₄) * (ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃)) =
      ∑ s, (∑ j, ΦU (u₅, j) (s, u₂) * m r (j, r₃)) * m s (k₂, rn₂) := by
  have h := pair_law ΦU m hAs hRU (fun k => if k = k₂ then 1 else 0) u₅ u₂ r rn₂ r₃
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [← h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [lstr_perm4e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Stage two of `longMul_absPiS`, on entries: the multiplication through `N` cancels the splitting of `K~`, and `K`
carries the passage through `E ⊗ N` to the passage through `N ⊗ U`. -/
theorem stepM_core (ΦE : Matrix (E × R) (R × E) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (m : Matrix R (R × R) ℂ) (β : Matrix (U × H) (H × E) ℂ) (K : Matrix (E × N) (N × U) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) (hN : ΦN * ΦNᴴ = 1) (hRN : RightProductLaw ΦN m) (hRU : RightProductLaw ΦU m)
    (hK : ∀ (e' : E) (n : N) (a rh₃ : R) (n₂ : N) (u₄ : U), ∑ e, ∑ n', (∑ z, ΦE (e', z) (rh₃, e) * ΦN (n, a) (z, n')) *
      K (e, n') (n₂, u₄) = ∑ n₅, ∑ u₅, K (e', n) (n₅, u₅) * ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) * ΦU (u₅, a) (k₂, u₄))
    (r : R) (u : U) (h : H) (n : N) (h₃ : H) (rh₃ : R) (n₂ : N) (rn₂ : R) (u₂ : U) (r₃ : R) :
    ∑ e, ∑ re, ∑ n₁, ∑ rn,
      (∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) *
          ∑ e', β (u, h) (h₃, e') * ∑ z, ΦE (e', z) (rh₃, e) * m s (z, re)) *
        ∑ n', ∑ s', (∑ x₂, star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn))) *
          ∑ u₄, K (e, n') (n₂, u₄) * ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃) =
    ∑ n₅, ∑ s', (∑ u₅, (∑ e', β (u, h) (h₃, e') * K (e', n) (n₅, u₅)) * ∑ j, ΦU (u₅, j) (s', u₂) * m r (j, r₃)) *
      ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) * m s' (k₂, rn₂) := by
  calc _ = ∑ e, ∑ re, ∑ n₁, ∑ rn, ∑ e', ∑ z, ∑ n', ∑ s',
        β (u, h) (h₃, e') * ΦE (e', z) (rh₃, e) *
          (∑ u₄, K (e, n') (n₂, u₄) * ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃)) *
          ((∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (z, re)) *
            ∑ x₂, star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn))) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun re _ => Finset.sum_congr rfl fun n₁ _ =>
          Finset.sum_congr rfl fun rn _ => ?_
        rw [regroupA, regroupB]
    _ = ∑ e, ∑ e', ∑ z, ∑ n', ∑ s', ∑ re, ∑ n₁, ∑ rn,
        β (u, h) (h₃, e') * ΦE (e', z) (rh₃, e) *
          (∑ u₄, K (e, n') (n₂, u₄) * ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃)) *
          ((∑ s, (∑ j, ΦN (n, j) (s, n₁) * m r (j, rn)) * m s (z, re)) *
            ∑ x₂, star (ΦN (n', x₂) (re, n₁)) * star (m s' (x₂, rn))) := by rw [lstr_perm8c]
    _ = ∑ e, ∑ e', ∑ z, ∑ n', ∑ s', β (u, h) (h₃, e') * ΦE (e', z) (rh₃, e) *
          (∑ u₄, K (e, n') (n₂, u₄) * ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃)) *
          ∑ a, ΦN (n, a) (z, n') * m r (a, s') := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun n' _ => Finset.sum_congr rfl fun s' _ => ?_
        simp only [← Finset.mul_sum]
        rw [stepM_split ΦN m hAs hSp hN hRN n n' r z s']
    _ = ∑ e', β (u, h) (h₃, e') * ∑ s', ∑ a, m r (a, s') * ∑ u₄,
          (∑ e, ∑ n', (∑ z, ΦE (e', z) (rh₃, e) * ΦN (n, a) (z, n')) * K (e, n') (n₂, u₄)) *
            ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃) := by rw [regroupC]
    _ = ∑ e', β (u, h) (h₃, e') * ∑ s', ∑ a, m r (a, s') * ∑ u₄,
          (∑ n₅, ∑ u₅, K (e', n) (n₅, u₅) * ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) * ΦU (u₅, a) (k₂, u₄)) *
            ∑ w, ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃) := by simp only [hK]
    _ = ∑ e', β (u, h) (h₃, e') * ∑ n₅, ∑ u₅, K (e', n) (n₅, u₅) * ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) *
          ∑ a, ∑ s', ∑ u₄, ∑ w, m r (a, s') * ΦU (u₅, a) (k₂, u₄) * (ΦU (u₄, w) (rn₂, u₂) * m s' (w, r₃)) := by
        rw [regroupD]
    _ = ∑ e', β (u, h) (h₃, e') * ∑ n₅, ∑ u₅, K (e', n) (n₅, u₅) * ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) *
          ∑ s, (∑ j, ΦU (u₅, j) (s, u₂) * m r (j, r₃)) * m s (k₂, rn₂) := by
        simp only [pair_law_point ΦU m hAs hRU]
    _ = _ := by rw [regroupE]

/-- **Stage two**: `C₁ (1 ⊗ K~) = (R̃ ⊗ 1) m_{HN,U} (m_{H,N} ⊗ 1)`. -/
theorem longMul_stepM (ΦE : Matrix (E × R) (R × E) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (m : Matrix R (R × R) ℂ) (β : Matrix (U × H) (H × E) ℂ) (K : Matrix (E × N) (N × U) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) (hN : ΦN * ΦNᴴ = 1) (hRN : RightProductLaw ΦN m) (hRU : RightProductLaw ΦU m)
    (hK : CommutesPass (successiveCarrierPassage ΦN ΦU) (successiveCarrierPassage ΦE ΦN) K) :
    (Matrix.of fun (p : (U × (H × N)) × R) (q : (H × R) × ((E × R) × (N × R))) =>
      ∑ s, (∑ j, ΦN (p.1.2.2, j) (s, q.2.2.1) * m p.2 (j, q.2.2.2)) *
        ∑ e', β (p.1.1, p.1.2.1) (q.1.1, e') * ∑ z, ΦE (e', z) (q.1.2, q.2.1.1) * m s (z, q.2.1.2)) *
      ((1 : Matrix (H × R) (H × R) ℂ) ⊗ₖ ((longMul E ΦN m)ᴴ * ((K ⊗ₖ (1 : Matrix R R ℂ)) * longMul N ΦU m))).submatrix
        id (Equiv.prodAssoc (H × R) (N × R) (U × R)) =
    (absPiS β K ⊗ₖ (1 : Matrix R R ℂ)) * longMul (H × N) ΦU m *
      (longMul H ΦN m ⊗ₖ (1 : Matrix (U × R) (U × R) ℂ)) := by
  have hK' : ∀ (e' : E) (n : N) (a rh₃ : R) (n₂ : N) (u₄ : U), ∑ e, ∑ n', (∑ z, ΦE (e', z) (rh₃, e) * ΦN (n, a) (z, n')) *
      K (e, n') (n₂, u₄) = ∑ n₅, ∑ u₅, K (e', n) (n₅, u₅) * ∑ k₂, ΦN (n₅, k₂) (rh₃, n₂) * ΦU (u₅, a) (k₂, u₄) := by
    intro e' n a rh₃ n₂ u₄
    have := congrFun (congrFun hK ((e', n), a)) (rh₃, (n₂, u₄))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] at this
    simpa only [Finset.sum_mul] using this
  ext ⟨⟨u, h, n⟩, r⟩ ⟨⟨⟨h₃, rh₃⟩, ⟨n₂, rn₂⟩⟩, ⟨u₂, r₃⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply, id,
    longTilde_apply, Prod.mk.injEq, of_apply, longMul_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, longMul_apply, absPiS, of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact stepM_core ΦE ΦN ΦU m β K hAs hSp hN hRN hRU hK' r u h n h₃ rh₃ n₂ rn₂ u₂ r₃

/-- `R̃ = (β ⊗ 1)(1 ⊗ K)` as a product. -/
theorem absPiS_factor (β : Matrix (U × H) (H × E) ℂ) (K : Matrix (E × N) (N × U) ℂ) :
    absPiS β K = (β ⊗ₖ (1 : Matrix N N ℂ)).submatrix (Equiv.prodAssoc U H N).symm (Equiv.prodAssoc H E N).symm *
      ((1 : Matrix H H ℂ) ⊗ₖ K).submatrix id (Equiv.prodAssoc H N U) := by
  ext ⟨u, h, n⟩ ⟨⟨h', n'⟩, u'⟩
  simp only [absPiS, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, id, kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The multiplication beside `ℛ` is a coisometry**, for a unitary passage and a special product. -/
theorem longMul_coiso (A : Type) [Fintype A] [DecidableEq A] (ΦB : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)
    (hB : ΦB * ΦBᴴ = 1) (hSp : m * mᴴ = 1) : longMul A ΦB m * (longMul A ΦB m)ᴴ = 1 := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, longMul_apply, apply_ite star, star_zero, star_sum,
    star_mul', ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = a'
  · subst ha
    simp only [ite_true, true_and]
    have e : ∀ x y : R, ∑ ra, ∑ b₀, ∑ rb, ΦB (b, x) (ra, b₀) * m r (x, rb) * (star (ΦB (b', y) (ra, b₀)) *
        star (m r' (y, rb))) = (if b = b' ∧ x = y then 1 else 0) * ∑ rb, m r (x, rb) * star (m r' (y, rb)) := by
      intro x y
      rw [← sum_unitary_contract ΦB hB b b' x y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    calc _ = ∑ x, ∑ y, ∑ ra, ∑ b₀, ∑ rb, ΦB (b, x) (ra, b₀) * m r (x, rb) * (star (ΦB (b', y) (ra, b₀)) *
          star (m r' (y, rb))) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [lstr_perm5c]
      _ = _ := by
          simp only [e, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
          rw [sum_coiso_contract m hSp r r']
  · simp [ha]

/-- **The passage through a string beside a Frobenius algebra** (Lemma 15.56, (vi)): for `β~ = m_{U,H}^* (β ⊗ 1) m_{H,E}`
and `K~ = m_{E,N}^* (K ⊗ 1) m_{N,U}`, the passage `R̃~ = (β~ ⊗ 1)(1 ⊗ K~)` read through the multiplications,
`m_{U,HN} (1 ⊗ m_{H,N}) R̃~ (m_{H,N}^* ⊗ 1)`, is `(R̃ ⊗ 1) m_{HN,U}`: the passage beside the identity of `ℛ`, the factor
`ℛ` of `H ⊗ N` passing `U` and multiplied with that of `U`. Here `ℛ` is associative and special, it passes `H` and `N`
unitarily, its passages through `N` and `U` have the product law, and `K` is natural for the passages. -/
theorem longMul_absPiS (β : Matrix (U × H) (H × E) ℂ) (K : Matrix (E × N) (N × U) ℂ) (ΦH : Matrix (H × R) (R × H) ℂ)
    (ΦE : Matrix (E × R) (R × E) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) (hH : ΦH * ΦHᴴ = 1) (hN : ΦN * ΦNᴴ = 1) (hRN : RightProductLaw ΦN m)
    (hRU : RightProductLaw ΦU m)
    (hK : CommutesPass (successiveCarrierPassage ΦN ΦU) (successiveCarrierPassage ΦE ΦN) K) :
    longMul U (successiveCarrierPassage ΦH ΦN) m * ((1 : Matrix (U × R) (U × R) ℂ) ⊗ₖ longMul H ΦN m) *
        absPiS ((longMul U ΦH m)ᴴ * ((β ⊗ₖ (1 : Matrix R R ℂ)) * longMul H ΦE m))
          ((longMul E ΦN m)ᴴ * ((K ⊗ₖ (1 : Matrix R R ℂ)) * longMul N ΦU m)) *
        ((longMul H ΦN m)ᴴ ⊗ₖ (1 : Matrix (U × R) (U × R) ℂ)) =
      (absPiS β K ⊗ₖ (1 : Matrix R R ℂ)) * longMul (H × N) ΦU m := by
  rw [absPiS_factor, ← Matrix.mul_assoc (longMul U (successiveCarrierPassage ΦH ΦN) m *
      ((1 : Matrix (U × R) (U × R) ℂ) ⊗ₖ longMul H ΦN m)), longMul_stepL ΦH ΦE ΦN m β hAs hSp hH hRN,
    longMul_stepM ΦE ΦN ΦU m β K hAs hSp hN hRN hRU hK, Matrix.mul_assoc, ← mul_kronecker_mul,
    longMul_coiso H ΦN m hN hSp, Matrix.mul_one, one_kronecker_one, Matrix.mul_one]

end Abstract

end SymPlGH.Paper.Section15Steps
