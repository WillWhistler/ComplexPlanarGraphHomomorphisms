module

public import SymPlGH.Paper.Section15StepsBundlesLongStringAbstract
public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps

/-!
# Section 15.11, Lemma 15.56 (vi): the insertion and the contraction through `T⁺` beside a Frobenius algebra

The insertion `ι_T = (C ⊗ 1)(1 ⊗ κ)` and the contraction `β_T` through a padded string, for a map
`C : (M ⊗ U) ⊗ H → E` and the cup `κ` of the legs, built beside a Frobenius algebra `ℛ` (the concatenations multiplying
`ℛ`, the cup inserting the coproduct of the unit), are `ι_T` and `β_T` beside `ℛ`.

* `kapTilde`: the cup beside `ℛ`;
* `strIns_tilde_abs`: `(C~ ⊗ 1) κ~ = m_{E,M}^* ((ι_T ⊗ 1) m_{M,U})`.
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

section Reorder2

/-- Sums in the order 5 8 1 2 4 9 6 3 7. -/
theorem lstr_perm9a {A B C D F G I L O : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O]
    (f : A → B → C → D → F → G → I → L → O → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, f a b c d e g i l o = ∑ e, ∑ l, ∑ a, ∑ b, ∑ d, ∑ o, ∑ g, ∑ c, ∑ i, f a b c d e g i l o := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, f a b c d e g i l o = ∑ p : A × B × C × D × F × G × I × L × O, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ l, ∑ a, ∑ b, ∑ d, ∑ o, ∑ g, ∑ c, ∑ i, f a b c d e g i l o = ∑ p : F × L × A × B × D × O × G × C × I, f p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 p.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.1, p.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 3 5 2 1 8 4 6 7. -/
theorem lstr_perm8e {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ c, ∑ e, ∑ b, ∑ a, ∑ l, ∑ d, ∑ g, ∑ i, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ e, ∑ b, ∑ a, ∑ l, ∑ d, ∑ g, ∑ i, f a b c d e g i l = ∑ p : C × F × B × A × L × D × G × I, f p.2.2.2.1 p.2.2.1 p.1 p.2.2.2.2.2.1 p.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.2.1, p.2.1, p.1, p.2.2.2.2.2.2.2, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.1, p.1, p.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 3 4 5 6 7 1. -/
theorem lstr_perm7b {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, f a b c d e g i = ∑ p : B × C × D × F × G × I × A, f p.2.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 4 6 7 3 1 5. -/
theorem lstr_perm7c {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ b, ∑ d, ∑ g, ∑ i, ∑ c, ∑ a, ∑ e, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ g, ∑ i, ∑ c, ∑ a, ∑ e, f a b c d e g i = ∑ p : B × D × G × I × C × A × F, f p.2.2.2.2.2.1 p.1 p.2.2.2.2.1 p.2.1 p.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.2.2.1, p.1, p.2.2.2.2.1)
      invFun := fun p => (p.2.2.2.2.2.1, p.1, p.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 4 5 1 3. -/
theorem lstr_perm5d {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ d, ∑ e, ∑ a, ∑ c, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ e, ∑ a, ∑ c, f a b c d e = ∑ p : B × D × F × A × C, f p.2.2.2.1 p.1 p.2.2.2.2 p.2.1 p.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.1, p.1, p.2.2.2.2, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 4 2 3 1. -/
theorem lstr_perm4f {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ b, ∑ c, ∑ a, f a b c d = ∑ p : D × B × C × A, f p.2.2.2 p.2.1 p.2.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.2.1, p.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


theorem regroupF {Hh Rr Vv E' H' U' : Type} [Fintype Hh] [Fintype Rr] [Fintype Vv] [Fintype E'] [Fintype H']
    [Fintype U'] (a : E' → ℂ) (c1 : E' → Vv → H' → ℂ) (B : Rr → Rr → ℂ) (Ph : H' → Rr → Rr → Hh → ℂ)
    (c2 : Vv → U' → ℂ) (C : Rr → Rr → ℂ) (Pu : U' → Rr → ℂ) (kT : Hh → Rr → ℂ) :
    ∑ h, ∑ rh, (∑ v, ∑ rv, (∑ e', a e' * ∑ h', ∑ r₁, c1 e' v h' * B r₁ rh * Ph h' r₁ rv h) *
        ∑ u', ∑ r₂, c2 v u' * C rv r₂ * Pu u' r₂) * kT h rh =
      ∑ u', ∑ h', (∑ v, (∑ e', a e' * c1 e' v h') * c2 v u') *
        ∑ h, ∑ rh, ∑ rv, ∑ r₁, ∑ r₂, B r₁ rh * Ph h' r₁ rv h * (C rv r₂ * Pu u' r₂) * kT h rh := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm9a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupG {Rr Mm Xx Hh Vv E' U' Yy : Type} [Fintype Rr] [Fintype Mm] [Fintype Xx] [Fintype Hh] [Fintype Vv]
    [Fintype E'] [Fintype U'] [Fintype Yy] (a : E' → ℂ) (c1 : E' → Vv → Hh → ℂ) (c2 : Vv → U' → ℂ)
    (s1 : Mm → Xx → ℂ) (s2 : Rr → Xx → ℂ) (κ : Hh → Mm → ℂ) (Pu : U' → Yy → ℂ) (C' : Rr → Yy → ℂ) :
    ∑ m₀, ∑ r, (∑ x, s1 m₀ x * s2 r x) * ∑ u₃, (∑ h, (∑ v, (∑ e', a e' * c1 e' v h) * c2 v u₃) * κ h m₀) *
        ∑ y, Pu u₃ y * C' r y =
      ∑ u₃, ∑ h, (∑ v, (∑ e', a e' * c1 e' v h) * c2 v u₃) *
        ∑ r, ∑ m₀, ∑ x, ∑ y, s1 m₀ x * s2 r x * κ h m₀ * (Pu u₃ y * C' r y) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm8e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Sums in the order 3 1 2. -/
theorem lstr_perm3b {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ a, ∑ b, f a b c = ∑ p : C × A × B, f p.2.1 p.2.2 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 1 3 4 5 2. -/
theorem lstr_perm5e {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e = ∑ p : A × C × D × F × B, f p.1 p.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 3 4 5 1. -/
theorem lstr_perm5f {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e = ∑ p : B × C × D × F × A, f p.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 4 3 1. -/
theorem lstr_perm4g {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ c, ∑ a, f a b c d = ∑ p : B × D × C × A, f p.2.2.2 p.1 p.2.2.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2, p.2.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.1, p.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 2 3 4 1. -/
theorem lstr_perm4h {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ a, f a b c d = ∑ p : B × C × D × A, f p.2.2.2 p.1 p.2.1 p.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 4 1 2 3. -/
theorem lstr_perm4i {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ a, ∑ b, ∑ c, f a b c d = ∑ p : D × A × B × C, f p.2.1 p.2.2.1 p.2.2.2 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Sums in the order 1 5 8 2 4 9 6 3 7. -/
theorem lstr_perm9b {A B C D F G I L O : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O]
    (f : A → B → C → D → F → G → I → L → O → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, f a b c d e g i l o = ∑ a, ∑ e, ∑ l, ∑ b, ∑ d, ∑ o, ∑ g, ∑ c, ∑ i, f a b c d e g i l o := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, f a b c d e g i l o = ∑ p : A × B × C × D × F × G × I × L × O, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ e, ∑ l, ∑ b, ∑ d, ∑ o, ∑ g, ∑ c, ∑ i, f a b c d e g i l o = ∑ p : A × F × L × B × D × O × G × C × I, f p.1 p.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 p.2.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 6 2 3 5 1 4. -/
theorem lstr_perm6b {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ g, ∑ b, ∑ c, ∑ e, ∑ a, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ g, ∑ b, ∑ c, ∑ e, ∑ a, ∑ d, f a b c d e g = ∑ p : G × B × C × F × A × D, f p.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2.2 p.2.2.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.2.1, p.1, p.2.2.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 5 6 7 1 2 3 4 8. -/
theorem lstr_perm8f {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ e, ∑ g, ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ l, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ g, ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ l, f a b c d e g i l = ∑ p : F × G × I × A × B × C × D × L, f p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.1 p.2.1 p.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 5 6 1 3 2 4. -/
theorem lstr_perm6c {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ e, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f a b c d e g = ∑ p : F × G × A × C × B × D, f p.2.2.1 p.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.2.1, p.2.1, p.2.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 4 6 5 3 1 2 7. -/
theorem lstr_perm7d {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ d, ∑ g, ∑ e, ∑ c, ∑ a, ∑ b, ∑ i, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ g, ∑ e, ∑ c, ∑ a, ∑ b, ∑ i, f a b c d e g i = ∑ p : D × G × F × C × A × B × I, f p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.1 p.1 p.2.2.1 p.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.1, p.1, p.2.1, p.2.2.2.2.2.2)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.1, p.1, p.2.2.1, p.2.1, p.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


theorem regroupH {Mm Rr Vv E' H' U' : Type} [Fintype Mm] [Fintype Rr] [Fintype Vv] [Fintype E'] [Fintype H']
    [Fintype U'] (a : E' → ℂ) (c1 : E' → Vv → H' → ℂ) (B : Rr → ℂ) (Ph : H' → Rr → Rr → ℂ)
    (c2 : Vv → Mm → U' → ℂ) (C : Rr → Rr → ℂ) (Pu : U' → Rr → Rr → ℂ) (kT : Mm → Rr → ℂ) :
    ∑ m₀, ∑ rm₀, (∑ v, ∑ rv, (∑ e', a e' * ∑ h'', ∑ r₁, c1 e' v h'' * B r₁ * Ph h'' r₁ rv) *
        ∑ u', ∑ r₂, c2 v m₀ u' * C rv r₂ * Pu u' r₂ rm₀) * kT m₀ rm₀ =
      ∑ m₀, ∑ u', ∑ h'', (∑ v, (∑ e', a e' * c1 e' v h'') * c2 v m₀ u') *
        ∑ rm₀, ∑ rv, ∑ r₁, ∑ r₂, B r₁ * Ph h'' r₁ rv * (C rv r₂ * Pu u' r₂ rm₀) * kT m₀ rm₀ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm9b]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupI {E' Rr Xx H' Mm Yy : Type} [Fintype E'] [Fintype Rr] [Fintype Xx] [Fintype H'] [Fintype Mm]
    [Fintype Yy] (sE : E' → Xx → ℂ) (s2 : Rr → Xx → ℂ) (P0 : E' → Mm → H' → ℂ) (κ : Mm → ℂ) (Ph : H' → Yy → ℂ)
    (C : Rr → Yy → ℂ) :
    ∑ e₀, ∑ r, (∑ x, sE e₀ x * s2 r x) * ∑ h₄, (∑ m₀, P0 e₀ m₀ h₄ * κ m₀) * ∑ y, Ph h₄ y * C r y =
      ∑ x, ∑ r, ∑ h₄, ∑ m₀, s2 r x * κ m₀ * (∑ y, Ph h₄ y * C r y) * ∑ e₀, sE e₀ x * P0 e₀ m₀ h₄ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm6b]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lstr_regroupJ {Xx Rr H' Mm M₁ U₁ H₁ Yy : Type} [Fintype Xx] [Fintype Rr] [Fintype H'] [Fintype Mm] [Fintype M₁]
    [Fintype U₁] [Fintype H₁] [Fintype Yy] (s2 : Rr → Xx → ℂ) (κ : Mm → ℂ) (Ph : H' → Yy → ℂ) (C : Rr → Yy → ℂ)
    (P : M₁ → U₁ → H₁ → ℂ) (S : Mm → H' → Xx → M₁ → U₁ → H₁ → ℂ) :
    ∑ x, ∑ r, ∑ h₄, ∑ m₀, s2 r x * κ m₀ * (∑ y, Ph h₄ y * C r y) *
        ∑ m₁, ∑ u₁, ∑ h₁, P m₁ u₁ h₁ * S m₀ h₄ x m₁ u₁ h₁ =
      ∑ m₁, ∑ u₁, ∑ h₁, P m₁ u₁ h₁ *
        ∑ x, ∑ r, ∑ h₄, ∑ m₀, s2 r x * κ m₀ * (∑ y, Ph h₄ y * C r y) * S m₀ h₄ x m₁ u₁ h₁ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm8f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupK {Rr M' : Type} [Fintype Rr] [Fintype M'] (T : Rr → Rr → Rr → Rr → ℂ) (κ : M' → ℂ)
    (e : Rr → Rr → ℂ) (sM : M' → Rr → ℂ) :
    ∑ rm₀, ∑ rv, ∑ r₁, ∑ r₂, T rm₀ rv r₁ r₂ * ∑ m', ∑ r₃, κ m' * star (e r₃ rm₀) * star (sM m' r₃) =
      ∑ m', ∑ k₁, κ m' * star (sM m' k₁) * ∑ rm₀, ∑ r₁, ∑ rv, ∑ r₂, star (e k₁ rm₀) * T rm₀ rv r₁ r₂ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm6c]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupL {Xx Rr H' Mm K₁ K₂ Yy : Type} [Fintype Xx] [Fintype Rr] [Fintype H'] [Fintype Mm] [Fintype K₁]
    [Fintype K₂] [Fintype Yy] (s2 : Rr → Xx → ℂ) (κ : Mm → ℂ) (Ph : H' → Yy → ℂ) (C : Rr → Yy → ℂ)
    (A : Mm → K₁ → ℂ) (B : K₁ → K₂ → ℂ) (Cc : H' → Xx → K₂ → ℂ) :
    ∑ x, ∑ r, ∑ h₄, ∑ m₀, s2 r x * κ m₀ * (∑ y, Ph h₄ y * C r y) *
        star (∑ k₂, (∑ k₁, A m₀ k₁ * B k₁ k₂) * Cc h₄ x k₂) =
      ∑ m₀, ∑ k₁, κ m₀ * star (A m₀ k₁) * ∑ k₂, ∑ h₄, ∑ x, ∑ r, ∑ y,
        star (B k₁ k₂) * star (Cc h₄ x k₂) * s2 r x * (Ph h₄ y * C r y) := by
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm7d]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- Sums in the order 3 4 6 7 9 10 8 5 1 2. -/
theorem lstr_perm10a {A B C D F G I L O Q : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O] [Fintype Q]
    (f : A → B → C → D → F → G → I → L → O → Q → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ c, ∑ d, ∑ g, ∑ i, ∑ o, ∑ u, ∑ l, ∑ e, ∑ a, ∑ b, f a b c d e g i l o u := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ p : A × B × C × D × F × G × I × L × O × Q, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ g, ∑ i, ∑ o, ∑ u, ∑ l, ∑ e, ∑ a, ∑ b, f a b c d e g i l o u = ∑ p : C × D × G × I × O × Q × L × F × A × B, f p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.1 p.2.1 p.2.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.1, p.2.2.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.1, p.2.1, p.2.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 4 1 2 5 6 3 7. -/
theorem lstr_perm7e {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ d, ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ i, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ i, f a b c d e g i = ∑ p : D × A × B × F × G × C × I, f p.2.1 p.2.2.1 p.2.2.2.2.2.1 p.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2.2)
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.2.2.1, p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Sums in the order 7 3 4 5 1 6 2. -/
theorem lstr_perm7f {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ i, ∑ c, ∑ d, ∑ e, ∑ a, ∑ g, ∑ b, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ i, ∑ c, ∑ d, ∑ e, ∑ a, ∑ g, ∑ b, f a b c d e g i = ∑ p : I × C × D × F × A × G × B, f p.2.2.2.2.1 p.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.1, p.2.2.2.2.2.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Sums in the order 3 2 1. -/
theorem lstr_perm3c {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ b, ∑ a, f a b c = ∑ p : C × B × A, f p.2.2 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order 5 6 1 2 3 4. -/
theorem lstr_perm6d {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g = ∑ p : F × G × A × B × C × D, f p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


theorem regroupN1 {M2 U2 E1 M1 E2 : Type} [Fintype M2] [Fintype U2] [Fintype E1] [Fintype M1] [Fintype E2]
    (a : E1 → ℂ) (b : M1 → ℂ) (sS : E1 → E2 → ℂ) (i : E2 → M1 → M2 → U2 → ℂ) (sM : M2 → ℂ) (sU : U2 → ℂ) :
    ∑ m'', ∑ u', (∑ e', ∑ m', a e' * b m' * ∑ e'', sS e' e'' * i e'' m' m'' u') * (sM m'' * sU u') =
      ∑ m'', ∑ u', (∑ e'', (∑ e', a e' * sS e' e'') * ∑ m', b m' * i e'' m' m'' u') * (sM m'' * sU u') := by
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [lstr_perm3c]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupN2 {M2 U2 E0 R0 M1 E2 : Type} [Fintype M2] [Fintype U2] [Fintype E0] [Fintype R0] [Fintype M1]
    [Fintype E2] (c : E0 → R0 → ℂ) (g : E0 → R0 → E2 → ℂ) (b : M1 → ℂ) (i : E2 → M1 → M2 → U2 → ℂ) (sM : M2 → ℂ)
    (sU : U2 → ℂ) :
    ∑ m'', ∑ u', (∑ e'', (∑ e₀, ∑ r₀, c e₀ r₀ * g e₀ r₀ e'') * ∑ m', b m' * i e'' m' m'' u') * (sM m'' * sU u') =
      ∑ e₀, ∑ r₀, c e₀ r₀ * ∑ m'', ∑ u', (∑ e'', ∑ m', g e₀ r₀ e'' * b m' * i e'' m' m'' u') * (sM m'' * sU u') := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [lstr_perm6d]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem regroupO {E0 R0 H0 M3 R1 X2 U3 : Type} [Fintype E0] [Fintype R0] [Fintype H0] [Fintype M3] [Fintype R1]
    [Fintype X2] [Fintype U3] (Sf : H0 → E0 → ℂ) (ρf : H0 → R0 → ℂ) (φ : M3 → X2 → R0 → ℂ) (μ : R1 → X2 → ℂ)
    (ιf : E0 → M3 → U3 → ℂ) (W : U3 → R1 → ℂ) :
    ∑ e₀, ∑ r₀, (∑ h, Sf h e₀ * ρf h r₀) * ∑ m₃, ∑ r', (∑ x'', φ m₃ x'' r₀ * μ r' x'') * ∑ u₃, ιf e₀ m₃ u₃ * W u₃ r' =
      ∑ x₀, ∑ m₃, ∑ r', (∑ x'', (∑ k, ρf x₀ k * φ m₃ x'' k) * μ r' x'') * ∑ u₃, (∑ e₀, Sf x₀ e₀ * ιf e₀ m₃ u₃) * W u₃ r' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm7f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- Sums in the order 3 4 2 1. -/
theorem lstr_perm4j {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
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


end Reorder2

section Tilde

variable {M U H V E R : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

/-- **The cup beside `ℛ`**: the coproduct of the unit of `ℛ` beside the cup `κ` of `H ⊗ M`, its first factor carried
back through `M`. -/
def kapTilde (κ : H × M → ℂ) (ΦM : Matrix (M × R) (R × M) ℂ) (m : Matrix R (R × R) ℂ) : (H × R) × (M × R) → ℂ :=
  fun p => ∑ m', ∑ r, κ (p.1.1, m') * star (∑ g, m g (r, p.2.2)) * star (ΦM (m', r) (p.1.2, p.2.1))

/-- The product beside the unit of `ℛ` against the cup of `ℛ`: `∑ m(x, (v, r)) m(v, (r₂, u)) ε(r, r'') =
∑ m^*(q, (x, r'')) m(q, (r₂, u))`. -/
theorem frob_unit_step (m : Matrix R (R × R) ℂ)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0) (x r₂ ru rm₂ : R) :
    ∑ rv, ∑ r, m x (rv, r) * m rv (r₂, ru) * star (∑ g, m g (r, rm₂)) =
      ∑ q, star (m q (x, rm₂)) * m q (r₂, ru) := by
  have e1 : ∀ j : R, ∑ r, m j (ru, r) * star (∑ g, m g (r, rm₂)) = star (m ru (j, rm₂)) := by
    intro j
    simp only [star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hF j rm₂ ru]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = ∑ r, (∑ rv, m x (rv, r) * m rv (r₂, ru)) * star (∑ g, m g (r, rm₂)) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ r, (∑ j, m x (r₂, j) * m j (ru, r)) * star (∑ g, m g (r, rm₂)) := by simp only [hAs x r₂ ru]
    _ = ∑ j, m x (r₂, j) * ∑ r, m j (ru, r) * star (∑ g, m g (r, rm₂)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, m x (r₂, j) * star (m ru (j, rm₂)) := by simp only [e1]
    _ = _ := hF x rm₂ r₂ ru

/-- **The cup beside `ℛ` against the multiplications**, the core identity of `strIns_tilde_abs`. -/
theorem strIns_core (κ : H × M → ℂ) (ΦM : Matrix (M × R) (R × M) ℂ) (ΦH : Matrix (H × R) (R × H) ℂ)
    (ΦU : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ)
    (hκ : ∀ (h' : H) (k a : R) (m' : M), ∑ h, ΦH (h', k) (a, h) * κ (h, m') =
      ∑ m₀, star (ΦM (m₀, a) (k, m')) * κ (h', m₀))
    (hLM : ∀ (ra : R) (n n₂ : M) (y z : R), ∑ x, star (ΦM (n₂, x) (ra, n)) * m x (y, z) =
      ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (ΦM (n₂, y) (a, n₄)) * star (ΦM (n₄, z) (b, n)))
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (u' : U) (h' : H) (re rm₂ ru rm : R) (m₂ : M) (u : U) :
    ∑ h, ∑ rh, ∑ rv, ∑ r₁, ∑ r₂, m re (r₁, rh) * ΦH (h', r₁) (rv, h) * (m rv (r₂, ru) * ΦU (u', r₂) (rm, u)) *
        kapTilde κ ΦM m ((h, rh), (m₂, rm₂)) =
      ∑ r, ∑ m₀, ∑ x, ∑ y, star (ΦM (m₀, x) (re, m₂)) * star (m r (x, rm₂)) * κ (h', m₀) *
        (ΦU (u', y) (rm, u) * m r (y, ru)) := by
  have e1 : ∀ (rh rv r₁ r₂ : R) (m' : M) (r : R), ∑ h, m re (r₁, rh) * (ΦH (h', r₁) (rv, h) * (m rv (r₂, ru) *
      (ΦU (u', r₂) (rm, u) * (κ (h, m') * (star (∑ g, m g (r, rm₂)) * star (ΦM (m', r) (rh, m₂))))))) =
      ∑ m₀, m re (r₁, rh) * (m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) * (star (∑ g, m g (r, rm₂)) *
        (star (ΦM (m', r) (rh, m₂)) * (star (ΦM (m₀, rv) (r₁, m')) * κ (h', m₀)))))) := by
    intro rh rv r₁ r₂ m' r
    calc _ = m re (r₁, rh) * m rv (r₂, ru) * ΦU (u', r₂) (rm, u) * star (∑ g, m g (r, rm₂)) *
          star (ΦM (m', r) (rh, m₂)) * ∑ h, ΦH (h', r₁) (rv, h) * κ (h, m') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hκ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ (rv r₂ r : R) (m₀ : M), ∑ r₁, ∑ rh, ∑ m', m re (r₁, rh) * (m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) *
      (star (∑ g, m g (r, rm₂)) * (star (ΦM (m', r) (rh, m₂)) * (star (ΦM (m₀, rv) (r₁, m')) * κ (h', m₀)))))) =
      ∑ x, m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) * (star (∑ g, m g (r, rm₂)) * (κ (h', m₀) *
        (star (ΦM (m₀, x) (re, m₂)) * m x (rv, r))))) := by
    intro rv r₂ r m₀
    calc _ = m rv (r₂, ru) * ΦU (u', r₂) (rm, u) * star (∑ g, m g (r, rm₂)) * κ (h', m₀) *
          ∑ r₁, ∑ rh, ∑ m', m re (r₁, rh) * star (ΦM (m₀, rv) (r₁, m')) * star (ΦM (m', r) (rh, m₂)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
      _ = _ := by
          rw [← hLM re m₂ m₀ rv r, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∀ (r₂ : R) (m₀ : M) (x : R), ∑ rv, ∑ r, m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) *
      (star (∑ g, m g (r, rm₂)) * (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) * m x (rv, r))))) =
      ∑ q, ΦU (u', r₂) (rm, u) * (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) *
        (star (m q (x, rm₂)) * m q (r₂, ru)))) := by
    intro r₂ m₀ x
    calc _ = ΦU (u', r₂) (rm, u) * κ (h', m₀) * star (ΦM (m₀, x) (re, m₂)) *
          ∑ rv, ∑ r, m x (rv, r) * m rv (r₂, ru) * star (∑ g, m g (r, rm₂)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [frob_unit_step m hAs hF hU x r₂ ru rm₂, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = ∑ h, ∑ rh, ∑ rv, ∑ r₁, ∑ r₂, ∑ m', ∑ r, m re (r₁, rh) * (ΦH (h', r₁) (rv, h) * (m rv (r₂, ru) *
        (ΦU (u', r₂) (rm, u) * (κ (h, m') * (star (∑ g, m g (r, rm₂)) * star (ΦM (m', r) (rh, m₂))))))) := by
        simp only [kapTilde, Finset.mul_sum, mul_assoc]
    _ = ∑ rh, ∑ rv, ∑ r₁, ∑ r₂, ∑ m', ∑ r, ∑ h, m re (r₁, rh) * (ΦH (h', r₁) (rv, h) * (m rv (r₂, ru) *
        (ΦU (u', r₂) (rm, u) * (κ (h, m') * (star (∑ g, m g (r, rm₂)) * star (ΦM (m', r) (rh, m₂))))))) := by
        rw [lstr_perm7b]
    _ = ∑ rh, ∑ rv, ∑ r₁, ∑ r₂, ∑ m', ∑ r, ∑ m₀, m re (r₁, rh) * (m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) *
        (star (∑ g, m g (r, rm₂)) * (star (ΦM (m', r) (rh, m₂)) * (star (ΦM (m₀, rv) (r₁, m')) * κ (h', m₀)))))) :=
        Finset.sum_congr rfl fun rh _ => Finset.sum_congr rfl fun rv _ => Finset.sum_congr rfl fun r₁ _ =>
          Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun r _ =>
            e1 rh rv r₁ r₂ m' r
    _ = ∑ rv, ∑ r₂, ∑ r, ∑ m₀, ∑ r₁, ∑ rh, ∑ m', m re (r₁, rh) * (m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) *
        (star (∑ g, m g (r, rm₂)) * (star (ΦM (m', r) (rh, m₂)) * (star (ΦM (m₀, rv) (r₁, m')) * κ (h', m₀)))))) := by
        rw [lstr_perm7c]
    _ = ∑ rv, ∑ r₂, ∑ r, ∑ m₀, ∑ x, m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) * (star (∑ g, m g (r, rm₂)) *
        (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) * m x (rv, r))))) :=
        Finset.sum_congr rfl fun rv _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun m₀ _ => e2 rv r₂ r m₀
    _ = ∑ r₂, ∑ m₀, ∑ x, ∑ rv, ∑ r, m rv (r₂, ru) * (ΦU (u', r₂) (rm, u) * (star (∑ g, m g (r, rm₂)) *
        (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) * m x (rv, r))))) := by rw [lstr_perm5d]
    _ = ∑ r₂, ∑ m₀, ∑ x, ∑ q, ΦU (u', r₂) (rm, u) * (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) *
        (star (m q (x, rm₂)) * m q (r₂, ru)))) :=
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun x _ => e3 r₂ m₀ x
    _ = ∑ q, ∑ m₀, ∑ x, ∑ r₂, ΦU (u', r₂) (rm, u) * (κ (h', m₀) * (star (ΦM (m₀, x) (re, m₂)) *
        (star (m q (x, rm₂)) * m q (r₂, ru)))) := by rw [lstr_perm4f]
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion through `T⁺` beside `ℛ`** (Lemma 15.56, (vi)): for `ι = (C ⊗ 1) κ` with `C = ret ε (ε' ⊗ 1)`, the
insertion built beside `ℛ` from the concatenations beside `ℛ` and the cup beside `ℛ` is `m_{E,M}^* (ι ⊗ 1) m_{M,U}`. -/
theorem strIns_tilde_abs (cat2 : Matrix V (M × U) ℂ) (cat1 : Matrix E (V × H) ℂ) (ret : Matrix E E ℂ)
    (κ : H × M → ℂ) (ΦM : Matrix (M × R) (R × M) ℂ) (ΦH : Matrix (H × R) (R × H) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (m : Matrix R (R × R) ℂ)
    (hκ : ∀ (h' : H) (k a : R) (m' : M), ∑ h, ΦH (h', k) (a, h) * κ (h, m') =
      ∑ m₀, star (ΦM (m₀, a) (k, m')) * κ (h', m₀))
    (hLM : ∀ (ra : R) (n n₂ : M) (y z : R), ∑ x, star (ΦM (n₂, x) (ra, n)) * m x (y, z) =
      ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (ΦM (n₂, y) (a, n₄)) * star (ΦM (n₄, z) (b, n)))
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0) :
    (((ret ⊗ₖ (1 : Matrix R R ℂ)) * tilde2 cat1 ΦH m * (tilde2 cat2 ΦU m ⊗ₖ (1 : Matrix (H × R) (H × R) ℂ))) ⊗ₖ
        (1 : Matrix (M × R) (M × R) ℂ)) * kapInsW (Z := (M × R) × (U × R)) (kapTilde κ ΦM m) =
      (longMul E ΦM m)ᴴ * (((((ret * cat1 * (cat2 ⊗ₖ (1 : Matrix H H ℂ))) ⊗ₖ (1 : Matrix M M ℂ)) *
        kapInsW (Z := M × U) κ) ⊗ₖ (1 : Matrix R R ℂ)) * longMul M ΦU m) := by
  ext ⟨⟨e, re⟩, ⟨m₂, rm₂⟩⟩ ⟨⟨mm, rm⟩, ⟨u, ru⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, kapInsW, of_apply, tilde2,
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, Prod.mk.injEq, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, conjTranspose_apply,
    longMul_apply, apply_ite star, star_zero, star_sum, star_mul']
  rw [regroupF, regroupG]
  exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun h' _ => by
    rw [strIns_core κ ΦM ΦH ΦU m hκ hLM hAs hF hU u' h' re rm₂ ru rm m₂ u]

section Cap

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cap of `ℛ` is natural for a passage** with the product law, unitary and with the counit invariant:
`∑_b ε^*(k₁ b) Φ((y₁, r₂), (b, y)) = ∑_{k₂} Φ^*((y, k₂), (k₁, y₁)) ε^*(k₂ r₂)`, `ε(a b) = ∑_g m(g, (a, b))`. -/
theorem cap_natural (Φ : Matrix (Y × R) (R × Y) ℂ) (m : Matrix R (R × R) ℂ) (hR : RightProductLaw Φ m)
    (hu : Φ * Φᴴ = 1) (hC : ∀ (h₃ : Y) (s' : R) (h₂ : Y), ∑ k, Φ (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (k₁ : R) (y₁ : Y) (r₂ : R) (y : Y) :
    ∑ b, star (∑ g, m g (k₁, b)) * Φ (y₁, r₂) (b, y) = ∑ k₂, star (Φ (y, k₂) (k₁, y₁)) * star (∑ g, m g (k₂, r₂)) := by
  unfold RightProductLaw at hR
  have s1 : ∀ (h₃ h₂ : Y) (k' u : R), (if h₃ = h₂ then 1 else 0) * ∑ g, m g (k', u) =
      ∑ a, ∑ b, ∑ h₅, (∑ g, m g (a, b)) * Φ (h₃, a) (k', h₅) * Φ (h₅, b) (u, h₂) := by
    intro h₃ h₂ k' u
    have e := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hR h₃ h₂ k k' u
    rw [Finset.sum_comm] at e
    simp only [← Finset.sum_mul, hC] at e
    rw [Finset.mul_sum, e]
    simp only [Finset.sum_mul]
    rw [lstr_perm4h]
  have hU2 : ∀ (h₅ h₂' : Y) (b b' : R), ∑ u, ∑ h₂, Φ (h₅, b) (u, h₂) * star (Φ (h₂', b') (u, h₂)) =
      if h₅ = h₂' ∧ b = b' then 1 else 0 := fun h₅ h₂' b b' => sum_unitary_contract Φ hu h₅ h₂' b b'
  have s2 : ∑ u, (∑ g, m g (k₁, u)) * star (Φ (y₁, r₂) (u, y)) = ∑ a, (∑ g, m g (a, r₂)) * Φ (y, a) (k₁, y₁) := by
    calc _ = ∑ u, ∑ h₂, (if y = h₂ then 1 else 0) * (∑ g, m g (k₁, u)) * star (Φ (y₁, r₂) (u, h₂)) := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = ∑ u, ∑ h₂, ∑ a, ∑ b, ∑ h₅, (∑ g, m g (a, b)) * Φ (y, a) (k₁, h₅) *
            (Φ (h₅, b) (u, h₂) * star (Φ (y₁, r₂) (u, h₂))) := by
          simp only [s1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = ∑ a, ∑ b, ∑ h₅, (∑ g, m g (a, b)) * Φ (y, a) (k₁, h₅) *
            ∑ u, ∑ h₂, Φ (h₅, b) (u, h₂) * star (Φ (y₁, r₂) (u, h₂)) := by
          simp only [Finset.mul_sum]
          rw [lstr_perm5f, lstr_perm5f]
      _ = _ := by
          simp only [hU2, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
            Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have s3 := congrArg star s2
  simp only [star_sum, star_mul', star_star] at s3
  simp only [star_sum] at s3 ⊢
  rw [show (∑ b, (∑ x, star (m x (k₁, b))) * Φ (y₁, r₂) (b, y)) = ∑ u, (∑ x, star (m x (k₁, u))) * Φ (y₁, r₂) (u, y)
    from rfl, s3]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Cap

/-- The mirrored Frobenius law, the adjoint of `hF`. -/
theorem frob_mirror (m : Matrix R (R × R) ℂ)
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (x x' y' y : R) : ∑ b, star (m x (x', b)) * m y' (b, y) = ∑ c, star (m c (x', y')) * m c (x, y) := by
  have := congrArg star (hF x y x' y')
  simp only [star_sum, star_mul', star_star] at this
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The cap against a product: `∑_{r₂} ε^*(k r₂) m(v, (r₂, u)) = m^*(u, (k, v))`. -/
theorem cap_mul (m : Matrix R (R × R) ℂ)
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU' : ∀ z y : R, ∑ x, m z (x, y) = if z = y then 1 else 0) (k rv ru : R) :
    ∑ r₂, star (∑ g, m g (k, r₂)) * m rv (r₂, ru) = star (m ru (k, rv)) := by
  simp only [star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [frob_mirror m hF]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hU', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The contraction core: the cap through a string `H` against the multiplications. -/
theorem strCon_Kred (ΦH : Matrix (H × R) (R × H) ℂ) (m : Matrix R (R × R) ℂ) (hRH : RightProductLaw ΦH m)
    (huH : ΦH * ΦHᴴ = 1) (hCH : ∀ (h₃ : H) (s' : R) (h₂ : H), ∑ k, ΦH (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU' : ∀ z y : R, ∑ x, m z (x, y) = if z = y then 1 else 0) (h₁ h' : H) (k₂ re rh' ru : R) :
    ∑ r₁, ∑ rv, ∑ r₂, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru)) =
      ∑ h₄, ∑ x, ∑ r, ∑ y, star (ΦH (h₄, x) (k₂, h₁)) * star (m r (x, re)) * (ΦH (h₄, y) (ru, h') * m r (y, rh')) := by
  have hR := hRH
  unfold RightProductLaw at hR
  have ea : ∀ r₁ r₂ : R, ∑ rv, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru)) =
      ∑ a, ∑ b, ∑ h₅, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * (m r₁ (a, b) *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) := by
    intro r₁ r₂
    calc _ = star (∑ g, m g (k₂, r₂)) * m re (r₁, rh') * ∑ rv, ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [hR h₁ h' r₁ r₂ ru]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
  have eb : ∀ (r₂ a b : R) (h₅ : H), ∑ r₁, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * (m r₁ (a, b) *
      (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) =
      ∑ j, star (∑ g, m g (k₂, r₂)) * (m re (a, j) * (m j (b, rh') * (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) := by
    intro r₂ a b h₅
    calc _ = star (∑ g, m g (k₂, r₂)) * (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')) *
          ∑ r₁, m re (r₁, rh') * m r₁ (a, b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hAs re a b rh', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have ec : ∀ (a b : R) (h₅ : H) (j : R), ∑ r₂, star (∑ g, m g (k₂, r₂)) * (m re (a, j) * (m j (b, rh') *
      (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) =
      ∑ k₃, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (∑ g, m g (k₃, a)) * (m re (a, j) * (m j (b, rh') *
        ΦH (h₅, b) (ru, h')))) := by
    intro a b h₅ j
    calc _ = m re (a, j) * m j (b, rh') * ΦH (h₅, b) (ru, h') *
          ∑ r₂, star (∑ g, m g (k₂, r₂)) * ΦH (h₁, a) (r₂, h₅) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [cap_natural ΦH m hRH huH hCH k₂ h₁ a h₅, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have ed : ∀ (b : R) (h₅ : H) (j k₃ : R), ∑ a, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (∑ g, m g (k₃, a)) *
      (m re (a, j) * (m j (b, rh') * ΦH (h₅, b) (ru, h')))) =
      star (ΦH (h₅, k₃) (k₂, h₁)) * (star (m j (k₃, re)) * (m j (b, rh') * ΦH (h₅, b) (ru, h'))) := by
    intro b h₅ j k₃
    calc _ = star (ΦH (h₅, k₃) (k₂, h₁)) * (m j (b, rh') * ΦH (h₅, b) (ru, h')) *
          ∑ a, star (∑ g, m g (k₃, a)) * m re (a, j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [cap_mul m hF hU' k₃ re j]; ring
  calc _ = ∑ r₁, ∑ r₂, ∑ rv, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r₁, ∑ r₂, ∑ a, ∑ b, ∑ h₅, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * (m r₁ (a, b) *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) :=
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ea r₁ r₂
    _ = ∑ r₂, ∑ r₁, ∑ a, ∑ b, ∑ h₅, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * (m r₁ (a, b) *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) := Finset.sum_comm
    _ = ∑ r₂, ∑ a, ∑ b, ∑ h₅, ∑ r₁, star (∑ g, m g (k₂, r₂)) * (m re (r₁, rh') * (m r₁ (a, b) *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) := by rw [lstr_perm5e]
    _ = ∑ r₂, ∑ a, ∑ b, ∑ h₅, ∑ j, star (∑ g, m g (k₂, r₂)) * (m re (a, j) * (m j (b, rh') *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) :=
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun h₅ _ => eb r₂ a b h₅
    _ = ∑ a, ∑ b, ∑ h₅, ∑ j, ∑ r₂, star (∑ g, m g (k₂, r₂)) * (m re (a, j) * (m j (b, rh') *
        (ΦH (h₁, a) (r₂, h₅) * ΦH (h₅, b) (ru, h')))) := by rw [lstr_perm5f]
    _ = ∑ a, ∑ b, ∑ h₅, ∑ j, ∑ k₃, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (∑ g, m g (k₃, a)) * (m re (a, j) *
        (m j (b, rh') * ΦH (h₅, b) (ru, h')))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h₅ _ =>
          Finset.sum_congr rfl fun j _ => ec a b h₅ j
    _ = ∑ b, ∑ h₅, ∑ j, ∑ k₃, ∑ a, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (∑ g, m g (k₃, a)) * (m re (a, j) *
        (m j (b, rh') * ΦH (h₅, b) (ru, h')))) := by rw [lstr_perm5f]
    _ = ∑ b, ∑ h₅, ∑ j, ∑ k₃, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (m j (k₃, re)) * (m j (b, rh') *
        ΦH (h₅, b) (ru, h'))) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h₅ _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k₃ _ => ed b h₅ j k₃
    _ = ∑ h₅, ∑ k₃, ∑ j, ∑ b, star (ΦH (h₅, k₃) (k₂, h₁)) * (star (m j (k₃, re)) * (m j (b, rh') *
        ΦH (h₅, b) (ru, h'))) := by rw [lstr_perm4g]
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

/-- The contraction core with the passage through `U`. -/
theorem strCon_core (ΦH : Matrix (H × R) (R × H) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ)
    (hRH : RightProductLaw ΦH m) (huH : ΦH * ΦHᴴ = 1)
    (hCH : ∀ (h₃ : H) (s' : R) (h₂ : H), ∑ k, ΦH (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (hRU : RightProductLaw ΦU m) (huU : ΦU * ΦUᴴ = 1)
    (hCU : ∀ (h₃ : U) (s' : R) (h₂ : U), ∑ k, ΦU (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU' : ∀ z y : R, ∑ x, m z (x, y) = if z = y then 1 else 0) (h₁ h' : H) (u₁ u : U) (k₁ re rh' ru : R) :
    ∑ rm₀, ∑ r₁, ∑ rv, ∑ r₂, star (∑ g, m g (k₁, rm₀)) *
        (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * (m rv (r₂, ru) * ΦU (u₁, r₂) (rm₀, u))) =
      ∑ k₂, ∑ h₄, ∑ x, ∑ r, ∑ y, star (ΦU (u, k₂) (k₁, u₁)) * star (ΦH (h₄, x) (k₂, h₁)) * star (m r (x, re)) *
        (ΦH (h₄, y) (ru, h') * m r (y, rh')) := by
  have e1 : ∀ r₁ rv r₂ : R, ∑ rm₀, star (∑ g, m g (k₁, rm₀)) *
      (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * (m rv (r₂, ru) * ΦU (u₁, r₂) (rm₀, u))) =
      ∑ k₂, star (ΦU (u, k₂) (k₁, u₁)) * (star (∑ g, m g (k₂, r₂)) *
        (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru))) := by
    intro r₁ rv r₂
    calc _ = m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru) *
          ∑ rm₀, star (∑ g, m g (k₁, rm₀)) * ΦU (u₁, r₂) (rm₀, u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [cap_natural ΦU m hRU huU hCU k₁ u₁ r₂ u, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = ∑ r₁, ∑ rv, ∑ r₂, ∑ rm₀, star (∑ g, m g (k₁, rm₀)) *
        (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * (m rv (r₂, ru) * ΦU (u₁, r₂) (rm₀, u))) := by rw [lstr_perm4h]
    _ = ∑ r₁, ∑ rv, ∑ r₂, ∑ k₂, star (ΦU (u, k₂) (k₁, u₁)) * (star (∑ g, m g (k₂, r₂)) *
        (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru))) :=
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun rv _ => Finset.sum_congr rfl fun r₂ _ => e1 r₁ rv r₂
    _ = ∑ k₂, ∑ r₁, ∑ rv, ∑ r₂, star (ΦU (u, k₂) (k₁, u₁)) * (star (∑ g, m g (k₂, r₂)) *
        (m re (r₁, rh') * ΦH (h₁, r₁) (rv, h') * m rv (r₂, ru))) := by rw [lstr_perm4i]
    _ = ∑ k₂, star (ΦU (u, k₂) (k₁, u₁)) * ∑ h₄, ∑ x, ∑ r, ∑ y, star (ΦH (h₄, x) (k₂, h₁)) * star (m r (x, re)) *
        (ΦH (h₄, y) (ru, h') * m r (y, rh')) := by
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← strCon_Kred ΦH m hRH huH hCH hAs hF hU' h₁ h' k₂ re rh' ru]
        simp only [Finset.mul_sum]
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion of the cup on the left through `T⁺` beside `ℛ`** (Lemma 15.56, (vi)): for
`β_T^* = (1 ⊗ C) κ` (the cup inserted on the left, `C = ret ε (ε' ⊗ 1)`), the map built beside `ℛ` from the
concatenations and the cup beside `ℛ` is `m_{H,E}^* (β_T^* ⊗ 1) m_{U,H}`. -/
theorem strInsL_tilde_abs (cat2 : Matrix V (M × U) ℂ) (cat1 : Matrix E (V × H) ℂ) (ret : Matrix E E ℂ)
    (κ : H × M → ℂ) (ΦM : Matrix (M × R) (R × M) ℂ) (ΦH : Matrix (H × R) (R × H) ℂ) (ΦU : Matrix (U × R) (R × U) ℂ)
    (ΦE : Matrix (E × R) (R × E) ℂ) (m : Matrix R (R × R) ℂ)
    (hP : ∀ (e : E) (x r₀ : R) (m₀ : M) (u : U) (h₄ : H),
      ∑ e₀, star (ΦE (e₀, x) (r₀, e)) * ∑ v, (∑ e', ret e₀ e' * cat1 e' (v, h₄)) * cat2 v (m₀, u) =
        ∑ m₁, ∑ u₁, ∑ h₁, (∑ v, (∑ e', ret e e' * cat1 e' (v, h₁)) * cat2 v (m₁, u₁)) *
          star (∑ k₂, (∑ k₁, ΦM (m₀, k₁) (r₀, m₁) * ΦU (u, k₂) (k₁, u₁)) * ΦH (h₄, x) (k₂, h₁)))
    (hRH : RightProductLaw ΦH m) (huH : ΦH * ΦHᴴ = 1)
    (hCH : ∀ (h₃ : H) (s' : R) (h₂ : H), ∑ k, ΦH (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (hRU : RightProductLaw ΦU m) (huU : ΦU * ΦUᴴ = 1)
    (hCU : ∀ (h₃ : U) (s' : R) (h₂ : U), ∑ k, ΦU (h₃, k) (s', h₂) = if h₃ = h₂ then 1 else 0)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hU' : ∀ z y : R, ∑ x, m z (x, y) = if z = y then 1 else 0) :
    ((1 : Matrix (H × R) (H × R) ℂ) ⊗ₖ ((ret ⊗ₖ (1 : Matrix R R ℂ)) * tilde2 cat1 ΦH m *
        (tilde2 cat2 ΦU m ⊗ₖ (1 : Matrix (H × R) (H × R) ℂ)))) *
        kapInsL (V := U × R) (H' := H × R) (kapTilde κ ΦM m) =
      (longMul H ΦE m)ᴴ * (((((1 : Matrix H H ℂ) ⊗ₖ (ret * cat1 * (cat2 ⊗ₖ (1 : Matrix H H ℂ)))) *
        kapInsL (V := U) (H' := H) κ) ⊗ₖ (1 : Matrix R R ℂ)) * longMul U ΦH m) := by
  ext ⟨⟨h₀, r₀⟩, ⟨e, re⟩⟩ ⟨⟨u, ru⟩, ⟨h', rh'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, kapInsL, of_apply, tilde2,
    conjTranspose_apply, longMul_apply, apply_ite star, star_zero, star_sum, star_mul',
    ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, Prod.mk.injEq, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [regroupH, regroupI]
  simp only [hP]
  rw [lstr_regroupJ]
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun h₁ _ => ?_
  congr 1
  simp only [kapTilde]
  rw [regroupK, regroupL]
  exact Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k₁ _ => by
    rw [strCon_core ΦH ΦU m hRH huH hCH hRU huU hCU hAs hF hU' h₁ h' u₁ u k₁ re rh' ru]

end Tilde

section Conj

variable {U H E N R U' H' E' N' : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype E]
  [DecidableEq E] [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq R] [Fintype U'] [DecidableEq U'] [Fintype H']
  [DecidableEq H'] [Fintype E'] [DecidableEq E'] [Fintype N'] [DecidableEq N']

/-- **The passage `R̃` read through unitaries on its wires**: conjugating `(β ⊗ 1)(1 ⊗ K)` by `Γ_U`, `Γ_H`, `Γ_N` is the
same construction from the conjugates of `β` and `K`, `Γ_E` (an isometry) inserted on the wire between them. -/
theorem absPiS_conj (ΓU : Matrix (U × R) U' ℂ) (Γh : Matrix (H × R) H' ℂ) (ΓN : Matrix (N × R) N' ℂ)
    (ΓE : Matrix (E × R) E' ℂ) (hE : ΓEᴴ * ΓE = 1) (β' : Matrix (U' × H') (H' × E') ℂ)
    (K' : Matrix (E' × N') (N' × U') ℂ) :
    (ΓU ⊗ₖ (Γh ⊗ₖ ΓN)) * absPiS β' K' * ((Γh ⊗ₖ ΓN) ⊗ₖ ΓU)ᴴ =
      absPiS ((ΓU ⊗ₖ Γh) * β' * (Γh ⊗ₖ ΓE)ᴴ) ((ΓE ⊗ₖ ΓN) * K' * (ΓN ⊗ₖ ΓU)ᴴ) := by
  have hE' : ∀ e' e'' : E', ∑ e, ∑ r, star (ΓE (e, r) e') * ΓE (e, r) e'' = if e' = e'' then 1 else 0 := by
    intro e' e''
    have := congrFun (congrFun hE e') e''
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  ext ⟨⟨u, ru⟩, ⟨⟨h, rh⟩, ⟨n, rn⟩⟩⟩ ⟨⟨⟨h₂, rh₂⟩, ⟨n₂, rn₂⟩⟩, ⟨u₂, ru₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, absPiS, of_apply, conjTranspose_apply, star_mul',
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_rhs => rw [lstr_perm10a]
  have e1 : ∀ (n'' : N') (u'' : U') (n' : N') (h'' : H') (u' : U') (h' : H') (e' e'' : E'),
      ∑ e, ∑ r, ΓU (u, ru) u' * (Γh (h, rh) h' * (β' (u', h') (h'', e') * (star (Γh (h₂, rh₂) h'') *
        (star (ΓE (e, r) e') * (ΓE (e, r) e'' * (ΓN (n, rn) n' * (K' (e'', n') (n'', u'') *
          (star (ΓN (n₂, rn₂) n'') * star (ΓU (u₂, ru₂) u''))))))))) =
      ΓU (u, ru) u' * (Γh (h, rh) h' * (β' (u', h') (h'', e') * (star (Γh (h₂, rh₂) h'') *
        (ΓN (n, rn) n' * (K' (e'', n') (n'', u'') * (star (ΓN (n₂, rn₂) n'') * star (ΓU (u₂, ru₂) u''))))))) *
        (if e' = e'' then 1 else 0) := by
    intro n'' u'' n' h'' u' h' e' e''
    rw [← hE' e' e'', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs => rw [lstr_perm7e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

end Conj

section Cups

variable {Z V H₁ M₁ H₂ M₂ G R : Type} [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V] [Fintype H₁]
  [DecidableEq H₁] [Fintype M₁] [DecidableEq M₁] [Fintype H₂] [DecidableEq H₂] [Fintype M₂] [DecidableEq M₂]
  [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R]

/-- The insertion of a cup read through maps on its two legs. -/
theorem kapInsW_legs (κ : H₂ × M₂ → ℂ) (A : Matrix H₁ H₂ ℂ) (B : Matrix M₁ M₂ ℂ) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ A) ⊗ₖ B) * kapInsW (Z := Z) κ = kapInsW (Z := Z) ((A ⊗ₖ B) *ᵥ κ) := by
  ext ⟨⟨z, h⟩, mm⟩ z'
  simp only [kapInsW, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mulVec, dotProduct,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The insertion of a cup on the left read through maps on its two legs. -/
theorem kapInsL_legs {H' : Type} [Fintype H'] [DecidableEq H'] (κ : H₂ × M₂ → ℂ) (A : Matrix H₁ H₂ ℂ)
    (B : Matrix M₁ M₂ ℂ) :
    (A ⊗ₖ ((B ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix H' H' ℂ))) * kapInsL (V := V) (H' := H') κ =
      kapInsL (V := V) (H' := H') ((A ⊗ₖ B) *ᵥ κ) := by
  ext ⟨h, ⟨mm, v⟩, h'⟩ ⟨v', h''⟩
  simp only [kapInsL, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mulVec, dotProduct,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  split_ifs <;> simp_all [Finset.mul_sum, mul_assoc]

/-- **The cup beside `ℛ` from the cap beside `ℛ`**: `(lc~)^* 𝟙 = κ~` for `κ = lc^* 𝟙`. -/
theorem kapTilde_eq (lc : Matrix G (H₂ × M₂) ℂ) (ΦM : Matrix (M₂ × R) (R × M₂) ℂ) (m : Matrix R (R × R) ℂ) :
    (tilde2 lc ΦM m)ᴴ *ᵥ (fun _ => (1 : ℂ)) = kapTilde (lcᴴ *ᵥ fun _ => (1 : ℂ)) ΦM m := by
  funext ⟨⟨h, rh⟩, ⟨m₂, rm₂⟩⟩
  simp only [mulVec, dotProduct, conjTranspose_apply, tilde2, of_apply, kapTilde, Fintype.sum_prod_type, mul_one,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [lstr_perm4j]

end Cups

section Insertion

variable {E M U X R E' M' U' : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype U]
  [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype E'] [DecidableEq E']
  [Fintype M'] [DecidableEq M'] [Fintype U'] [DecidableEq U']

/-- **The insertion followed by the passage of `X`**, `K = (c ⊗ 1)(1 ⊗ ι) : (X ⊗ M) ⊗ U → E ⊗ (X ⊗ M)`, for the passage
`c : X ⊗ E → E ⊗ X` and the insertion `ι : M ⊗ U → E ⊗ M` through a string. -/
def insPassS (S : Matrix (E × X) (X × E) ℂ) (ι : Matrix (E × M) (M × U) ℂ) : Matrix (E × (X × M)) ((X × M) × U) ℂ :=
  Matrix.of fun p q => ∑ e', S (p.1, p.2.1) (q.1.1, e') * ι (e', p.2.2) (q.1.2, q.2)

/-- `1 ⊗ Γ_M` on `X ⊗ M`, the factor `ℛ` beside `M`. -/
def longBesideX (X : Type) [Fintype X] [DecidableEq X] (ΓM : Matrix (M × R) M' ℂ) :
    Matrix ((X × M) × R) (X × M') ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ ΓM).submatrix (Equiv.prodAssoc X M R) id

/-- **The insertion followed by the passage of `X`, read through `Γ`**, for a passage of `X` beside `ℛ`. -/
theorem insPassS_conj_apply (ΓE : Matrix (E × R) E' ℂ) (ΓM : Matrix (M × R) M' ℂ) (ΓU : Matrix (U × R) U' ℂ)
    (S' : Matrix (E' × X) (X × E') ℂ) (ι' : Matrix (E' × M') (M' × U') ℂ) (S : Matrix (E × X) (X × E) ℂ)
    (ρ : Matrix (R × X) (X × R) ℂ) (hS : PassBeside ΓE S' S ρ)
    (e : E) (re : R) (x : X) (mm : M) (rm : R) (x' : X) (m₂ : M) (rm₂ : R) (u : U) (ru : R) :
    ((ΓE ⊗ₖ longBesideX X ΓM) * insPassS S' ι' * (longBesideX X ΓM ⊗ₖ ΓU)ᴴ) ((e, re), ((x, mm), rm))
      (((x', m₂), rm₂), (u, ru)) =
    ∑ e₀, ∑ r₀, (∑ h, S (e, h) (x', e₀) * ρ (re, x) (h, r₀)) *
      ((ΓE ⊗ₖ ΓM) * ι' * (ΓM ⊗ₖ ΓU)ᴴ) ((e₀, r₀), (mm, rm)) ((m₂, rm₂), (u, ru)) := by
  have hS' : ∀ (e : E) (re : R) (x x' : X) (e'' : E'), ∑ e', ΓE (e, re) e' * S' (e', x) (x', e'') =
      ∑ e₀, ∑ r₀, (∑ h, S (e, h) (x', e₀) * ρ (re, x) (h, r₀)) * ΓE (e₀, r₀) e'' := by
    intro e re x x' e''
    have := congrFun (congrFun hS ((e, re), x)) (x', e'')
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] using this
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, longBesideX, submatrix_apply, Equiv.prodAssoc_apply,
    insPassS, of_apply, Matrix.one_apply, conjTranspose_apply, star_mul', apply_ite star, star_one, star_zero, ite_mul,
    zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, id]
  rw [regroupN1]
  simp only [hS']
  rw [regroupN2]

/-- **The insertion followed by the passage of `X` beside `ℛ`** (Lemma 15.56, (vi)): if the insertion through the
string is `ι` beside `ℛ` and `X` passes `E` by its passage over `𝒩` followed by `ρ`, then `K` read through `Γ` is
`K` beside `ℛ`, the factor `ℛ` passing `X ⊗ M` by `ρ^*` then `Φ_M`. -/
theorem insPassS_tilde (ΓE : Matrix (E × R) E' ℂ) (ΓM : Matrix (M × R) M' ℂ) (ΓU : Matrix (U × R) U' ℂ)
    (S' : Matrix (E' × X) (X × E') ℂ) (ι' : Matrix (E' × M') (M' × U') ℂ) (S : Matrix (E × X) (X × E) ℂ)
    (ι : Matrix (E × M) (M × U) ℂ) (ρ : Matrix (R × X) (X × R) ℂ) (ΦM : Matrix (M × R) (R × M) ℂ)
    (ΦU : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ) (hS : PassBeside ΓE S' S ρ)
    (hι : (ΓE ⊗ₖ ΓM) * ι' * (ΓM ⊗ₖ ΓU)ᴴ = (longMul E ΦM m)ᴴ * ((ι ⊗ₖ (1 : Matrix R R ℂ)) * longMul M ΦU m)) :
    (ΓE ⊗ₖ longBesideX X ΓM) * insPassS S' ι' * (longBesideX X ΓM ⊗ₖ ΓU)ᴴ =
      (longMul E (successiveCarrierPassage ρᴴ ΦM) m)ᴴ *
        ((insPassS S ι ⊗ₖ (1 : Matrix R R ℂ)) * longMul (X × M) ΦU m) := by
  ext ⟨⟨e, re⟩, ⟨⟨x, mm⟩, rm⟩⟩ ⟨⟨⟨x', m₂⟩, rm₂⟩, ⟨u, ru⟩⟩
  rw [insPassS_conj_apply ΓE ΓM ΓU S' ι' S ρ hS, hι]
  simp only [longTilde_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, conjTranspose_apply, star_sum,
    star_mul', star_star, insPassS, of_apply]
  rw [regroupO]

end Insertion

end SymPlGH.Paper.Section15Steps
