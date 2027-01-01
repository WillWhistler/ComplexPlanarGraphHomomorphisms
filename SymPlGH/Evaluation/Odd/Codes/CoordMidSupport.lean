module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Evaluation.Odd.Codes.CoordMidAction

/-!
# The product carried by an action of coordinates living at one pin, with the left leg twisted (Lemma 15.17)

Lemma 15.17 (the product; one position at both ends of a letter), Lemma 15.17.

An action of the coordinates `(t, a, b)` of an opened word which lives at the pin `t₀`,
`A_(t, a, b) = δ_(t t₀) R_a ⊗ L_b`, carries the product of a code with isometry `i` (`coordMidAct_of_support`)
when
* the right leg represents `μ₁`: `R_a R_(a') = Σ_c μ₁(c | a', a) R_c`;
* the left leg represents `μ₂` up to the passage `Q` of the pin through the second letter,
  `Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ₂(d | b, b') L_d`, and `Q` fixes the code at `t₀`,
  `Σ_b Q(b₁, b) i((t₀, a, b), y) = i((t₀, a, b₁), y)` (the range of the code is literal for that passage);
* the product collapsed to `t₀` is the nested product of the collapsed factors (the premise `hκ` of
  `coordMidAct_of_pinForm` at `C_t = δ_(t t₀)`).
With `hκ` from the product of the coordinates at the cut pin in the form and the passage of the code as the
restricted coordinate passage (`coordMidKappa_of_mul`), this is `coordMidAct_of_support_mul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {Pt A₁ A₂ H Y₁ Y₂ : Type} [Fintype Pt] [DecidableEq Pt] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
  [DecidableEq A₂] [Fintype H] [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The left leg twisted by `Q` against the code fixed by `Q` multiplies as the plain left leg. -/
theorem sum_smul_kron_leftLeg_of_fix (i : Matrix (Pt × (A₁ × A₂)) H ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ)
    (μ₂ : Matrix A₂ (A₂ × A₂) ℂ) (t₀ : Pt) (Q : Matrix A₂ A₂ ℂ)
    (hLt : ∀ b b', ∑ b₁, Q b₁ b • (L b₁ * L b') = ∑ d, μ₂ d (b, b') • L d)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i (t₀, (a, b)) y = i (t₀, (a, b₁)) y)
    (X : Matrix Y₁ Y₁ ℂ) (a : A₁) (y : H) (b' : A₂) :
    ∑ b, i (t₀, (a, b)) y • (X ⊗ₖ (L b * L b')) = ∑ b, i (t₀, (a, b)) y • (X ⊗ₖ ∑ d, μ₂ d (b, b') • L d) := by
  calc ∑ b, i (t₀, (a, b)) y • (X ⊗ₖ (L b * L b'))
      = ∑ b, (∑ b₂, Q b b₂ * i (t₀, (a, b₂)) y) • (X ⊗ₖ (L b * L b')) :=
        Finset.sum_congr rfl fun b _ => by rw [hQi]
    _ = ∑ b₂, i (t₀, (a, b₂)) y • (X ⊗ₖ ∑ b, Q b b₂ • (L b * L b')) := by
        simp only [Finset.sum_smul, kronecker_sum_coordMid, Matrix.kronecker_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    _ = _ := Finset.sum_congr rfl fun b₂ _ => by rw [hLt]

/-- The double sum of a weighted product, with the first coordinate summed innermost. -/
theorem sum_four_first_inner (i : Matrix (Pt × (A₁ × A₂)) H ℂ)
    (q : Matrix ((Pt × (A₁ × A₂)) × H) (H × (Pt × (A₁ × A₂))) ℂ) (y₁ y₂ : H)
    (G : Pt × (A₁ × A₂) → Pt × (A₁ × A₂) → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) :
    ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • G v w₁ =
      ∑ y, ∑ w, ∑ w₁, (i w y₂ * q (w₁, y) (y₁, w)) • ∑ v, i v y • G v w₁ := by
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun v _ => by ring_nf

/-- **An action of coordinates living at one pin carries the product** (Lemma 15.17), with the left leg
twisted by the passage `Q` of the pin through the second letter and the range of the code literal for `Q` at `t₀`. -/
theorem coordMidAct_of_support (i : Matrix (Pt × (A₁ × A₂)) H ℂ)
    (A : Pt × (A₁ × A₂) → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (q : Matrix ((Pt × (A₁ × A₂)) × H) (H × (Pt × (A₁ × A₂))) ℂ) (m : Matrix H (H × H) ℂ)
    (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (μ₁ : Matrix A₁ (A₁ × A₁) ℂ) (μ₂ : Matrix A₂ (A₂ × A₂) ℂ)
    (t₀ : Pt) (Q : Matrix A₂ A₂ ℂ)
    (hA : ∀ x, A x = if x.1 = t₀ then R x.2.1 ⊗ₖ L x.2.2 else 0)
    (hR : ∀ a a', R a * R a' = ∑ c, μ₁ c (a', a) • R c)
    (hLt : ∀ b b', ∑ b₁, Q b₁ b • (L b₁ * L b') = ∑ d, μ₂ d (b, b') • L d)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i (t₀, (a, b)) y = i (t₀, (a, b₁)) y)
    (hκ : ∀ y₁ y₂ c d, ∑ t, ∑ a, (if t = t₀ then (if c = a then (1 : ℂ) else 0) else 0) *
        (∑ g, m g (y₁, y₂) * i (t, (a, d)) g) =
      ∑ y, ∑ v, ∑ w, ∑ w₁, i v y * i w y₂ * q (w₁, y) (y₁, w) *
        ∑ a', ∑ a'', (if v.1 = t₀ then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
          (if w₁.1 = t₀ then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * μ₁ c (a'', a') * μ₂ d (v.2.2, w₁.2.2))
    (y₁ y₂ : H) :
    ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w' := by
  set F : Pt × (A₁ × A₂) → Pt × (A₁ × A₂) → A₁ → A₂ → ℂ := fun v w₁ c d =>
    if v.1 = t₀ ∧ w₁.1 = t₀ then μ₁ c (w₁.2.1, v.2.1) * μ₂ d (v.2.2, w₁.2.2) else 0 with hF
  set E : Pt × (A₁ × A₂) → Pt × (A₁ × A₂) → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ := fun v w₁ =>
    ∑ c, ∑ d, F v w₁ c d • (R c ⊗ₖ L d) with hE
  -- the products against the code are the effective products `E`
  have hkey : ∀ y w₁, ∑ v, i v y • (A v * A w₁) = ∑ v, i v y • E v w₁ := by
    intro y w₁
    by_cases hw : w₁.1 = t₀
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          simp only [hA, ht, ite_false, Matrix.zero_mul, smul_zero]) (by simp),
        Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          simp only [hE, hF, ht, false_and, ite_false, zero_smul, Finset.sum_const_zero, smul_zero]) (by simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e1 : ∀ b, (A (t₀, (a, b)) * A w₁) = (R a * R w₁.2.1) ⊗ₖ (L b * L w₁.2.2) := fun b => by
        rw [hA, hA]
        simp only [hw, ite_true, ← Matrix.mul_kronecker_mul]
      simp only [e1]
      rw [sum_smul_kron_leftLeg_of_fix i L μ₂ t₀ Q hLt hQi]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      simp only [hE, hF, hw, and_self, ite_true, hR, sum_kronecker_coordMid, kronecker_sum_coordMid,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hA w₁, hw, ite_false, Matrix.mul_zero, hE, hF, and_false, zero_smul, Finset.sum_const_zero]
  have hLHS0 : ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • E v w₁ := by
    rw [sum_four_first_inner i q y₁ y₂ (fun v w₁ => A v * A w₁), sum_four_first_inner i q y₁ y₂ E]
    simp only [hkey]
  set K : H → Pt × (A₁ × A₂) → Pt × (A₁ × A₂) → Pt × (A₁ × A₂) → ℂ := fun y v w w₁ =>
    i v y * i w y₂ * q (w₁, y) (y₁, w) with hK
  set Mc : Pt × (A₁ × A₂) → ℂ := fun w' => ∑ g, m g (y₁, y₂) * i w' g with hMc
  have hLHS : ∑ y, ∑ v, ∑ w, ∑ w₁, K y v w w₁ • E v w₁ =
      ∑ c, ∑ d, (∑ y, ∑ v, ∑ w, ∑ w₁, K y v w w₁ * F v w₁ c d) • (R c ⊗ₖ L d) := by
    simp only [hE, Finset.smul_sum, smul_smul, Finset.sum_smul]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun t => (t.2.2.2.2.1, t.2.2.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1)
        invFun := fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, t.1, t.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun t => rfl
  have hRHS : ∑ w', Mc w' • A w' = ∑ c, ∑ d, Mc (t₀, (c, d)) • (R c ⊗ₖ L d) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      simp only [hA, ht, ite_false, smul_zero]) (by simp)]
    simp only [hA, ite_true]
  show ∑ y, ∑ v, ∑ w, ∑ w₁, K y v w w₁ • (A v * A w₁) = ∑ w', Mc w' • A w'
  rw [hLHS0, hLHS, hRHS]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have h := hκ y₁ y₂ c d
  have hl : ∑ t, ∑ a, (if t = t₀ then (if c = a then (1 : ℂ) else 0) else 0) * (∑ g, m g (y₁, y₂) * i (t, (a, d)) g)
      = Mc (t₀, (c, d)) := by
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => by simp [ht]) (by simp)]
    rw [Finset.sum_eq_single c (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp [hMc]
  have hr : ∀ v w₁ : Pt × (A₁ × A₂), ∑ a', ∑ a'', (if v.1 = t₀ then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
      (if w₁.1 = t₀ then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * μ₁ c (a'', a') * μ₂ d (v.2.2, w₁.2.2) =
      F v w₁ c d := by
    intro v w₁
    rw [Finset.sum_eq_single v.2.1 (fun a _ ha => Finset.sum_eq_zero fun a'' _ => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single w₁.2.1 (fun a _ ha => by simp [ha]) (by simp)]
    simp only [hF]
    by_cases h1 : v.1 = t₀ <;> by_cases h2 : w₁.1 = t₀ <;> simp [h1, h2]
  rw [hl] at h
  rw [h]
  simp only [hr, hK]

end SymPlGH.Evaluation.Odd.Codes
