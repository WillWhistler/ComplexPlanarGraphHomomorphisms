module

public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The one-leg identity of the opened algebra (Section 15)

The one-code-leg identity `r (ρ ⊗ I)(I ⊗ r^*) = h_R^{-1} (ε ⊗ I)` holds; opened, the reader at the copy `j`
is `R(z^R_j)`, so `F(r)(R(z^R_j) ⊗_K I) F(r)^* = h_R^{-1} I`. Flatten: with `p_K` the coisometric balance of the
`K`-relative tensor product, `m_abs := F(r) p_K` is the product of `N` as an ordinary algebra;
`R(z^R_j)` is a bimodule map and commutes with `p_K`, so `m_abs (R(z^R_j) ⊗ I) m_abs^* = h_R^{-1} I` (Lemma 15.16).

In coordinates, the opened product factors as `openedMul = F(μ) p_K` with the balance
`p_K = r ⊗ I : (K ⊗ A) ⊗ (K ⊗ A) → (K ⊗ A) ⊗ A` and `F(μ) = I_K ⊗ μ` (`openedMul_eq_balance`).

* `rightActM_mul`: the right action of `K` on the opening is an action, `R(w) R(w') = R(w' w)`.
* `balance_coisometry`: `p_K p_K^* = 1`.
* `balance_rightAct`: for central `z`, `p_K (R(z) ⊗ I) = (R(z) ⊗ I) p_K`.
* `oneLeg_of_readers`: if the right action of `z` is `∑_x R_K(w_x) ⊗ ρ_x` with `∑_x w_x = 1` and
  `μ (ρ_x ⊗ I) μ^* = h^{-1} I` for every `x`, then `m_N (R(z) ⊗ I) m_N^* = h^{-1} I`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Finset
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

omit [DecidableEq G] [DecidableEq Y] in
/-- **The right action of `K` on the opening is an action**: `R(w) R(w') = R(w' w)`, from the
inverse product law of the passage and associativity of `K`. -/
theorem rightActM_mul (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (w w' : G → ℂ) :
    rightActM m c' w * rightActM m c' w' =
      rightActM m c' (fun u => ∑ p, ∑ q, m u (p, q) * w' p * w q) := by
  ext ⟨i, y'⟩ ⟨a₂, y₂⟩
  simp only [rightActM, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  symm
  calc
    _ = ∑ s, ∑ p, ∑ q, m i (a₂, s) * w' p * w q * ∑ u, c' (s, y') (y₂, u) * m u (p, q) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.2.2, x.2.1),
        fun z => (z.1, z.2.2.2, z.2.1, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ s, ∑ p, ∑ q, m i (a₂, s) * w' p * w q *
        ∑ t₁, ∑ t₂, ∑ y'', m s (t₁, t₂) * c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) := by
      simp only [hcm]
    _ = ∑ t₁, ∑ t₂, ∑ y'', ∑ p, ∑ q, c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) * w' p * w q *
        ∑ s, m i (a₂, s) * m s (t₁, t₂) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.1, x.2.2.1, x.1),
        fun z => (z.2.2.2.2.2, z.2.2.2.1, z.2.2.2.2.1, z.1, z.2.1, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ t₁, ∑ t₂, ∑ y'', ∑ p, ∑ q, c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) * w' p * w q *
        ∑ s, m i (s, t₂) * m s (a₂, t₁) := by
      simp_rw [← hm i a₂]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2.2, x.2.2.1, (x.1, x.2.2.2.1), x.2.1, x.2.2.2.2.1),
        fun z => (z.2.2.1.1, z.2.2.2.1, z.2.1, z.2.2.1.2, z.2.2.2.2, z.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- The balance `p_K = r ⊗ I : (K ⊗ A) ⊗ (K ⊗ A) → (K ⊗ A) ⊗ A` of the `K`-relative tensor product. -/
def openedBalance (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) :
    Matrix ((G × Y) × Y) ((G × Y) × (G × Y)) ℂ :=
  Matrix.of fun p q => (if p.2 = q.2.2 then 1 else 0) * ∑ s, m p.1.1 (q.1.1, s) * c' (s, p.1.2) (q.1.2, q.2.1)

/-- The opened letter product `F(μ) = I_K ⊗ μ` on `(K ⊗ A) ⊗ A`. -/
def openedLetterProduct (μ : Matrix Y (Y × Y) ℂ) : Matrix (G × Y) ((G × Y) × Y) ℂ :=
  Matrix.of fun p q => (if p.1 = q.1.1 then 1 else 0) * μ p.2 (q.1.2, q.2)

/-- **The opened product is `F(μ) p_K`.** -/
theorem openedMul_eq_balance (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) :
    openedMul m c' μ = openedLetterProduct μ * openedBalance m c' := by
  ext ⟨i, y''⟩ ⟨⟨a, y⟩, ⟨b, y₁⟩⟩
  simp only [openedMul, openedLetterProduct, openedBalance, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The balance is a coisometry**: `p_K p_K^* = 1`. -/
theorem openedBalance_coisometry (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (special : m * mᴴ = 1) (unitary : c' * c'ᴴ = 1) :
    openedBalance m c' * (openedBalance m c')ᴴ = 1 := by
  have sp : ∀ i i₂, ∑ a, ∑ s, m i (a, s) * star (m i₂ (a, s)) = if i = i₂ then 1 else 0 := by
    intro i i₂
    have h := congrFun (congrFun special i) i₂
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
      using h
  have un : ∀ s y' t y₂, ∑ y, ∑ b, c' (s, y') (y, b) * star (c' (t, y₂) (y, b)) =
      if s = t ∧ y' = y₂ then 1 else 0 := by
    intro s y' t y₂
    have h := congrFun (congrFun unitary (s, y')) (t, y₂)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] using h
  ext ⟨⟨i, y'⟩, y₁⟩ ⟨⟨i₂, y₂⟩, y₃⟩
  simp only [openedBalance, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y₁ = y₃
  · subst hy
    calc
      _ = ∑ a, ∑ y, ∑ b, (∑ s, m i (a, s) * c' (s, y') (y, b)) *
          star (∑ t, m i₂ (a, t) * c' (t, y₂) (y, b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single y₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
      _ = ∑ s, ∑ t, (∑ a, m i (a, s) * star (m i₂ (a, t))) *
          ∑ y, ∑ b, c' (s, y') (y, b) * star (c' (t, y₂) (y, b)) := by
        simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2, x.2.2.2.1, (x.2.1, x.2.2.1), x.1),
          fun z => (z.2.2.2, z.2.2.1.1, z.2.2.1.2, z.2.1, z.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ s, ∑ t, (∑ a, m i (a, s) * star (m i₂ (a, t))) * (if s = t ∧ y' = y₂ then 1 else 0) := by
        simp only [un]
      _ = _ := by
        by_cases hy' : y' = y₂
        · subst hy'
          calc
            _ = ∑ s, ∑ a, m i (a, s) * star (m i₂ (a, s)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_eq_single s (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
              simp
            _ = _ := by rw [Finset.sum_comm, sp]; simp
        · simp [hy']
  · simp only [hy, and_false, ite_false]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun x _ => ?_
    by_cases h₁ : y₁ = x
    · subst h₁; simp [Ne.symm hy]
    · simp [h₁]

omit [Fintype Y] in
private theorem openedBalance_apply (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (p : (G × Y) × Y) (q : (G × Y) × (G × Y)) :
    openedBalance m c' p q =
      (if p.2 = q.2.2 then 1 else 0) * rightActM m c' (Pi.single q.2.1 1) p.1 q.1 := by
  simp only [openedBalance, rightActM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A central element commutes with the balance**: `p_K (R(z) ⊗ I) = (R(z) ⊗ I) p_K` (the right
action of a central `z` is a bimodule map of `F(A)`). -/
theorem openedBalance_rightAct (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (z : G → ℂ) (central : ∀ i b, ∑ a, m i (a, b) * z a = ∑ a, m i (b, a) * z a) :
    openedBalance m c' * (rightActM m c' z ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) =
      (rightActM m c' z ⊗ₖ (1 : Matrix Y Y ℂ)) * openedBalance m c' := by
  have commute : ∀ b, rightActM m c' (Pi.single b 1) * rightActM m c' z =
      rightActM m c' z * rightActM m c' (Pi.single b 1) := by
    intro b
    rw [rightActM_mul m c' hm hcm, rightActM_mul m c' hm hcm]
    congr 1
    funext u
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact central u b
  ext ⟨⟨i, y'⟩, y₁⟩ ⟨⟨a₂, y₂⟩, ⟨b, y₃⟩⟩
  have hc := congrFun (congrFun (commute b) (i, y')) (a₂, y₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at hc
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, openedBalance_apply,
    Fintype.sum_prod_type]
  have L : ∀ x y, (∑ x₁, ∑ x₂, (if y₁ = x₂ then (1 : ℂ) else 0) * rightActM m c' (Pi.single x₁ 1) (i, y') (x, y) *
      (rightActM m c' z (x, y) (a₂, y₂) * if (x₁, x₂) = (b, y₃) then 1 else 0)) =
      if y₁ = y₃ then rightActM m c' (Pi.single b 1) (i, y') (x, y) * rightActM m c' z (x, y) (a₂, y₂)
      else 0 := by
    intro x y
    rw [Finset.sum_eq_single b (fun x₁ _ hx => Finset.sum_eq_zero fun x₂ _ => by
      simp [Prod.mk.injEq, hx]) (by simp)]
    rw [Finset.sum_eq_single y₃ (fun x₂ _ hx => by simp [Prod.mk.injEq, hx]) (by simp)]
    by_cases h : y₁ = y₃ <;> simp [h]
  have Rr : ∀ x y, (∑ x₁, (rightActM m c' z (i, y') (x, y) * if y₁ = x₁ then (1 : ℂ) else 0) *
      ((if x₁ = y₃ then 1 else 0) * rightActM m c' (Pi.single b 1) (x, y) (a₂, y₂))) =
      if y₁ = y₃ then rightActM m c' z (i, y') (x, y) * rightActM m c' (Pi.single b 1) (x, y) (a₂, y₂)
      else 0 := by
    intro x y
    rw [Finset.sum_eq_single y₁ (fun x₁ _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases h : y₁ = y₃ <;> simp [h]
  simp only [L, Rr]
  by_cases h : y₁ = y₃
  · simp only [h, ite_true]
    exact hc
  · simp [h]

/-- Conjugating a product operator by the opened letter product. -/
theorem openedLetterProduct_conj (μ : Matrix Y (Y × Y) ℂ) (A : Matrix G G ℂ) (B : Matrix Y Y ℂ) :
    openedLetterProduct (G := G) μ * ((A ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) * (openedLetterProduct μ)ᴴ =
      A ⊗ₖ (μ * (B ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ) := by
  ext ⟨i, y''⟩ ⟨i₂, y₃⟩
  simp only [openedLetterProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    apply_ite (star : ℂ → ℂ), star_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The one-leg identity of the opened algebra** (Lemma 15.16). If the right action of a central
`z ∈ K` on the opening is `∑_x R_K(w_x) ⊗ ρ_x` with `∑_x w_x = 1`, and the letter satisfies the
one-code-leg identity `μ (ρ_x ⊗ I) μ^* = h^{-1} I` for every `x`, then
`m_N (R(z) ⊗ I) m_N^* = h^{-1} I`. -/
theorem opened_oneLeg (m : Matrix G (G × G) ℂ) (e : G → ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0)
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (special : m * mᴴ = 1) (unitary : c' * c'ᴴ = 1)
    (z : G → ℂ) (central : ∀ i b, ∑ a, m i (a, b) * z a = ∑ a, m i (b, a) * z a)
    {ι : Type} [Fintype ι] (w : ι → G → ℂ) (ρ : ι → Matrix Y Y ℂ)
    (decomp : rightActM m c' z = ∑ x, rightMulM m (w x) ⊗ₖ ρ x) (sumW : ∑ x, w x = e)
    (h : ℂ) (oneLegA : ∀ x, μ * (ρ x ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ = h⁻¹ • 1) :
    openedMul m c' μ * (rightActM m c' z ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) * (openedMul m c' μ)ᴴ =
      h⁻¹ • 1 := by
  have sumK : ∀ (A : ι → Matrix (G × Y) (G × Y) ℂ),
      (∑ x, A x) ⊗ₖ (1 : Matrix Y Y ℂ) = ∑ x, A x ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro A
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have sumK' : ∀ (A : ι → Matrix G G ℂ) (B : Matrix Y Y ℂ), ∑ x, A x ⊗ₖ B = (∑ x, A x) ⊗ₖ B := by
    intro A B
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [openedMul_eq_balance, Matrix.conjTranspose_mul]
  calc
    _ = openedLetterProduct μ * ((openedBalance m c' * (rightActM m c' z ⊗ₖ 1)) *
        (openedBalance m c')ᴴ) * (openedLetterProduct μ)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = openedLetterProduct μ * (rightActM m c' z ⊗ₖ (1 : Matrix Y Y ℂ)) * (openedLetterProduct μ)ᴴ := by
      rw [openedBalance_rightAct m c' hm hcm z central, Matrix.mul_assoc _ (openedBalance m c'),
        openedBalance_coisometry m c' special unitary, Matrix.mul_one]
    _ = ∑ x, rightMulM m (w x) ⊗ₖ (μ * (ρ x ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ) := by
      rw [decomp, sumK, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun x _ => openedLetterProduct_conj μ _ _
    _ = _ := by
      simp only [oneLegA, Matrix.kronecker_smul, ← Finset.smul_sum]
      rw [sumK', ← rightMulM_sum, sumW, rightMulM_unit m e mulUnit, Matrix.one_kronecker_one]

end SymPlGH.Evaluation.Odd.Structure
