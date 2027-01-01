module

public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# The corners of the opened algebra at the point projections (Lemma 15.16)

Lemma 15.16: `F(P_0)` is the projection of `N` onto `calA`, so `calA` is the sum of the `z^R_r N z^R_r`; cutting by
the central `z^L_l` gives `z_c N z_c = calA_c`, and `z_(l,r) N z_(l',r') = 0` at `l ≠ l'`.

In the coordinates of `OpenedAlgebra`, the elements `z ⊗ ε` of `N = F(A)` act by left
multiplication as `L_K(z) ⊗ I` (`openedProd_unitElem_left`) and by right multiplication as the right
action of `z` on the opening (`openedProd_unitElem_right`). With the identity
`∑_i L(z_i) R(z_i) = I ⊗ ρ'_p` of Lemma 13.19 (`PointedSlots.sum_leftMul_rightAct`), the corner of `N`
at each point projection is the corner of `calA = ran (I ⊗ ρ'_p)` (`PointedSlots.corner_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Finset
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

omit [DecidableEq G] [DecidableEq Y] in
/-- **Associativity of the opened algebra on elements.** -/
theorem openedProd_assoc (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (μ : Matrix Y (Y × Y) 𝕜)
    (assoc : ∀ p q r u : G × Y, ∑ t, openedMul m c' μ p (t, u) * openedMul m c' μ t (q, r) =
      ∑ t, openedMul m c' μ p (q, t) * openedMul m c' μ t (r, u))
    (x y w : G × Y → 𝕜) :
    openedProd m c' μ (openedProd m c' μ x y) w = openedProd m c' μ x (openedProd m c' μ y w) := by
  funext p
  simp only [openedProd]
  calc
    _ = ∑ q, ∑ r, ∑ u, (∑ t, openedMul m c' μ p (t, u) * openedMul m c' μ t (q, r)) * x q * y r * w u := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.2.1, x.1),
        fun z => (z.2.2.2, z.2.2.1, z.1, z.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ q, ∑ r, ∑ u, (∑ t, openedMul m c' μ p (q, t) * openedMul m c' μ t (r, u)) * x q * y r * w u := by
      simp only [assoc]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.2, x.2.1, x.2.2.1),
        fun z => (z.1, z.2.2.1, z.2.2.2, z.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **Left multiplication by `z ⊗ ε`** is `L_K(z) ⊗ I`, when the unit `ε` of the letter passes `K`. -/
theorem openedProd_unitElem_left (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (μ : Matrix Y (Y × Y) 𝕜) (ε : Y → 𝕜) (z : G → 𝕜)
    (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
    (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0) (n : G × Y → 𝕜) :
    openedProd m c' μ (openedUnit z ε) n = (leftMulM m z ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ n := by
  funext p
  obtain ⟨i, y''⟩ := p
  simp only [openedProd, openedMul, openedUnit, Matrix.of_apply]
  have step : ∑ q : G × Y, ∑ r : G × Y,
      (∑ s, ∑ y', m i (q.1, s) * c' (s, y') (q.2, r.1) * μ y'' (y', r.2)) * (z q.1 * ε q.2) * n r =
      ∑ a, ∑ b, ∑ y₁, ∑ y', ∑ s, m i (a, s) * μ y'' (y', y₁) * z a * n (b, y₁) *
        ∑ y, ε y * c' (s, y') (y, b) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun x => (x.1.1, x.2.1.1, x.2.1.2, x.2.2.2, x.2.2.1, x.1.2),
        fun z => ((z.1, z.2.2.2.2.2), (z.2.1, z.2.2.1), (z.2.2.2.2.1, z.2.2.2.1)),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [step]
  simp only [hε, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have inner : ∀ a b, ∑ y₁, ∑ y', m i (a, b) * μ y'' (y', y₁) * z a * n (b, y₁) * ε y' =
      m i (a, b) * z a * n (b, y'') := by
    intro a b
    calc
      _ = ∑ y₁, m i (a, b) * z a * n (b, y₁) * ∑ y', ε y' * μ y'' (y', y₁) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [hεμ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [inner]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, leftMulM,
    Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]

omit [DecidableEq G] in
/-- **Right multiplication by `z ⊗ ε`** is the right action of `z` on the opening, when `ε` is a
right unit of the letter product. -/
theorem openedProd_unitElem_right (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (μ : Matrix Y (Y × Y) 𝕜) (ε : Y → 𝕜) (z : G → 𝕜)
    (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0) (n : G × Y → 𝕜) :
    openedProd m c' μ n (openedUnit z ε) = rightActM m c' z *ᵥ n := by
  funext p
  obtain ⟨i, y''⟩ := p
  simp only [openedProd, openedMul, openedUnit, Matrix.of_apply]
  have step : ∑ q : G × Y, ∑ r : G × Y,
      (∑ s, ∑ y', m i (q.1, s) * c' (s, y') (q.2, r.1) * μ y'' (y', r.2)) * n q * (z r.1 * ε r.2) =
      ∑ a, ∑ y, ∑ s, ∑ y', m i (a, s) * n (a, y) * (∑ b, c' (s, y') (y, b) * z b) *
        ∑ y₁, μ y'' (y', y₁) * ε y₁ := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun x => (x.1.1, x.1.2, x.2.2.1, x.2.2.2, x.2.1.2, x.2.1.1),
        fun z => ((z.1, z.2.1), (z.2.2.2.2.2, z.2.2.2.2.1), (z.2.2.1, z.2.2.2.1)),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  rw [step]
  simp only [hμε, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rightActM, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq G] [DecidableEq Y] in
/-- The opened product with zero on the right is zero. -/
theorem openedProd_zero_right (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (μ : Matrix Y (Y × Y) 𝕜) (x : G × Y → 𝕜) : openedProd m c' μ x 0 = 0 := by
  funext p; simp [openedProd]

namespace PointedSlots

variable {m : Matrix G (G × G) 𝕜} {e : G → 𝕜} (S : PointedSlots m e)

/-- The element `z_i ⊗ ε` of the opened algebra. -/
def zN (ε : Y → 𝕜) (i : Fin S.slots) : G × Y → 𝕜 := openedUnit (S.z i) ε

/-- The point images are orthogonal idempotents in the opened algebra. -/
theorem zN_mul (c' : Matrix (G × Y) (Y × G) 𝕜) (μ : Matrix Y (Y × Y) 𝕜) (ε : Y → 𝕜)
    (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
    (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0) (i j : Fin S.slots) :
    openedProd m c' μ (S.zN ε i) (S.zN ε j) = if i = j then S.zN ε i else 0 := by
  rw [zN, openedProd_unitElem_left m c' μ ε _ hε hεμ]
  funext ⟨k, y⟩
  have prod : ∑ a, ∑ b, m k (a, b) * S.z i a * S.z j b = if i = j then S.z i k else 0 := by
    by_cases h : i = j
    · subst h
      simp only [z, ite_true]
      rw [S.mul i S.point S.point k]; simp
    · simp only [h, ite_false]
      exact S.orth i j k h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, leftMulM,
    Matrix.of_apply, Matrix.one_apply, zN, openedUnit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = (∑ a, ∑ b, m k (a, b) * S.z i a * S.z j b) * ε y := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [prod]
      by_cases h : i = j <;> simp [h, openedUnit]

/-- **In the proof of Lemma 15.16: `F(ρ'_p) = ∑_i L(z_i) R(z_i)` on the opened algebra**: the sum of the corners
`z_i n z_i` is `(I ⊗ ρ'_p) n`. -/
theorem sum_corners {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (central : S.Central)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0)
    (μ : Matrix Y (Y × Y) 𝕜) (ε : Y → 𝕜)
    (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
    (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0)
    (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0) (n : G × Y → 𝕜) :
    ∑ i, openedProd m c' μ (S.zN ε i) (openedProd m c' μ n (S.zN ε i)) =
      ((1 : Matrix G G 𝕜) ⊗ₖ S.readerInv cD' S.point) *ᵥ n := by
  rw [← S.sum_leftMul_rightAct inv invD passes central hm mulUnit]
  simp only [zN, openedProd_unitElem_right m c' μ ε _ hμε,
    openedProd_unitElem_left m c' μ ε _ hε hεμ, Matrix.mulVec_mulVec]
  funext p
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Every corner `z_j N z_j` lies in `calA = ran (I ⊗ ρ'_p)`** (Lemma 15.16). -/
theorem corner_mem {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (central : S.Central)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0)
    (μ : Matrix Y (Y × Y) 𝕜) (ε : Y → 𝕜)
    (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
    (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0)
    (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0)
    (assoc : ∀ p q r u : G × Y, ∑ t, openedMul m c' μ p (t, u) * openedMul m c' μ t (q, r) =
      ∑ t, openedMul m c' μ p (q, t) * openedMul m c' μ t (r, u))
    (j : Fin S.slots) (n : G × Y → 𝕜) :
    let w := openedProd m c' μ (S.zN ε j) (openedProd m c' μ n (S.zN ε j))
    ((1 : Matrix G G 𝕜) ⊗ₖ S.readerInv cD' S.point) *ᵥ w = w := by
  intro w
  have A := openedProd_assoc m c' μ assoc
  rw [← S.sum_corners inv invD passes central hm mulUnit μ ε hε hεμ hμε]
  have term : ∀ i, openedProd m c' μ (S.zN ε i) (openedProd m c' μ w (S.zN ε i)) =
      if i = j then w else 0 := by
    intro i
    simp only [w]
    rw [A, A, ← A (S.zN ε i) (S.zN ε j), S.zN_mul c' μ ε hε hεμ, S.zN_mul c' μ ε hε hεμ]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, openedProd_zero_right]
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end PointedSlots

end SymPlGH.Evaluation.Odd.Structure
