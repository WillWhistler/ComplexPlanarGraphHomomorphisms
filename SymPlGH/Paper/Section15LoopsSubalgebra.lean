module

public import SymPlGH.Paper.Section15FrobeniusOfSpecial

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64 (ii)): the loops form a subalgebra

Let `m` be an associative product on a wire `W`, `c` a passage of `W` through itself and `Q` a projection (the part of
grade zero, the grade-zero algebra `𝔅 = Q W`). Write `x ◁ b = m c (b ⊗ x)` and call `x` a **loop** if `b x = x ◁ b` for
every `b` of `𝔅`. Suppose that the passage of `b ∈ 𝔅` through a product is the passage through the first factor
followed by the passage through the second (the law of a passage for the product), and that the passage keeps `𝔅`
in the passing letter. Then the product of two loops is a loop:

  `(x y) ◁ b = Σ x_j (y ◁ b_j) = Σ x_j b_j y = (x ◁ b) y = b x y`,   `c (b ⊗ x) = Σ x_j ⊗ b_j`.

* `tv`, `IsLoop`: the tensor of two vectors and the loops;
* `isLoop_mul`: **the product of two loops is a loop**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The tensor `u ⊗ v` of two vectors. -/
def tv (u v : W → ℂ) : W × W → ℂ := fun p => u p.1 * v p.2

variable (m : Matrix W (W × W) ℂ) (c : Matrix (W × W) (W × W) ℂ) (Q : Matrix W W ℂ)

/-- **A loop**: `b x = x ◁ b = m c (b ⊗ x)` for every `b` of the range of `Q`. -/
def IsLoop (x : W → ℂ) : Prop := ∀ b : W → ℂ, Q *ᵥ b = b → m *ᵥ tv b x = m *ᵥ (c *ᵥ tv b x)

theorem mulVec_tv_apply (u v : W → ℂ) (w : W) : (m *ᵥ tv u v) w = ∑ x, ∑ y, m w (x, y) * (u x * v y) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tv]

variable {m c Q}

omit [DecidableEq W] in
theorem firstPair_mulVec (u v w : W → ℂ) [DecidableEq W] :
    multiplyFirstPair m *ᵥ (fun p : W × (W × W) => u p.1 * (v p.2.1 * w p.2.2)) = tv (m *ᵥ tv u v) w := by
  funext ⟨i, j⟩
  simp only [multiplyFirstPair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, tv, id, Equiv.prodAssoc_symm_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem oneKron_mulVec (u v w : W → ℂ) :
    ((1 : Matrix W W ℂ) ⊗ₖ m) *ᵥ (fun p : W × (W × W) => u p.1 * (v p.2.1 * w p.2.2)) = tv u (m *ᵥ tv v w) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, tv]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    rw [if_neg (Ne.symm ha)]; ring) (fun h => absurd (Finset.mem_univ i) h)]
  simp only [ite_true, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Associativity on vectors. -/
theorem assoc_vec (ha : m * multiplyFirstPair m = m * ((1 : Matrix W W ℂ) ⊗ₖ m)) (u v w : W → ℂ) :
    m *ᵥ tv (m *ᵥ tv u v) w = m *ᵥ tv u (m *ᵥ tv v w) := by
  rw [← firstPair_mulVec, ← oneKron_mulVec, Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec]

omit [DecidableEq W] in
/-- A fourfold sum is unchanged by a bijection of the indices. -/
theorem sum4_eq {F G : W → W → W → W → ℂ} (σ : W × W × W × W ≃ W × W × W × W)
    (h : ∀ p : W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2 = G (σ p).1 (σ p).2.1 (σ p).2.2.1 (σ p).2.2.2) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ b, ∑ c, ∑ e, G a b c e := by
  have hF : ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ p : W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hG : ∑ a, ∑ b, ∑ c, ∑ e, G a b c e = ∑ p : W × W × W × W, G p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hF, hG]
  exact Fintype.sum_equiv σ _ _ h

omit [DecidableEq W] in
/-- A fivefold sum is unchanged by a bijection of the indices. -/
theorem sum5_eq {F G : W → W → W → W → W → ℂ} (σ : W × W × W × W × W ≃ W × W × W × W × W)
    (h : ∀ p : W × W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
      G (σ p).1 (σ p).2.1 (σ p).2.2.1 (σ p).2.2.2.1 (σ p).2.2.2.2) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, F a b c e f = ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, G a b c e f := by
  have hF : ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, F a b c e f =
      ∑ p : W × W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hG : ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, G a b c e f =
      ∑ p : W × W × W × W × W, G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hF, hG]
  exact Fintype.sum_equiv σ _ _ h

/-- **The product of two loops is a loop** (Step 4 (ii)). -/
theorem isLoop_mul (ha : m * multiplyFirstPair m = m * ((1 : Matrix W W ℂ) ⊗ₖ m))
    (hpass : ∀ b : W → ℂ, Q *ᵥ b = b → ∀ (u v : W → ℂ) (o y : W), (c *ᵥ tv b (m *ᵥ tv u v)) (o, y) =
      ∑ u', ∑ v', m o (u', v') * ∑ z, (c *ᵥ tv b u) (u', z) * (c *ᵥ tv (Pi.single z 1) v) (v', y))
    (hkeep : ∀ b : W → ℂ, Q *ᵥ b = b → ∀ (u : W → ℂ) (u' : W),
      Q *ᵥ (fun z => (c *ᵥ tv b u) (u', z)) = fun z => (c *ᵥ tv b u) (u', z))
    {x y : W → ℂ} (hx : IsLoop m c Q x) (hy : IsLoop m c Q y) : IsLoop m c Q (m *ᵥ tv x y) := by
  intro b hb
  set r : W → W → ℂ := fun u' z => (c *ᵥ tv b x) (u', z) with hr
  set S : W → W → ℂ := fun z t => (m *ᵥ (c *ᵥ tv (Pi.single z 1) y)) t with hS
  have hyl : ∀ u' : W, (m *ᵥ (c *ᵥ tv (fun z => r u' z) y)) = m *ᵥ tv (fun z => r u' z) y := fun u' =>
    (hy _ (hkeep b hb x u')).symm
  -- `m c (r ⊗ y) = Σ_z r_z m c (e_z ⊗ y)` and `m (r ⊗ y) = Σ_z r_z m (e_z ⊗ y)`
  have linc : ∀ (u' t : W), (m *ᵥ (c *ᵥ tv (fun z => r u' z) y)) t = ∑ z, r u' z * S z t := fun u' t => by
    have e : tv (fun z => r u' z) y = ∑ z, r u' z • tv (Pi.single z 1) y := by
      funext p
      simp only [tv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single p.1 (fun z _ hz => by simp [Ne.symm hz]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [e, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hS]
  have linm : ∀ (u' t : W), (m *ᵥ tv (fun z => r u' z) y) t = ∑ z, r u' z * ∑ q, m t (z, q) * y q := fun u' t => by
    rw [mulVec_tv_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hmc : ∀ (V : W × W → ℂ) (s : W), (m *ᵥ V) s = ∑ a, ∑ a', m s (a, a') * V (a, a') := fun V s => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  funext w
  have hL : (m *ᵥ tv b (m *ᵥ tv x y)) w =
      ∑ u', ∑ t, m w (u', t) * ∑ z, r u' z * S z t := by
    rw [← assoc_vec ha, hx b hb]
    calc (m *ᵥ tv (m *ᵥ (c *ᵥ tv b x)) y) w
        = ∑ s, ∑ q, m w (s, q) * ((∑ u', ∑ z, m s (u', z) * r u' z) * y q) := by
          rw [mulVec_tv_apply]
          simp only [hmc, hr]
      _ = ∑ u', ∑ z, r u' z * ∑ q, y q * ∑ s, m w (s, q) * m s (u', z) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact sum4_eq ⟨fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1), fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ fun _ => by simp only [Equiv.coe_fn_mk]; ring
      _ = ∑ u', ∑ z, r u' z * ∑ q, y q * ∑ t, m w (u', t) * m t (z, q) := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun z _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [frob_assoc_entries ha]
      _ = ∑ u', ∑ t, m w (u', t) * ∑ z, r u' z * ∑ q, m t (z, q) * y q := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact sum4_eq ⟨fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1), fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩ fun _ => by simp only [Equiv.coe_fn_mk]; ring
      _ = ∑ u', ∑ t, m w (u', t) * (m *ᵥ (c *ᵥ tv (fun z => r u' z) y)) t := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun t _ => ?_
          rw [hyl, linm]
      _ = ∑ u', ∑ t, m w (u', t) * ∑ z, r u' z * S z t := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun t _ => ?_
          rw [linc]
  have hR : (m *ᵥ (c *ᵥ tv b (m *ᵥ tv x y))) w =
      ∑ u', ∑ t, m w (u', t) * ∑ z, r u' z * S z t := by
    calc (m *ᵥ (c *ᵥ tv b (m *ᵥ tv x y))) w
        = ∑ o, ∑ y'', m w (o, y'') * ∑ u', ∑ v', m o (u', v') *
            ∑ z, r u' z * (c *ᵥ tv (Pi.single z 1) y) (v', y'') := by
          rw [hmc]
          refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y'' _ => ?_
          rw [hpass b hb x y o y'']
      _ = ∑ u', ∑ z, r u' z * ∑ v', ∑ y'', (c *ᵥ tv (Pi.single z 1) y) (v', y'') *
            ∑ o, m w (o, y'') * m o (u', v') := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact sum5_eq ⟨fun p => (p.2.2.1, p.2.2.2.2, p.2.2.2.1, p.2.1, p.1), fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.2.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ fun _ => by simp only [Equiv.coe_fn_mk]; ring
      _ = ∑ u', ∑ z, r u' z * ∑ v', ∑ y'', (c *ᵥ tv (Pi.single z 1) y) (v', y'') *
            ∑ t, m w (u', t) * m t (v', y'') := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun z _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun y'' _ => ?_
          rw [frob_assoc_entries ha]
      _ = ∑ u', ∑ t, m w (u', t) * ∑ z, r u' z * S z t := by
          simp only [hS, hmc, Finset.mul_sum, Finset.sum_mul]
          exact sum5_eq ⟨fun p => (p.1, p.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1), fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩ fun _ => by simp only [Equiv.coe_fn_mk]; ring
  rw [hL, hR]

end SymPlGH.Paper.Section15Steps
