module

public import SymPlGH.Hardness.Sorted.PumpOneAnnulus

/-!
# The class-level value of the annulus is `Φ`

See Section 28: with negative edges replaced by `N' - 1` edges,
each signed pair contributes `N'` to the degree, so every new incidence
sum is neutral at the full period, and the scale `q⁻³` is known. Through a
periodic lift `ι B(x,z) = c ξ_x η_z H(a_x, b_z)` with full period
`h = m + 1`, every vertex of the annulus meets `h` (rows) or `2h`
(columns) edges, so all phases cancel, the sums over colours become sums
over classes with the class sizes as factors, and the conjugate entries
are the `m`-th powers of the core entries. The result is `Φ_H` of the
class-level value of the inner piece (`ann_read`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Classical ComplexConjugate

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The nonzero constant of the annulus reading. -/
def annConst (m : ℕ) : ℂ :=
  P.scale ^ (4 * (m + 1)) * (P.rowSize : ℂ) ^ 2 * (P.colSize : ℂ) ^ 2 * (P.order : ℂ) ^ 3

/-- The annulus constant is nonzero. -/
theorem annConst_ne_zero (m : ℕ) : annConst ι P m ≠ 0 := by
  unfold annConst
  have h1 := pow_ne_zero (4 * (m + 1)) P.scale_ne_zero
  have h2 : (P.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.rowSize_pos.ne'
  have h3 : (P.colSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.colSize_pos.ne'
  have h4 : (P.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.order_pos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h2)) (pow_ne_zero _ h3))
    (pow_ne_zero _ h4)

/-- **The annulus reads as `Φ`** of the class-level value of the inner
piece. -/
theorem ann_read (m : ℕ) (hm : P.period = m + 1) {X : (Fin 2 → Fin l ⊕ Fin r) → K}
    (Xq : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hX : ∀ s s', ι (X ![Sum.inl s, Sum.inl s']) = Xq (P.rowClass s) (P.rowClass s'))
    (x₁ x₂ : Fin l) :
    ι (ann (Matrix.of B) m X ![Sum.inl x₁, Sum.inl x₂]) =
      annConst ι P m * Channel.phi P.core Xq (P.rowClass x₁) (P.rowClass x₂) := by
  have hrp : ∀ x, P.rowPhase x ^ (m + 1) = 1 := fun x => hm ▸ P.rowPhase_pow_period x
  have hcp : ∀ y, P.colPhase y ^ (m + 1) = 1 := fun y => hm ▸ P.colPhase_pow_period y
  have hcore : ∀ a b, conj (P.core a b) = P.core a b ^ m := fun a b => by
    have := star_eq_pow_pred_of_torsion (Nat.succ_pos m) (hm ▸ P.core_pow_period a b)
    simpa using this
  set S := P.scale
  let H := P.core
  let rc := P.rowClass
  let cc := P.colClass
  -- the class-level summand
  let G : Fin P.order → Fin P.order → Fin P.order → Fin P.order → ℂ := fun k k' a b =>
    Xq a b * ((H (rc x₁) k * H (rc x₂) k ^ m * H (rc x₁) k' ^ m * H (rc x₂) k') *
      (H a k ^ m * H a k' * H b k * H b k' ^ m))
  have term : ∀ z z' s s', ι (X ![Sum.inl s, Sum.inl s'] *
      ((Matrix.of B x₁ z * Matrix.of B x₂ z ^ m * Matrix.of B x₁ z' ^ m * Matrix.of B x₂ z') *
        (Matrix.of B s z ^ m * Matrix.of B s z' * Matrix.of B s' z * Matrix.of B s' z' ^ m))) =
      S ^ (4 * (m + 1)) * G (cc z) (cc z') (rc s) (rc s') := by
    intro z z' s s'
    simp only [map_mul, map_pow, Matrix.of_apply, hX]
    simp only [P.entry]
    calc _ = S ^ (4 * (m + 1)) * (P.rowPhase x₁ ^ (m + 1)) * (P.rowPhase x₂ ^ (m + 1)) *
          (P.rowPhase s ^ (m + 1)) * (P.rowPhase s' ^ (m + 1)) * (P.colPhase z ^ (m + 1)) ^ 2 *
          (P.colPhase z' ^ (m + 1)) ^ 2 * G (cc z) (cc z') (rc s) (rc s') := by
          simp only [G, H, rc, cc]; ring
      _ = _ := by rw [hrp, hrp, hrp, hrp, hcp, hcp]; ring
  rw [ann_apply, map_sum]
  simp only [map_sum, term]
  -- sums over colours become sums over classes
  have hsum : ∑ z, ∑ z', ∑ s, ∑ s', S ^ (4 * (m + 1)) * G (cc z) (cc z') (rc s) (rc s') =
      S ^ (4 * (m + 1)) * ((P.colSize : ℂ) ^ 2 * (P.rowSize : ℂ) ^ 2) *
        ∑ k, ∑ k', ∑ a, ∑ b, G k k' a b := by
    have inner : ∀ k k' a, ∑ s', S ^ (4 * (m + 1)) * G k k' a (rc s') =
        (P.rowSize : ℂ) * ∑ b, S ^ (4 * (m + 1)) * G k k' a b := fun k k' a => by
      rw [P.sum_rowClass (fun b => S ^ (4 * (m + 1)) * G k k' a b), nsmul_eq_mul]
    have inner2 : ∀ k k', ∑ s, ∑ s', S ^ (4 * (m + 1)) * G k k' (rc s) (rc s') =
        (P.rowSize : ℂ) * ((P.rowSize : ℂ) * ∑ a, ∑ b, S ^ (4 * (m + 1)) * G k k' a b) := by
      intro k k'
      simp only [inner]
      rw [P.sum_rowClass (fun a => (P.rowSize : ℂ) * ∑ b, S ^ (4 * (m + 1)) * G k k' a b),
        nsmul_eq_mul, ← Finset.mul_sum]
    have inner3 : ∀ k, ∑ z', ∑ s, ∑ s', S ^ (4 * (m + 1)) * G k (cc z') (rc s) (rc s') =
        (P.colSize : ℂ) * ∑ k', (P.rowSize : ℂ) * ((P.rowSize : ℂ) *
          ∑ a, ∑ b, S ^ (4 * (m + 1)) * G k k' a b) := by
      intro k
      simp only [inner2]
      rw [P.sum_colClass (fun k' => (P.rowSize : ℂ) * ((P.rowSize : ℂ) *
          ∑ a, ∑ b, S ^ (4 * (m + 1)) * G k k' a b)), nsmul_eq_mul]
    simp only [inner3]
    rw [P.sum_colClass (fun k => (P.colSize : ℂ) * ∑ k', (P.rowSize : ℂ) * ((P.rowSize : ℂ) *
          ∑ a, ∑ b, S ^ (4 * (m + 1)) * G k k' a b)), nsmul_eq_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsum]
  -- the class sum is `q³ Φ`
  have hphi : ∑ k, ∑ k', ∑ a, ∑ b, G k k' a b =
      (P.order : ℂ) ^ 3 * Channel.phi P.core Xq (rc x₁) (rc x₂) := by
    have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
    rw [Channel.phi_apply, Fintype.card_fin, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr P.order_pos.ne'), one_pow, one_mul]
    rw [Channel.sum4 (fun k k' b a => G k k' a b), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Channel.annulus, Channel.w, map_mul, Complex.conj_conj, Finset.sum_mul]
    simp only [hcore]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    simp only [G, H, rc]
    ring
  rw [hphi, annConst]
  ring

end SymPlGH.Hardness.Sorted.PumpOne
