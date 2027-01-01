module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The `*`-law of an action read at the pins (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `blocks_proj_apply`: the blocks of a passage with checkerboard block projections satisfy `Bᴴ B = B` entrywise;
* `pinned_star_invert`: a pinned law `Σ_k c̄((z,t),(s,k)) L(s; w, k, y) = Σ_k c̄((z,t),(s,k)) Σ_k' G_s(k,k')
  conj L(t; y, k', w)` for a unitary `c` with projection blocks gives `L(s; w, k₀, y) = Σ_(t,k') T conj L(t; y, k', w)`
  with `T = Σ_k c((k,t),(s,k₀)) G_s(k,k')`;
* `star_of_column_star`: the action `A_(s,v)(y', y) = a L(s; e y', kp v, e y)` then has the `*`-law
  `A_xᴴ = Σ_v (ā / a) conj T(x, v) A_v`;
* `Codes.star_of_mul_unit`: the star `S(w', w) = Σ_v conj μ(v, (w, w')) (emb embᴴ υ)(v)` of a product and a unit read
  at the coordinates restricts to the cup `mᴴ η` of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine

/-- **The blocks of a passage with checkerboard block projections are projections**, entrywise:
`Σ_z conj c((z,t),(s,k)) c((z,t),(s,k₀)) = c((k,t),(s,k₀))`. -/
theorem blocks_proj_apply {X Cc : Type} [Fintype X] [DecidableEq X] [Fintype Cc] [DecidableEq Cc]
    (pass : Matrix (X × Cc) (Cc × X) ℂ) (hc : CheckerboardBlockProjections pass) (t s : Cc) (k k₀ : X) :
    ∑ z, star (pass (z, t) (s, k)) * pass (z, t) (s, k₀) = pass (k, t) (s, k₀) := by
  have hp := hc.rowProduct t s s
  rw [ite_eq_left rfl] at hp
  have e := congrFun (congrFun hp k) k₀
  rw [Matrix.mul_apply] at e
  refine (Finset.sum_congr rfl fun z _ => ?_).trans e
  have hh := congrFun (congrFun (hc.hermitian t s) k) z
  rw [conjTranspose_apply] at hh
  exact congrArg (· * _) hh

/-- **A pinned law with block projections inverts to a `*`-law of the columns**: from
`Σ_k c̄((z,t),(s,k)) L(s; w, (k, y)) = Σ_k c̄((z,t),(s,k)) Σ_k' G_s(k,k') conj L(t; y, (k', w))` for a unitary `c`
whose blocks are projections, `L(s; w, (k₀, y)) = Σ_(t,k') (Σ_k c((k,t),(s,k₀)) G_s(k,k')) conj L(t; y, (k', w))`. -/
theorem pinned_star_invert {P Z W : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype W]
    (c : Matrix (Z × P) (P × Z) ℂ) (hc : cᴴ * c = 1)
    (hB : ∀ (t s : P) (k k₀ : Z), ∑ z, star (c (z, t) (s, k)) * c (z, t) (s, k₀) = c (k, t) (s, k₀))
    (L : P → W → Z → W → ℂ) (G : P → Z → Z → ℂ)
    (hpin : ∀ s z t w y, ∑ k, star (c (z, t) (s, k)) * L s w k y =
      ∑ k, star (c (z, t) (s, k)) * ∑ k', G s k k' * star (L t y k' w))
    (s : P) (k₀ : Z) (w y : W) :
    L s w k₀ y = ∑ t, ∑ k', (∑ k, c (k, t) (s, k₀) * G s k k') * star (L t y k' w) := by
  have hl : ∀ k, ∑ zt : Z × P, c zt (s, k₀) * star (c zt (s, k)) = if k = k₀ then 1 else 0 := by
    intro k
    have e := congrFun (congrFun hc (s, k)) (s, k₀)
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    simp only [conjTranspose_apply, Prod.mk.injEq, true_and] at e
    rw [← e]
    exact Finset.sum_congr rfl fun zt _ => mul_comm _ _
  calc L s w k₀ y = ∑ k, (if k = k₀ then 1 else 0) * L s w k y := by simp
    _ = ∑ zt : Z × P, c zt (s, k₀) * ∑ k, star (c zt (s, k)) * L s w k y := by
        simp only [← hl, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ zt : Z × P, c zt (s, k₀) * ∑ k, star (c zt (s, k)) * ∑ k', G s k k' * star (L zt.2 y k' w) := by
        exact Finset.sum_congr rfl fun zt _ => by rw [hpin s zt.1 zt.2 w y]
    _ = ∑ t, ∑ k', (∑ k, c (k, t) (s, k₀) * G s k k') * star (L t y k' w) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hR : ∀ k', (∑ k, c (k, t) (s, k₀) * G s k k') * star (L t y k' w) =
            ∑ k, ∑ z, c (z, t) (s, k₀) * star (c (z, t) (s, k)) * G s k k' * star (L t y k' w) := by
          intro k'
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hB t s k k₀, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
        simp only [hR]
        have hL : ∀ z, c (z, t) (s, k₀) * ∑ k, star (c (z, t) (s, k)) * ∑ k', G s k k' * star (L t y k' w) =
            ∑ k, ∑ k', c (z, t) (s, k₀) * star (c (z, t) (s, k)) * G s k k' * star (L t y k' w) := by
          intro z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k' _ => by ring
        simp only [hL]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        exact Finset.sum_comm

/-- **The `*`-law of an action read from a map with a `*`-law of its columns**: for `A_(s, v)(y', y) =
a L(s; e y', kp v, e y)` and `L(s; w, k₀, y) = Σ_(t,k') T(s,k₀,t,k') conj L(t; y, k', w)`,
`A_xᴴ = Σ_v (ā / a) conj T(x, v) A_v`. -/
theorem star_of_column_star {P Vk Hh W O : Type} [Fintype P] [Fintype Vk] [Fintype Hh] (kp : Vk ≃ Hh)
    (e : O ≃ W) (a : ℂ) (ha : a ≠ 0) (L : P → W → Hh → W → ℂ) (T : P → Hh → P → Hh → ℂ)
    (hL : ∀ s k₀ w y, L s w k₀ y = ∑ t, ∑ k', T s k₀ t k' * star (L t y k' w))
    (A : P × Vk → Matrix O O ℂ) (hA : ∀ x y' y, A x y' y = a * L x.1 (e y') (kp x.2) (e y)) (x : P × Vk) :
    (A x)ᴴ = ∑ v : P × Vk, (star a / a * star (T x.1 (kp x.2) v.1 (kp v.2))) • A v := by
  ext y' y
  rw [conjTranspose_apply, hA, hL, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, hA, star_mul', star_sum, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← kp.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp

/-- **The star coefficient of a turned action is the star of the product against the unit of the coordinates**:
with `μ(v, ((s,k₁),(t,v₂))) = a Σ_x m(v; s, x, v₂) c(x,t,s,k₁)`, `υ(p,v) = b Σ_z u(p,v; p,z)` and both pin-diagonal,
`(κ̄/κ) conj(Σ_k c(k,t,s,k₀) Σ_(z,m) conj u(m; s, z) m(m; s, k, k')) = Σ_v conj μ(v, ((s,k₀),(t,k'))) υ(v)`. -/
theorem star_bridge {P Vk Hh Uk U1 : Type} [Fintype P] [DecidableEq P] [Fintype Vk] [Fintype Hh] [Fintype Uk]
    [Fintype U1] (kp : Vk ≃ Hh) (ku : Uk ≃ U1) (a b κ : ℂ) (hk : star κ / κ = star a * b)
    (mu : P → Hh → P → Hh → Hh → ℂ) (u0 : P → Hh → P → U1 → ℂ) (c : Hh → P → P → Hh → ℂ)
    (hmu : ∀ p h s k k', p ≠ s → mu p h s k k' = 0) (hu0 : ∀ p h s z, p ≠ s → u0 p h s z = 0)
    (mulW : P × Vk → (P × Vk) × (P × Vk) → ℂ) (unitW : P × Vk → ℂ)
    (hmulW : ∀ v s k₁ t v₂, mulW v ((s, k₁), (t, v₂)) =
      a * ∑ x, mu v.1 (kp v.2) s (kp x) (kp v₂) * c (kp x) t s (kp k₁))
    (hunitW : ∀ p v, unitW (p, v) = b * ∑ z, u0 p (kp v) p (ku z)) (t s : P) (k' k₀ : Vk) :
    star κ / κ * star (∑ k, c k t s (kp k₀) * ∑ z₀, ∑ m : P × Hh, star (u0 m.1 m.2 s z₀) * mu m.1 m.2 s k (kp k')) =
      ∑ u, star (mulW u ((s, k₀), (t, k'))) * unitW u := by
  rw [hk, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [hmulW, hunitW, star_mul', star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [← kp.sum_comp]
    have hL : ∀ i z₀, ∑ i₁ : P × Hh, star a * b * (star (c (kp i) t s (kp k₀)) *
        (u0 i₁.1 i₁.2 s z₀ * star (mu i₁.1 i₁.2 s (kp i) (kp k')))) =
        ∑ x, star a * b * (star (c (kp i) t s (kp k₀)) * (u0 s (kp x) s z₀ * star (mu s (kp x) s (kp i) (kp k')))) := by
      intro i z₀
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s (fun p _ hp => Finset.sum_eq_zero fun h _ => by
        rw [hu0 p h s z₀ hp]; ring) (fun h => absurd (Finset.mem_univ s) h), ← kp.sum_comp]
    simp only [hL]
    rw [Finset.sum_congr rfl fun i _ => (ku.sum_comp _).symm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro p _ hp
    simp only [hmulW, hunitW]
    simp [hmu p _ s _ _ hp]
  · intro h; exact absurd (Finset.mem_univ s) h

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Codes

/-- **The star of the coordinates restricting to the cup of a code**: for the product and unit of a code read at the
coordinates (`embᴴ μ (emb ⊗ emb) = m`, `embᴴ υ = η`), the star `S(w', w) = Σ_v conj μ(v, (w, w')) (emb embᴴ υ)(v)`
satisfies `(embᴴ S emb̄)(c, h) = (mᴴ η)((h, c))`. -/
theorem star_of_mul_unit {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (emb : Matrix X H ℂ) (μ : Matrix X (X × X) ℂ) (υ : Matrix X Unit ℂ) (m : Matrix H (H × H) ℂ)
    (η : Matrix H Unit ℂ) (hm : embᴴ * μ * (emb ⊗ₖ emb) = m) (hη : embᴴ * υ = η) (c h : H) :
    (embᴴ * Matrix.of (fun w' w => ∑ v, star (μ v (w, w')) * (emb * embᴴ * υ) v ()) * emb.map (starRingEnd ℂ)) c h =
      (mᴴ * η) (h, c) () := by
  have e : mᴴ * η = (emb ⊗ₖ emb)ᴴ * (μᴴ * (emb * embᴴ * υ)) := by
    rw [← hm, ← hη, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, Matrix.map_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun v _ => ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [starRingEnd_apply]; ring

end SymPlGH.Evaluation.Odd.Codes
