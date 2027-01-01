module

public import SymPlGH.Hardness.Ordinary.Chart.OffDiagonal
public import SymPlGH.Util.SharedFacts

/-!
# The stationary triangle blocks in the Walsh basis

See Lemma 35.10. The active factor of a
stationary triangle block is `σ_u(y, w) = χ_u(y) χ_u(w) (-i)^{|y + w|}`; it is
diagonal in the Walsh basis with eigenvalues `μ(u + v)`,
`μ(a) = Σ_w χ_a(w) (-i)^{|w|} = ∏_c (1 - i (-1)^{a_c})` (`sum_sigma_walsh`). The
eigenvalue ratio under a change of one coordinate of `u` is `±i` according to
the bit (`mu_add_unitVec`), which separates all Walsh labels. Hence a matrix
of residual blocks intertwining two stationary blocks for every control has
Walsh transform supported on the matching labels (`walsh_support_of_intertwine`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-- `μ(a) = Σ_w χ_a(w) (-i)^{|w|}`. -/
def mu (a : Cube e) : ℂ := ∑ w, walsh a w * (-Complex.I) ^ hamming w

/-- The factor of `μ` at a bit. -/
def muFactor (t : ZMod 2) : ℂ := 1 + (-Complex.I) * bitSign t

/-- `(-i) ^ |w|` is the product of `(-i) ^ w_c` over the coordinates. -/
theorem neg_I_pow_hamming (w : Cube e) : (-Complex.I) ^ hamming w = ∏ c, (-Complex.I) ^ (w c).val := by
  rw [hamming_eq_sum, Finset.prod_pow_eq_pow_sum]

/-- A Walsh character is the product of the coordinate signs. -/
theorem walsh_eq_prod (a w : Cube e) : walsh a w = ∏ c, bitSign (a c * w c) := by
  rw [walsh, bitSign_sum]

/-- The Walsh eigenvalue `mu a` is the product of its coordinate factors. -/
theorem mu_eq_prod (a : Cube e) : mu a = ∏ c, muFactor (a c) := by
  unfold mu
  simp_rw [walsh_eq_prod, neg_I_pow_hamming, ← Finset.prod_mul_distrib]
  rw [show (∑ x : Cube e, ∏ c, bitSign (a c * x c) * (-Complex.I) ^ (x c).val) =
      ∏ c, ∑ t : ZMod 2, bitSign (a c * t) * (-Complex.I) ^ t.val from
    (Fintype.prod_sum (fun c (t : ZMod 2) => bitSign (a c * t) * (-Complex.I) ^ t.val)).symm]
  refine Finset.prod_congr rfl fun c _ => ?_
  unfold muFactor
  rw [show ∀ g : ZMod 2 → ℂ, ∑ t, g t = g 0 + g 1 from fun g => Fin.sum_univ_two g]
  rcases zmod2_cases (a c) with h | h <;> rw [h]
  · have hv : (1 : ZMod 2).val = 1 := rfl
    simp [bitSign_zero, hv]
  · have h1 : ((1 : ZMod 2) * 1) = 1 := rfl
    have hv : (1 : ZMod 2).val = 1 := rfl
    simp only [mul_zero, bitSign_zero, ZMod.val_zero, pow_zero, mul_one, h1, bitSign_one, hv,
      pow_one]
    ring

/-- Every coordinate factor of the eigenvalue is nonzero. -/
theorem muFactor_ne_zero (t : ZMod 2) : muFactor t ≠ 0 := by
  unfold muFactor
  rcases bitSign_eq t with h | h <;> rw [h]
  · intro h0
    have := congrArg Complex.re h0
    simp at this
  · intro h0
    have := congrArg Complex.re h0
    simp at this

/-- Every Walsh eigenvalue `mu a` is nonzero. -/
theorem mu_ne_zero (a : Cube e) : mu a ≠ 0 := by
  rw [mu_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun c _ => muFactor_ne_zero _

/-- The eigenvalue ratio `μ(a + e_d) / μ(a)`: `i` at a zero bit, `-i` at a one bit. -/
def muRatio (t : ZMod 2) : ℂ := if t = 0 then Complex.I else -Complex.I

/-- Flipping coordinate `d` multiplies the eigenvalue by the ratio at `a_d`. -/
theorem mu_add_unitVec (a : Cube e) (d : Fin e) : mu (a + unitVec d) = muRatio (a d) * mu a := by
  rw [mu_eq_prod, mu_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
  have hrest : ∏ c ∈ Finset.univ.erase d, muFactor ((a + unitVec d) c) =
      ∏ c ∈ Finset.univ.erase d, muFactor (a c) := by
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [add_unitVec_apply, ite_eq_right (Finset.ne_of_mem_erase hc)]
  rw [hrest, add_unitVec_apply, ite_eq_left rfl, ← mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  unfold muRatio muFactor
  rcases zmod2_cases (a d) with h | h <;> rw [h]
  · have h1 : (0 + 1 : ZMod 2) = 1 := rfl
    rw [h1, bitSign_one, bitSign_zero, ite_eq_left rfl]
    linear_combination Complex.I_sq
  · have h1 : (1 + 1 : ZMod 2) = 0 := rfl
    rw [h1, bitSign_one, bitSign_zero, ite_eq_right (by decide)]
    linear_combination Complex.I_sq

/-- The eigenvalue ratios at the two bits differ. -/
theorem muRatio_ne {t t' : ZMod 2} (h : t ≠ t') : muRatio t ≠ muRatio t' := by
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl
  · exact absurd rfl h
  · unfold muRatio; rw [ite_eq_left rfl, ite_eq_right (by decide)]
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  · unfold muRatio; rw [ite_eq_right (by decide), ite_eq_left rfl]
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  · exact absurd rfl h

/-- The stationary active factor `σ_u(y, w) = χ_u(y) χ_u(w) (-i)^{|y + w|}`. -/
def sigmaU (u y w : Cube e) : ℂ := walsh u y * walsh u w * (-Complex.I) ^ hamming (y + w)

/-- **The stationary factor is diagonal in the Walsh basis.** -/
theorem sum_sigma_walsh (u v y : Cube e) :
    ∑ w, sigmaU u y w * walsh v w = walsh v y * mu (u + v) := by
  unfold sigmaU mu
  rw [← Equiv.sum_comp (Equiv.addLeft y)]
  simp only [Equiv.coe_addLeft]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hy : y + (y + w) = w := by rw [← add_assoc, cube_add_self, zero_add]
  rw [hy, walsh_add_right u y w, walsh_add_right v y w, walsh_add_left u v w]
  have h1 := walsh_mul_self u y
  linear_combination (walsh v y * walsh u w * walsh v w * (-Complex.I) ^ hamming w) * h1

/-- The stationary factor is diagonal in the Walsh basis with eigenvalue `mu (u + v)`. -/
theorem sum_walsh_sigma (u v y : Cube e) :
    ∑ x, walsh v x * sigmaU u x y = walsh v y * mu (u + v) := by
  rw [← sum_sigma_walsh u v y]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold sigmaU
  rw [add_comm x y]; ring

/-- A fourfold sum may be taken with the last two indices outermost. -/
alias sum_reorder4 := SymPlGH.Shared.ptSum4_swap

/-- The Walsh transform at `v, v'` of `∑ q' K q' · (F q' * σ)` is the sum over `q'` of `K q'` times
    the sum over `y` of the transform of `F q' · y` at `v` in its first argument times the
    transform of `σ y` at `v'`. -/
theorem transform_left {ι : Type*} [Fintype ι] (K : ι → ℂ) (F : ι → Cube e → Cube e → ℂ)
    (σ : Cube e → Cube e → ℂ) (v v' : Cube e) :
    ∑ x, ∑ w, walsh v x * (∑ q', ∑ y, K q' * F q' x y * σ y w) * walsh v' w =
      ∑ q', K q' * ∑ y, (∑ x, walsh v x * F q' x y) * (∑ w, σ y w * walsh v' w) := by
  have lhs : ∀ x w, walsh v x * (∑ q', ∑ y, K q' * F q' x y * σ y w) * walsh v' w =
      ∑ q', ∑ y, K q' * (walsh v x * F q' x y) * (σ y w * walsh v' w) := by
    intro x w
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [lhs]
  rw [sum_reorder4]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The Walsh transform at `v, v'` of `∑ p' K p' · (σ * F p')` is the sum over `p'` of `K p'` times
    the sum over `y` of the transform of `σ · y` at `v` in its first argument times the transform
    of `F p' y` at `v'`. -/
theorem transform_right {ι : Type*} [Fintype ι] (K : ι → ℂ) (F : ι → Cube e → Cube e → ℂ)
    (σ : Cube e → Cube e → ℂ) (v v' : Cube e) :
    ∑ x, ∑ w, walsh v x * (∑ p', ∑ y, K p' * σ x y * F p' y w) * walsh v' w =
      ∑ p', K p' * ∑ y, (∑ x, walsh v x * σ x y) * (∑ w, F p' y w * walsh v' w) := by
  have lhs : ∀ x w, walsh v x * (∑ p', ∑ y, K p' * σ x y * F p' y w) * walsh v' w =
      ∑ p', ∑ y, K p' * (walsh v x * σ x y) * (F p' y w * walsh v' w) := by
    intro x w
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [lhs]
  rw [sum_reorder4]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The two-variable Walsh transform. -/
def walsh2 (F : Cube e → Cube e → ℂ) (v v' : Cube e) : ℂ :=
  ∑ x, ∑ y, walsh v x * F x y * walsh v' y

/-- **Intertwining of stationary blocks forces matching Walsh labels**
(Lemma 35.10). -/
theorem walsh_support_of_intertwine {s : ℕ} (K : Fin s → Fin s → ℂ) (hK : ∀ p q, K p q ≠ 0)
    (F : Fin s → Fin s → Cube e → Cube e → ℂ) (Ri Rj : Fin s → Fin s → ℂ) (cR : ℂ) (hcR : cR ≠ 0)
    (hRj : ∀ q' q'', ∑ q, Rj q' q * star (Rj q'' q) = if q' = q'' then cR else 0)
    (ui uj : Cube e → Cube e) (σi σj : Fin e → Fin e)
    (hui0 : ui 0 = 0) (huj0 : uj 0 = 0)
    (huie : ∀ c, ui (unitVec c) = unitVec (σi c)) (huje : ∀ c, uj (unitVec c) = unitVec (σj c))
    (hint : ∀ z' p q x w, ∑ q', ∑ y, K p q' * Rj q' q * F p q' x y * sigmaU (uj z') y w =
      ∑ p', ∑ y, Ri p p' * K p' q * sigmaU (ui z') x y * F p' q y w)
    (p q : Fin s) (v v' : Cube e) (c : Fin e) (hc : v (σi c) ≠ v' (σj c)) :
    walsh2 (F p q) v v' = 0 := by
  -- the transformed relation at a control `z'`
  have htr : ∀ z' q, mu (uj z' + v') * ∑ q', K p q' * Rj q' q * walsh2 (F p q') v v' =
      mu (ui z' + v) * ∑ p', Ri p p' * K p' q * walsh2 (F p' q) v v' := by
    intro z' q
    have h : ∑ x, ∑ w, walsh v x *
        (∑ q', ∑ y, K p q' * Rj q' q * F p q' x y * sigmaU (uj z') y w) * walsh v' w =
        ∑ x, ∑ w, walsh v x *
        (∑ p', ∑ y, Ri p p' * K p' q * sigmaU (ui z') x y * F p' q y w) * walsh v' w :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by rw [hint z' p q x w]
    rw [transform_left (fun q' => K p q' * Rj q' q) (fun q' => F p q') (sigmaU (uj z')),
      transform_right (fun p' => Ri p p' * K p' q) (fun p' => F p' q) (sigmaU (ui z'))] at h
    simp_rw [sum_sigma_walsh, sum_walsh_sigma] at h
    have hl : ∀ q', ∑ y, (∑ x, walsh v x * F p q' x y) * (walsh v' y * mu (uj z' + v')) =
        mu (uj z' + v') * walsh2 (F p q') v v' := by
      intro q'
      unfold walsh2
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hr : ∀ p', ∑ y, (walsh v y * mu (ui z' + v)) * (∑ w, F p' q y w * walsh v' w) =
        mu (ui z' + v) * walsh2 (F p' q) v v' := by
      intro p'
      unfold walsh2
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hl, hr] at h
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show (∑ q', K p q' * Rj q' q * (mu (uj z' + v') * walsh2 (F p q') v v')) =
      ∑ q', mu (uj z' + v') * (K p q' * Rj q' q * walsh2 (F p q') v v') from
        Finset.sum_congr rfl fun q' _ => by ring] at h
    rw [show (∑ p', Ri p p' * K p' q * (mu (ui z' + v) * walsh2 (F p' q) v v')) =
      ∑ p', mu (ui z' + v) * (Ri p p' * K p' q * walsh2 (F p' q) v v') from
        Finset.sum_congr rfl fun p' _ => by ring] at h
    exact h
  -- the ratio argument
  have hX : ∀ q, ∑ q', K p q' * Rj q' q * walsh2 (F p q') v v' = 0 := by
    intro q
    have h0 := htr 0 q
    have h1 := htr (unitVec c) q
    rw [huj0, hui0, zero_add, zero_add] at h0
    rw [huje, huie, add_comm, mu_add_unitVec, add_comm (unitVec (σi c)), mu_add_unitVec] at h1
    set X := ∑ q', K p q' * Rj q' q * walsh2 (F p q') v v'
    set Y := ∑ p', Ri p p' * K p' q * walsh2 (F p' q) v v'
    have h2 : mu v' * X * (muRatio (v' (σj c)) - muRatio (v (σi c))) = 0 := by
      linear_combination h1 - muRatio (v (σi c)) * h0
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left (mu_ne_zero v')
    · exact absurd (sub_eq_zero.mp h3) (muRatio_ne (Ne.symm hc))
  -- invert the residual matrix
  have hG : ∀ q'', K p q'' * walsh2 (F p q'') v v' = 0 := by
    intro q''
    have h' : ∑ q', K p q' * walsh2 (F p q') v v' * (∑ q, Rj q' q * star (Rj q'' q)) = 0 := by
      have e1 : ∑ q', K p q' * walsh2 (F p q') v v' * (∑ q, Rj q' q * star (Rj q'' q)) =
          ∑ q, (∑ q', K p q' * Rj q' q * walsh2 (F p q') v v') * star (Rj q'' q) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
      rw [e1]
      simp [hX]
    simp_rw [hRj] at h'
    rw [Finset.sum_eq_single q''] at h'
    · rw [ite_eq_left rfl] at h'
      exact (mul_eq_zero.mp h').resolve_right hcR
    · intro b _ hb; rw [ite_eq_right hb, mul_zero]
    · simp
  exact (mul_eq_zero.mp (hG q)).resolve_left (hK p q)

end SymPlGH.Hardness.Ordinary.Chart
