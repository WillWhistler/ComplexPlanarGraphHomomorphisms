module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset

@[expose] public section

noncomputable section

/-!
# Quadratic phases on a coset of a finite abelian group

A function `z` of absolute value one on a coset `a₀ + K` of a subgroup `K` of an
abelian group is a quadratic phase when its second difference

  `B(u, v) = z(a + u + v) z(a) / (z(a + u) z(a + v))`,  `u, v ∈ K`,

does not depend on the base point `a` of the coset. This file proves that this
holds if and only if `B` (read at one base point) is a bicharacter of `K`, if and
only if every third difference is `1`, if and only if `u ↦ z(a₀ + u) / z(a₀)` is a
quadratic phase on `K` in the sense of the library (`GroupCopyQuadraticPhase`).
The bicharacter is symmetric and takes values of absolute value one.
-/

namespace SymPlGH.Paper.QuadraticPhase

open SymPlGH.Core

variable {A : Type*} [AddCommGroup A]

/-- The second difference of `z` at the base point `a` in the directions `u, v`. -/
noncomputable def secondDiff (z : A → ℂ) (a u v : A) : ℂ :=
  z (a + u + v) * z a / (z (a + u) * z (a + v))

/-- The third difference: the change of the second difference when the base
point moves by `c`. -/
noncomputable def thirdDiff (z : A → ℂ) (a u v c : A) : ℂ :=
  secondDiff z (a + c) u v / secondDiff z a u v

/-- `z` is a **quadratic phase** on the coset `a₀ + K`: it has absolute value one
there, and its second difference in directions of `K` does not depend on the
base point in the coset. -/
structure IsQuadraticPhase (K : AddSubgroup A) (a₀ : A) (z : A → ℂ) : Prop where
  norm_one : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1
  base : ∀ c ∈ K, ∀ u ∈ K, ∀ v ∈ K, secondDiff z (a₀ + c) u v = secondDiff z a₀ u v

/-- The bicharacter of `z` on `a₀ + K`: the second difference at `a₀`. -/
noncomputable abbrev bichar (z : A → ℂ) (a₀ : A) (u v : A) : ℂ := secondDiff z a₀ u v

/-- The normalized phase `u ↦ z(a₀ + u) / z(a₀)` on `K`. -/
noncomputable def normalized (K : AddSubgroup A) (a₀ : A) (z : A → ℂ) : K → ℂ :=
  fun u => z (a₀ + u.val) / z a₀

section Basic

variable {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}

theorem ne_zero_of_norm (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) {u : A} (hu : u ∈ K) :
    z (a₀ + u) ≠ 0 := by
  intro h
  have := hn u hu
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem ne_zero_base (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) : z a₀ ≠ 0 := by
  have := ne_zero_of_norm hn K.zero_mem
  rwa [add_zero] at this

/-- The second difference is symmetric. -/
theorem secondDiff_comm (a u v : A) : secondDiff z a u v = secondDiff z a v u := by
  unfold secondDiff
  rw [add_right_comm a u v, mul_comm (z (a + u))]

/-- Moving the base point: `B_{a₀ + c}(u, v) = B_{a₀}(c + u, v) / B_{a₀}(c, v)`. -/
theorem secondDiff_shift (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) {c u v : A} (hc : c ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) :
    secondDiff z (a₀ + c) u v = secondDiff z a₀ (c + u) v / secondDiff z a₀ c v := by
  have h0 := ne_zero_base hn
  have hc' := ne_zero_of_norm hn hc
  have hv' := ne_zero_of_norm hn hv
  have hcu := ne_zero_of_norm hn (K.add_mem hc hu)
  have hcv := ne_zero_of_norm hn (K.add_mem hc hv)
  have hcuv := ne_zero_of_norm hn (K.add_mem (K.add_mem hc hu) hv)
  unfold secondDiff
  have e1 : a₀ + c + u + v = a₀ + (c + u + v) := by abel
  have e2 : a₀ + c + u = a₀ + (c + u) := by abel
  have e3 : a₀ + c + v = a₀ + (c + v) := by abel
  have e4 : a₀ + (c + u) + v = a₀ + (c + u + v) := by abel
  rw [e1, e2, e3, e4]
  field_simp

theorem secondDiff_ne_zero (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) {c u v : A} (hc : c ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) : secondDiff z (a₀ + c) u v ≠ 0 := by
  have h1 := ne_zero_of_norm hn (K.add_mem (K.add_mem hc hu) hv)
  have h2 := ne_zero_of_norm hn hc
  have h3 := ne_zero_of_norm hn (K.add_mem hc hu)
  have h4 := ne_zero_of_norm hn (K.add_mem hc hv)
  unfold secondDiff
  rw [show a₀ + c + u + v = a₀ + (c + u + v) by abel, show a₀ + c + u = a₀ + (c + u) by abel,
    show a₀ + c + v = a₀ + (c + v) by abel]
  exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

theorem bichar_ne_zero (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) {u v : A} (hu : u ∈ K) (hv : v ∈ K) :
    bichar z a₀ u v ≠ 0 := by
  have := secondDiff_ne_zero hn K.zero_mem hu hv
  rwa [add_zero] at this

/-- The second difference has absolute value one. -/
theorem norm_secondDiff (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) {c u v : A} (hc : c ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) : ‖secondDiff z (a₀ + c) u v‖ = 1 := by
  unfold secondDiff
  rw [show a₀ + c + u + v = a₀ + (c + u + v) by abel, show a₀ + c + u = a₀ + (c + u) by abel,
    show a₀ + c + v = a₀ + (c + v) by abel, norm_div, norm_mul, norm_mul,
    hn _ (K.add_mem (K.add_mem hc hu) hv), hn _ hc, hn _ (K.add_mem hc hu), hn _ (K.add_mem hc hv)]
  norm_num

end Basic

section Equivalences

variable {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}

/-- `B` is additive in its first argument. -/
def BicharLeft (K : AddSubgroup A) (a₀ : A) (z : A → ℂ) : Prop :=
  ∀ u ∈ K, ∀ u' ∈ K, ∀ v ∈ K, bichar z a₀ (u + u') v = bichar z a₀ u v * bichar z a₀ u' v

theorem IsQuadraticPhase.bicharLeft (h : IsQuadraticPhase K a₀ z) : BicharLeft K a₀ z := by
  intro u hu u' hu' v hv
  have hs := secondDiff_shift h.norm_one hu hu' hv
  rw [h.base u hu u' hu' v hv] at hs
  have hne := bichar_ne_zero h.norm_one hu hv
  unfold bichar
  rw [eq_div_iff hne] at hs
  rw [← hs, mul_comm]

theorem isQuadraticPhase_of_bicharLeft (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1)
    (hB : BicharLeft K a₀ z) : IsQuadraticPhase K a₀ z := by
  refine ⟨hn, fun c hc u hu v hv => ?_⟩
  rw [secondDiff_shift hn hc hu hv]
  have e := hB c hc u hu v hv
  unfold bichar at e
  rw [e]
  have hne : secondDiff z a₀ c v ≠ 0 := bichar_ne_zero hn hc hv
  field_simp

/-- `B` is additive in its second argument as well. -/
theorem IsQuadraticPhase.bichar_add_right (h : IsQuadraticPhase K a₀ z) {u v v' : A}
    (hu : u ∈ K) (hv : v ∈ K) (hv' : v' ∈ K) :
    bichar z a₀ u (v + v') = bichar z a₀ u v * bichar z a₀ u v' := by
  unfold bichar
  rw [secondDiff_comm, secondDiff_comm (v := v), secondDiff_comm (v := v')]
  exact h.bicharLeft v hv v' hv' u hu

/-- **The bicharacter of a quadratic phase** (Lemma 10.8): for a function of
absolute value one on a coset `a₀ + K`, the following are equivalent:
1. it is a quadratic phase (the second difference does not depend on the base point);
2. its second difference at `a₀` is additive in the first argument (hence, being
   symmetric, a symmetric bicharacter of `K`);
3. every third difference in directions of `K`, at every base point of the coset, is `1`;
4. the normalized phase `u ↦ z(a₀ + u)/z(a₀)` is a quadratic phase on `K` in the sense of
   the library (`GroupCopyQuadraticPhase`). -/
theorem isQuadraticPhase_tfae (hn : ∀ u ∈ K, ‖z (a₀ + u)‖ = 1) :
    [IsQuadraticPhase K a₀ z,
      BicharLeft K a₀ z,
      (∀ c ∈ K, ∀ u ∈ K, ∀ v ∈ K, ∀ c' ∈ K, thirdDiff z (a₀ + c) u v c' = 1),
      GroupCopyQuadraticPhase K (normalized K a₀ z)].TFAE := by
  have h0 := ne_zero_base hn
  -- the polarization of the normalized phase is the second difference at `a₀`
  have hpol : ∀ x y : K, groupCopyPolarization K (normalized K a₀ z) x y = bichar z a₀ x y := by
    intro x y
    have hx := ne_zero_of_norm hn x.2
    have hy := ne_zero_of_norm hn y.2
    unfold groupCopyPolarization normalized bichar secondDiff
    rw [AddSubgroup.coe_add, ← add_assoc]
    field_simp
  tfae_have 1 → 2 := fun h => h.bicharLeft
  tfae_have 2 → 1 := isQuadraticPhase_of_bicharLeft hn
  tfae_have 1 → 3 := by
    intro h c hc u hu v hv c' hc'
    unfold thirdDiff
    rw [add_assoc, h.base _ (K.add_mem hc hc') u hu v hv, h.base c hc u hu v hv,
      div_self (bichar_ne_zero hn hu hv)]
  tfae_have 3 → 1 := by
    intro h
    refine ⟨hn, fun c hc u hu v hv => ?_⟩
    have e := h 0 K.zero_mem u hu v hv c hc
    unfold thirdDiff at e
    rw [add_zero] at e
    rwa [div_eq_one_iff_eq (by simpa using secondDiff_ne_zero hn K.zero_mem hu hv)] at e
  tfae_have 2 → 4 := by
    intro hB
    have hq := isQuadraticPhase_of_bicharLeft hn hB
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [normalized, ZeroMemClass.coe_zero, add_zero]
      exact div_self h0
    · intro x
      have e := hn 0 K.zero_mem
      rw [add_zero] at e
      rw [normalized, norm_div, hn _ x.2, e, div_one]
    · intro x y w
      rw [hpol, hpol, hpol, AddSubgroup.coe_add]
      exact hB _ x.2 _ y.2 _ w.2
    · intro x y w
      rw [hpol, hpol, hpol, AddSubgroup.coe_add]
      exact hq.bichar_add_right x.2 y.2 w.2
  tfae_have 4 → 2 := by
    intro hq u hu u' hu' v hv
    have e := hq.polar_add_left ⟨u, hu⟩ ⟨u', hu'⟩ ⟨v, hv⟩
    rw [hpol, hpol, hpol] at e
    exact e
  tfae_finish

/-- A quadratic phase on `a₀ + K` is a quadratic phase on `b + K` for every `b` in
the coset, with the same bicharacter. -/
theorem IsQuadraticPhase.rebase (h : IsQuadraticPhase K a₀ z) {c : A} (hc : c ∈ K) :
    IsQuadraticPhase K (a₀ + c) z ∧
      ∀ u ∈ K, ∀ v ∈ K, bichar z (a₀ + c) u v = bichar z a₀ u v := by
  refine ⟨⟨fun u hu => ?_, fun c' hc' u hu v hv => ?_⟩, fun u hu v hv => h.base c hc u hu v hv⟩
  · rw [add_assoc]; exact h.norm_one _ (K.add_mem hc hu)
  · rw [add_assoc, h.base _ (K.add_mem hc hc') u hu v hv, h.base c hc u hu v hv]

/-- The bicharacter of a quadratic phase is symmetric. -/
theorem bichar_comm (u v : A) : bichar z a₀ u v = bichar z a₀ v u := secondDiff_comm a₀ u v

end Equivalences

end SymPlGH.Paper.QuadraticPhase
