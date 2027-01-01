module

public import SymPlGH.Paper.OrderEight.AlgebraCut

@[expose] public section

noncomputable section

/-!
# Step 3: support and modulus

For harmonic `y, y'`: `ν(y + y') = ν(y) + ν(y') + L(y ∘ y')`, with `∘` the pointwise product.
So `P(r, y) = ⟨r, ν(y)⟩` is a symmetric bilinear form on the harmonic vectors with
`P(r, r) = ℓ(r)`; on harmonic vectors it is `½ |δr ∩ δy| mod 2`, the pairing read off the
common cut. Let `S` be its radical. The summand `Φ(y) = i^(e(y)) conj F(ν(y))` vanishes unless
`P(r, y) = P(r, r)` for all harmonic `r`: this support is empty or a coset `y₀ + S`. For `y` in
it choose `g` with `L g = ν(y) + λ₀`; then `Φ(y) = conj F(λ₀) i^(ψ(y))` with

  `ψ(y) = e(y) + q(g) + 2 ⟨g, λ₀⟩`,

which does not depend on the choice of `g`. Hence (the phase formula)

  `Z_C(G) = 2^n conj F(λ₀) ∑_{s ∈ S} i^(ψ(y₀ + s))`, and `Z_C(G) = 0` if the support is empty.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

theorem add_left_eq_self₂ {a b : ZMod 2} (h : a + b = a) : b = 0 := by
  revert a b; decide

/-! ### `ν` of a sum -/

omit [Fintype V] [Fintype E] in
theorem reduce_ends4 (e : E) (v : V) : reduce (ends4 G e v) = ends G e v := by
  simp only [ends4, ends, reduce_add]
  congr 1 <;> split_ifs <;> decide

theorem ends4_identity (k : ZMod 4) (a a' b b' : ZMod 2) :
    k * (lift (a + a') + lift (b + b')) =
      k * (lift a + lift b) + k * (lift a' + lift b') + twice (reduce k * (a * a' + b * b')) := by
  revert k a a' b b'; decide

omit [Fintype V] in
theorem laplacian4_add (y y' : V → ZMod 2) (v : V) :
    laplacian4 G (y + y') v = laplacian4 G y v + laplacian4 G y' v +
      twice (laplacian G (y * y') v) := by
  simp only [laplacian4, laplacian, twice_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ends4_identity, reduce_ends4]

theorem half_add_twice {k l : ZMod 4} (hk : k + k = 0) (hl : l + l = 0) (w : ZMod 2) :
    half (k + l + twice w) = half k + half l + w := by
  revert k l w; decide

omit [Fintype V] in
/-- `ν(y + y') = ν(y) + ν(y') + L(y ∘ y')` for harmonic `y, y'`. -/
theorem halfLaplacian_add {y y' : V → ZMod 2} (hy : IsHarmonic G y) (hy' : IsHarmonic G y') :
    halfLaplacian G (y + y') = halfLaplacian G y + halfLaplacian G y' + laplacian G (y * y') := by
  funext v
  simp only [halfLaplacian, Pi.add_apply, laplacian4_add]
  exact half_add_twice (laplacian4_even G hy v) (laplacian4_even G hy' v) _

/-! ### The pairing `P` -/

/-- **The pairing** `P(r, y) = ⟨r, ν(y)⟩`. -/
def nuPairing (r y : V → ZMod 2) : ZMod 2 := inner r (halfLaplacian G y)

theorem twice_nuPairing (r : V → ZMod 2) {y : V → ZMod 2} (hy : IsHarmonic G y) :
    twice (nuPairing G r y) = pairForm G r y :=
  (pairForm_eq_twice_inner G r hy).symm

omit [Fintype V] [DecidableEq V] in
theorem pairForm_self (r : V → ZMod 2) : pairForm G r r = cutForm G r := by
  simp only [pairForm, cutForm]
  refine Finset.sum_congr rfl fun e _ => ?_
  generalize r (G.src e) = a; generalize r (G.dst e) = b
  revert a b; decide

/-- `P(r, r) = ℓ(r)`. -/
theorem nuPairing_self {r : V → ZMod 2} (hr : IsHarmonic G r) : nuPairing G r r = halfCut G r := by
  apply twice_injective
  rw [twice_nuPairing G r hr, twice_halfCut G hr, pairForm_self]

theorem inner_laplacian_harmonic {r : V → ZMod 2} (hr : IsHarmonic G r) (w : V → ZMod 2) :
    inner r (laplacian G w) = 0 := by
  rw [inner_laplacian, cutBilinear_comm, cutBilinear_harmonic G hr]

/-- `P` is additive in its second argument on harmonic vectors. -/
theorem nuPairing_add_right {r y y' : V → ZMod 2} (hr : IsHarmonic G r) (hy : IsHarmonic G y)
    (hy' : IsHarmonic G y') : nuPairing G r (y + y') = nuPairing G r y + nuPairing G r y' := by
  rw [nuPairing, halfLaplacian_add G hy hy', inner_add_right, inner_add_right,
    inner_laplacian_harmonic G hr, add_zero]
  rfl

/-! ### The pairing read off the common cut -/

theorem prod_bits_eq {k : ℕ} (c : Fin k → ZMod 2) :
    ∏ j, c j = if ∀ j, c j ≠ 0 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun j _ => by
      have := h j; revert this; generalize c j = z; revert z; decide
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj

theorem add_ne_zero_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  revert a b; decide

omit [Fintype V] [DecidableEq V] in
/-- The number of edges cut by all of `w₀, …, w_{k-1}`, modulo `4`, as a sum over the edges. -/
theorem cutCount_cast {k : ℕ} (w : Fin k → V → ZMod 2) :
    (cutCount G w : ZMod 4) = ∑ e, lift (∏ j, (w j (G.src e) + w j (G.dst e))) := by
  rw [cutCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [prod_bits_eq]
  simp only [add_ne_zero_iff]
  split_ifs <;> decide

theorem reduce_natCast (n : ℕ) : reduce (n : ZMod 4) = (n : ZMod 2) := by
  unfold reduce
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n 4]
  push_cast
  rw [show (4 : ZMod 2) = 0 from rfl]
  ring

omit [Fintype V] [DecidableEq V] in
theorem cutCount_reduce {k : ℕ} (w : Fin k → V → ZMod 2) :
    (cutCount G w : ZMod 2) = ∑ e, ∏ j, (w j (G.src e) + w j (G.dst e)) := by
  have h := congrArg reduce (cutCount_cast G w)
  rw [reduce_sum] at h
  simp only [reduce_lift] at h
  rw [← h, reduce_natCast]

omit [Fintype V] [DecidableEq V] in
theorem cutCount_two_reduce (a b : V → ZMod 2) :
    (cutCount G ![a, b] : ZMod 2) = cutBilinear G a b := by
  rw [cutCount_reduce, cutBilinear]
  simp [Fin.prod_univ_two]

theorem pairForm_local (a₀ a₁ b₀ b₁ : ZMod 2) :
    (lift a₀ + lift a₁) * (lift b₀ + lift b₁) =
      lift ((a₀ + a₁) * (b₀ + b₁)) +
        twice ((a₀ * b₀ + a₁ * b₁) * (b₀ + b₁) + (a₀ * b₀ + a₁ * b₁) * (a₀ + a₁)) := by
  revert a₀ a₁ b₀ b₁; decide

/-- On harmonic `a, b`, `∑_e (a_u + a_v)(b_u + b_v) ≡ |δa ∩ δb|` modulo `4`. -/
theorem pairForm_eq_cutCount {a b : V → ZMod 2} (ha : IsHarmonic G a) (hb : IsHarmonic G b) :
    pairForm G a b = (cutCount G ![a, b] : ZMod 4) := by
  have h1 := cutBilinear_harmonic G hb (a * b)
  have h2 := cutBilinear_harmonic G ha (a * b)
  rw [cutBilinear] at h1 h2
  simp only [Pi.mul_apply] at h1 h2
  rw [cutCount_cast, pairForm]
  have hloc : ∀ e, (lift (a (G.src e)) + lift (a (G.dst e))) *
      (lift (b (G.src e)) + lift (b (G.dst e))) =
        lift (∏ j, (![a, b] j (G.src e) + ![a, b] j (G.dst e))) +
          twice ((a (G.src e) * b (G.src e) + a (G.dst e) * b (G.dst e)) *
            (b (G.src e) + b (G.dst e))) +
          twice ((a (G.src e) * b (G.src e) + a (G.dst e) * b (G.dst e)) *
            (a (G.src e) + a (G.dst e))) := by
    intro e
    rw [pairForm_local, twice_add, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [Finset.sum_congr rfl fun e _ => hloc e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← twice_sum, ← twice_sum, h1, h2, twice_zero, add_zero, add_zero]

theorem twice_div_two {n : ℕ} (hn : (n : ZMod 2) = 0) : twice ((n / 2 : ℕ) : ZMod 2) =
    (n : ZMod 4) := by
  obtain ⟨m, rfl⟩ : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hn
  rw [Nat.mul_div_cancel_left m two_pos, twice, lift, ZMod.val_natCast]
  have : (2 * m : ℕ) = 2 * (m % 2) + 4 * (m / 2) := by omega
  rw [this]
  push_cast
  rw [show (4 : ZMod 4) = 0 from rfl]
  ring

/-- **The pairing read off the common cut** (every multigraph): for harmonic `a, b`,
`P(a, b) = ½ |δa ∩ δb| mod 2`. -/
theorem nuPairing_eq_cutPairing {a b : V → ZMod 2} (ha : IsHarmonic G a) (hb : IsHarmonic G b) :
    nuPairing G a b = cutPairing G a b := by
  apply twice_injective
  rw [twice_nuPairing G a hb, pairForm_eq_cutCount G ha hb, cutPairing, twice_div_two]
  rw [cutCount_two_reduce, cutBilinear_harmonic G hb]

/-! ### The radical and the support -/

theorem nuPairing_zero (r : V → ZMod 2) : nuPairing G r 0 = 0 := by
  simp [nuPairing, halfLaplacian, laplacian4, lift, inner, half]

/-- **The radical `S`** of `P` on the harmonic vectors. -/
def radical : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {y | IsHarmonic G y ∧ ∀ r, IsHarmonic G r → nuPairing G r y = 0}
  add_mem' := by
    rintro y y' ⟨hy, hy0⟩ ⟨hy', hy'0⟩
    exact ⟨isHarmonic_add G hy hy', fun r hr => by
      rw [nuPairing_add_right G hr hy hy', hy0 r hr, hy'0 r hr, add_zero]⟩
  zero_mem' := ⟨isHarmonic_zero G, fun r _ => nuPairing_zero G r⟩
  smul_mem' := by
    rintro c y ⟨hy, hy0⟩
    fin_cases c
    · show (0 : ZMod 2) • y ∈ _
      rw [zero_smul]
      exact ⟨isHarmonic_zero G, fun r _ => nuPairing_zero G r⟩
    · show (1 : ZMod 2) • y ∈ _
      rw [one_smul]
      exact ⟨hy, hy0⟩

theorem mem_radical (y : V → ZMod 2) :
    y ∈ radical G ↔ IsHarmonic G y ∧ ∀ r, IsHarmonic G r → nuPairing G r y = 0 := Iff.rfl

theorem radical_harmonic {y : V → ZMod 2} (h : y ∈ radical G) : IsHarmonic G y :=
  ((mem_radical G y).mp h).1

theorem radical_pairing {y : V → ZMod 2} (h : y ∈ radical G) {r : V → ZMod 2}
    (hr : IsHarmonic G r) : nuPairing G r y = 0 :=
  ((mem_radical G y).mp h).2 r hr

theorem mem_radical_iff (y : V → ZMod 2) : y ∈ radical G ↔ InRadical G y := by
  rw [mem_radical]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun r hr => by rw [← nuPairing_eq_cutPairing G hr hy]; exact h r hr⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun r hr => by rw [nuPairing_eq_cutPairing G hr hy]; exact h r hr⟩

/-- **The support**: harmonic `y` with `P(r, y) = P(r, r)` for every harmonic `r`. -/
def InSupport (y : V → ZMod 2) : Prop :=
  IsHarmonic G y ∧ ∀ r, IsHarmonic G r → nuPairing G r y = nuPairing G r r

/-- The support is a coset of the radical. -/
theorem inSupport_add_iff {y₀ : V → ZMod 2} (h₀ : InSupport G y₀) (s : V → ZMod 2) :
    InSupport G (y₀ + s) ↔ s ∈ radical G := by
  constructor
  · rintro ⟨hy, h⟩
    have hs : IsHarmonic G s := by
      have := isHarmonic_add G h₀.1 hy
      rwa [← add_assoc, self_add_self, zero_add] at this
    refine (mem_radical G s).mpr ⟨hs, fun r hr => ?_⟩
    have := h r hr
    rw [nuPairing_add_right G hr h₀.1 hs, h₀.2 r hr] at this
    exact add_left_eq_self₂ this
  · intro hs'
    obtain ⟨hs, h⟩ := (mem_radical G s).mp hs'
    exact ⟨isHarmonic_add G h₀.1 hs, fun r hr => by
      rw [nuPairing_add_right G hr h₀.1 hs, h r hr, add_zero, h₀.2 r hr]⟩

/-! ### The phase -/

/-- The summand `Φ(y) = i^(e(y)) conj F(ν(y))`. -/
def summand (y : V → ZMod 2) : GaussianRat :=
    ipow (edgeForm G y) * star (cutGaussSum G (halfLaplacian G y))

/-- `Φ(y) = 0` off the support (for harmonic `y`). -/
theorem summand_eq_zero {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) {y : V → ZMod 2}
    (hy : IsHarmonic G y) (hs : ¬ InSupport G y) : summand G y = 0 := by
  by_contra hne
  apply hs
  have hF : cutGaussSum G (halfLaplacian G y) ≠ 0 := by
    intro h; apply hne; simp [summand, h]
  obtain ⟨g, hg⟩ := exists_laplacian_of_cutGaussSum_ne_zero G h₀ hF
  refine ⟨hy, fun r hr => ?_⟩
  have := inner_laplacian_harmonic G hr g
  rw [hg, inner_add_right, h₀ r hr] at this
  rw [nuPairing_self G hr]
  exact (eq_of_add_eq_zero₂ this).symm

/-- For `y` in the support, `ν(y) + λ₀` is in the image of `L`. -/
theorem exists_phaseVector {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) {y : V → ZMod 2}
    (hy : InSupport G y) : ∃ g, laplacian G g = halfLaplacian G y + lam₀ := by
  refine exists_laplacian_eq G _ fun r hr => ?_
  rw [inner_add_right, h₀ r hr, ← nuPairing_self G hr, ← hy.2 r hr]
  exact self_add_self _

/-- `e(y) + q(g) + 2 ⟨g, λ₀⟩`, for a vector `g`. -/
def phaseAt (lam₀ y g : V → ZMod 2) : ZMod 4 := edgeForm G y + cutForm G g + twice (inner g lam₀)

/-- **The phase `ψ`** on the support: `ψ(y) = e(y) + q(g) + 2 ⟨g, λ₀⟩` with `L g = ν(y) + λ₀`
(and `0` off the support). -/
noncomputable def phase (lam₀ y : V → ZMod 2) : ZMod 4 :=
  if h : ∃ g, laplacian G g = halfLaplacian G y + lam₀ then phaseAt G lam₀ y h.choose else 0

/-- `ψ` does not depend on the choice of `g`. -/
theorem phaseAt_eq_of_laplacian_eq {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (y : V → ZMod 2) {g g' : V → ZMod 2} (hgg : laplacian G g = laplacian G g') :
    phaseAt G lam₀ y g = phaseAt G lam₀ y g' := by
  have hr : IsHarmonic G (g + g') := by
    unfold IsHarmonic; rw [laplacian_add, hgg, self_add_self]
  have hg' : g' = g + (g + g') := by rw [← add_assoc, self_add_self, zero_add]
  rw [hg', phaseAt, phaseAt, cutForm_add, cutBilinear_harmonic G hr, twice_zero, sub_zero,
    inner_add_left, twice_add, h₀ _ hr, ← twice_halfCut G hr]
  have : twice (halfCut G (g + g')) + twice (halfCut G (g + g')) = 0 := by
    rw [← twice_add, self_add_self, twice_zero]
  linear_combination -this

theorem phase_eq {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) {y g : V → ZMod 2}
    (hg : laplacian G g = halfLaplacian G y + lam₀) : phase G lam₀ y = phaseAt G lam₀ y g := by
  have h : ∃ g, laplacian G g = halfLaplacian G y + lam₀ := ⟨g, hg⟩
  rw [phase, dite_eq_left h]
  exact phaseAt_eq_of_laplacian_eq G h₀ y (h.choose_spec.trans hg.symm)

/-- On the support, `Φ(y) = conj F(λ₀) · i^(ψ(y))`. -/
theorem summand_eq_phase {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) {y : V → ZMod 2}
    (hy : InSupport G y) : summand G y = star (cutGaussSum G lam₀) * ipow (phase G lam₀ y) := by
  obtain ⟨g, hg⟩ := exists_phaseVector G h₀ hy
  have hnu : halfLaplacian G y = lam₀ + laplacian G g := by
    rw [hg, add_comm lam₀, add_assoc, self_add_self, add_zero]
  rw [phase_eq G h₀ hg, summand, hnu, cutGaussSum_add_laplacian, star_mul, star_ipow, phaseAt]
  have : ipow (edgeForm G y + cutForm G g + twice (inner g lam₀)) =
      ipow (edgeForm G y) * ipow (-(-cutForm G g - twice (inner g lam₀))) := by
    rw [← ipow_add]; congr 1; ring
  rw [this]
  ring

/-- **The phase formula.** If the support is empty, `Z_C(G) = 0`. -/
theorem partitionFunction_eq_zero {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (hempty : ∀ y, ¬ InSupport G y) : partitionFunction G orderEight = 0 := by
  rw [partitionFunction_eq_harmonicSum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => ?_)
  exact summand_eq_zero G h₀ (Finset.mem_filter.mp hy).2 (hempty y)

/-- **The phase formula.** For `y₀` in the support,
`Z_C(G) = 2^n conj F(λ₀) ∑_{s ∈ S} i^(ψ(y₀ + s))`. -/
theorem partitionFunction_eq_phaseSum {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    {y₀ : V → ZMod 2} (hy₀ : InSupport G y₀) :
    partitionFunction G orderEight = (2 : GaussianRat) ^ Fintype.card V *
      star (cutGaussSum G lam₀) * ∑ s : radical G, ipow (phase G lam₀ (y₀ + s)) := by
  rw [partitionFunction_eq_harmonicSum, mul_assoc]
  congr 1
  change ∑ y ∈ Finset.univ.filter (IsHarmonic G), summand G y = _
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not _ (InSupport G)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun y => ¬ InSupport G y) _) fun y hy => by
    simp only [Finset.mem_filter] at hy
    exact summand_eq_zero G h₀ hy.1.2 hy.2, add_zero]
  rw [Finset.filter_filter]
  have hyy : ∀ y : V → ZMod 2, y₀ + (y + y₀) = y := fun y => by
    rw [add_comm y, ← add_assoc, self_add_self, zero_add]
  refine Finset.sum_bij' (fun y hy => ⟨y + y₀, (inSupport_add_iff G hy₀ _).mp (by
      rw [hyy]; exact (Finset.mem_filter.mp hy).2.2)⟩) (fun s _ => y₀ + s) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_univ _
  · intro s _
    have := (inSupport_add_iff G hy₀ s).mpr s.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨this.1, this⟩
  · intro y _
    exact hyy y
  · intro s _
    apply Subtype.ext
    show y₀ + s + y₀ = s
    rw [add_comm y₀, add_assoc, self_add_self, add_zero]
  · intro y hy
    simp only [Finset.mem_filter] at hy
    rw [summand_eq_phase G h₀ hy.2.2]
    simp only [hyy]

end SymPlGH.Paper.OrderEight
