module

public import SymPlGH.Paper.OrderEight.AlgebraBits

/-!
# Step 2: the Gauss sum of the cut form

For vectors `h, h'`: `q(h + h') = q(h) + q(h') - 2|δh ∩ δh'|` and `|δh ∩ δh'| ≡ B(h, h')`
(mod 2). For harmonic `r` the number `q(r)` is even and `ℓ(r) = q(r)/2 mod 2` is a linear form
on the harmonic vectors; fix `λ₀` with `⟨r, λ₀⟩ = ℓ(r)` for every harmonic `r`. Then

* (a) `F(λ) = 0` unless `λ ∈ λ₀ + Im L`;
* (b) `F(λ₀ + L g) = i^(-q(g)) (-1)^⟨g, λ₀⟩ F(λ₀)` for every `g`;
* (c) `|F(λ₀)|² = 2^(n + dim Harm)`.

The image of `L` is the orthogonal of the harmonic vectors; this is proved here by counting
with characters.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

theorem two_lift_mul (a b : ZMod 2) : 2 * lift a * lift b = twice (a * b) := by
  revert a b; decide

theorem neg_twice (a : ZMod 2) : -twice a = twice a := by
  revert a; decide

omit [Fintype V] [DecidableEq V] in
/-- `q(h + h') = q(h) + q(h') - 2 B(h, h')` modulo `4`. -/
theorem cutForm_add (h h' : V → ZMod 2) :
    cutForm G (h + h') = cutForm G h + cutForm G h' - twice (cutBilinear G h h') := by
  simp only [cutForm, cutBilinear, twice_sum, Pi.add_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show h (G.src e) + h' (G.src e) + (h (G.dst e) + h' (G.dst e)) =
    (h (G.src e) + h (G.dst e)) + (h' (G.src e) + h' (G.dst e)) by ring, lift_add,
    ← two_lift_mul]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem cutForm_zero : cutForm G 0 = 0 := by simp [cutForm, lift]

theorem cutBilinear_harmonic {r : V → ZMod 2} (hr : IsHarmonic G r) (c : V → ZMod 2) :
    cutBilinear G c r = 0 := (isHarmonic_iff G r).mp hr c

theorem cutForm_harmonic_even {r : V → ZMod 2} (hr : IsHarmonic G r) :
    cutForm G r + cutForm G r = 0 := by
  have h := cutForm_add G r r
  rw [self_add_self, cutForm_zero, cutBilinear_harmonic G hr, twice_zero, sub_zero] at h
  exact h.symm

/-- `ℓ(r) = q(r)/2 mod 2`, for harmonic `r`. -/
def halfCut (r : V → ZMod 2) : ZMod 2 := half (cutForm G r)

theorem twice_halfCut {r : V → ZMod 2} (hr : IsHarmonic G r) : twice (halfCut G r) = cutForm G r :=
  twice_half (cutForm_harmonic_even G hr)

omit [Fintype V] in
theorem isHarmonic_add {a b : V → ZMod 2} (ha : IsHarmonic G a) (hb : IsHarmonic G b) :
    IsHarmonic G (a + b) := by
  unfold IsHarmonic at *; rw [laplacian_add, ha, hb, add_zero]

omit [Fintype V] in
theorem isHarmonic_zero : IsHarmonic G (0 : V → ZMod 2) := by
  funext v; simp [laplacian]

theorem halfCut_add {r r' : V → ZMod 2} (hr : IsHarmonic G r) (hr' : IsHarmonic G r') :
    halfCut G (r + r') = halfCut G r + halfCut G r' := by
  apply twice_injective
  rw [twice_halfCut G (isHarmonic_add G hr hr'), twice_add, twice_halfCut G hr,
    twice_halfCut G hr', cutForm_add, cutBilinear_harmonic G hr', twice_zero, sub_zero]

/-- `λ₀` is a **cut character**: `⟨r, λ₀⟩ = ℓ(r)` for every harmonic `r`. -/
def IsCutCharacter (lam₀ : V → ZMod 2) : Prop :=
  ∀ r, IsHarmonic G r → inner r lam₀ = halfCut G r

/-- A cut character exists. -/
theorem exists_cutCharacter : ∃ lam₀ : V → ZMod 2, IsCutCharacter G lam₀ := by
  let f : harmonic G →ₗ[ZMod 2] ZMod 2 :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun r => halfCut G r
        map_zero' := by simp [halfCut, half]
        map_add' := fun r r' => halfCut_add G r.2 r'.2 }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨fun v => g (Pi.single v 1), fun r hr => ?_⟩
  have h1 : g r = halfCut G r := by
    have := LinearMap.congr_fun hg ⟨r, hr⟩
    simpa [f] using this
  rw [← h1, LinearMap.pi_apply_eq_sum_univ g r, inner]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- `⟨g, L k⟩ = ⟨k, L g⟩`. -/
theorem inner_laplacian_comm (g k : V → ZMod 2) :
    inner g (laplacian G k) = inner k (laplacian G g) := by
  rw [inner_laplacian, inner_laplacian, cutBilinear_comm]

/-- **The image of the Laplacian is the orthogonal of the harmonic vectors.** -/
theorem exists_laplacian_eq (mu : V → ZMod 2) (hmu : ∀ r, IsHarmonic G r → inner r mu = 0) :
    ∃ g, laplacian G g = mu := by
  by_contra hno
  push Not at hno
  -- count `∑_g ∑_w (-1)^⟨w, L g + μ⟩` in two ways
  have h1 : ∑ g : V → ZMod 2, ∑ w : V → ZMod 2,
    ipow (twice (inner w (laplacian G g + mu))) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [sum_character, ite_eq_right]
    intro h
    apply hno g
    have := congrArg (· + mu) h
    simpa [add_assoc, self_add_self] using this
  have h2 : ∑ g : V → ZMod 2, ∑ w : V → ZMod 2, ipow (twice (inner w (laplacian G g + mu))) =
      (2 : GaussianRat) ^ Fintype.card V *
        ((Finset.univ.filter (IsHarmonic G)).card : GaussianRat) := by
    rw [show ∀ F : (V → ZMod 2) → (V → ZMod 2) → GaussianRat,
      (∑ g, ∑ w, F g w) = ∑ w, ∑ g, F g w from fun F => Finset.sum_comm]
    have hterm : ∀ w g : V → ZMod 2, ipow (twice (inner w (laplacian G g + mu))) =
        ipow (twice (inner g (laplacian G w))) * ipow (twice (inner w mu)) := by
      intro w g
      rw [inner_add_right, twice_add, ipow_add, inner_laplacian_comm]
    simp only [hterm, ← Finset.sum_mul, sum_character]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : IsHarmonic G w
    · rw [ite_eq_left hw, ite_eq_left (show laplacian G w = 0 from hw), hmu w hw,
        twice_zero, ipow_zero]
      simp
    · rw [ite_eq_right hw, ite_eq_right (show ¬ laplacian G w = 0 from hw)]
      simp
  rw [h1] at h2
  have hpos : 0 < (Finset.univ.filter (IsHarmonic G)).card :=
    Finset.card_pos.mpr ⟨0, by simp [isHarmonic_zero]⟩
  have : ((Finset.univ.filter (IsHarmonic G)).card : GaussianRat) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact (mul_ne_zero (pow_ne_zero _ two_ne_zero) this) h2.symm

/-- Translating the summation variable of `F` by a vector `g`. -/
theorem cutGaussSum_translate (lam g : V → ZMod 2) :
    cutGaussSum G lam = ∑ h : V → ZMod 2,
      ipow (cutForm G h + cutForm G g + twice (cutBilinear G h g) + twice (inner h lam) +
        twice (inner g lam)) := by
  rw [cutGaussSum, ← Equiv.sum_comp (Equiv.addRight g)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addRight, cutForm_add, inner_add_left, twice_add]
  congr 1
  rw [sub_eq_add_neg, neg_twice]
  ring

/-- **Lemma (a).** `F(λ) = 0` unless `⟨r, λ⟩ = ℓ(r)` for every harmonic `r`. -/
theorem cutGaussSum_eq_zero_of_not {lam : V → ZMod 2} {r : V → ZMod 2} (hr : IsHarmonic G r)
    (hne : inner r lam ≠ halfCut G r) : cutGaussSum G lam = 0 := by
  have h' : cutGaussSum G lam = ipow (twice (halfCut G r + inner r lam)) * cutGaussSum G lam := by
    conv_lhs => rw [cutGaussSum_translate G lam r]
    rw [cutGaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cutBilinear_harmonic G hr, twice_zero, add_zero, ← ipow_add, twice_add, twice_halfCut G hr]
    congr 1
    ring
  have hm : halfCut G r + inner r lam ≠ 0 := by
    intro h0; exact hne (eq_of_add_eq_zero₂ h0)
  rw [ipow_twice, ite_eq_right hm, neg_one_mul] at h'
  have h2 : (2 : GaussianRat) * cutGaussSum G lam = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Lemma 50.3 (i).** For every multigraph `G` and the vector `w₀` of Section 50 (here a cut
character `λ₀`): if `F(λ) ≠ 0`, then
`λ ∈ λ₀ + Im L`. -/
theorem exists_laplacian_of_cutGaussSum_ne_zero {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    {lam : V → ZMod 2} (hF : cutGaussSum G lam ≠ 0) : ∃ g, laplacian G g = lam + lam₀ := by
  refine exists_laplacian_eq G _ fun r hr => ?_
  by_contra h
  apply hF
  refine cutGaussSum_eq_zero_of_not G hr fun h' => h ?_
  rw [inner_add_right, h', h₀ r hr, self_add_self]

/-- **Lemma 50.3 (ii).** For every multigraph `G`:
`F(λ₀ + L g) = i^(-q(g)) (-1)^⟨g, λ₀⟩ F(λ₀)`, for every `λ₀` and `g`. -/
theorem cutGaussSum_add_laplacian (lam₀ g : V → ZMod 2) :
    cutGaussSum G (lam₀ + laplacian G g) =
      ipow (-cutForm G g - twice (inner g lam₀)) * cutGaussSum G lam₀ := by
  rw [cutGaussSum_translate G lam₀ g, Finset.mul_sum, cutGaussSum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← ipow_add, inner_add_right, inner_laplacian]
  congr 1
  rw [twice_add]
  ring

/-- **Lemma 50.3 (iii).** For every multigraph `G`: `|F(λ₀)|² = 2^(n + dim Harm)` for a cut
character `λ₀`. -/
theorem cutGaussSum_mul_star {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) :
    cutGaussSum G lam₀ * star (cutGaussSum G lam₀) =
      2 ^ (Fintype.card V + Module.finrank (ZMod 2) (harmonic G)) := by
  have key : ∀ h' : V → ZMod 2, cutGaussSum G lam₀ * star (ipow (cutForm G h' +
      twice (inner h' lam₀))) = ∑ k : V → ZMod 2,
        ipow (cutForm G k + twice (inner k lam₀)) * ipow (twice (inner h' (laplacian G k))) := by
    intro h'
    rw [cutGaussSum_translate G lam₀ h', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_ipow, ← ipow_add, ← ipow_add, inner_laplacian, cutBilinear_comm]
    congr 1
    ring
  rw [show star (cutGaussSum G lam₀) = ∑ h' : V → ZMod 2,
      star (ipow (cutForm G h' + twice (inner h' lam₀))) by rw [cutGaussSum, star_sum],
    Finset.mul_sum]
  simp only [key]
  rw [show ∀ F : (V → ZMod 2) → (V → ZMod 2) → GaussianRat,
    (∑ h', ∑ k, F h' k) = ∑ k, ∑ h', F h' k from fun F => Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [sum_character, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have h1 : ∀ k ∈ Finset.univ.filter (fun k : V → ZMod 2 => laplacian G k = 0),
      ipow (cutForm G k + twice (inner k lam₀)) * (2 : GaussianRat) ^ Fintype.card V =
        2 ^ Fintype.card V := by
    intro k hk
    have hk' : IsHarmonic G k := (Finset.mem_filter.mp hk).2
    rw [h₀ k hk', ← twice_halfCut G hk', ← twice_add, self_add_self, twice_zero, ipow_zero,
      one_mul]
  have hfilter : (Finset.univ.filter (fun k : V → ZMod 2 => laplacian G k = 0)).card =
      Fintype.card (harmonic G) := by
    rw [Fintype.card_subtype]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_harmonic]
    exact Iff.rfl
  have hcard : ((Finset.univ.filter (fun k : V → ZMod 2 => laplacian G k = 0)).card :
      GaussianRat) = 2 ^ Module.finrank (ZMod 2) (harmonic G) := by
    rw [hfilter, Module.card_eq_pow_finrank (K := ZMod 2) (V := harmonic G), ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard, pow_add, mul_comm]

end SymPlGH.Paper.OrderEight
