module

public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteTypeBits
public import SymPlGH.Paper.OrderEight.AlgebraThird

@[expose] public section

noncomputable section

/-!
# The thirty-two matrices: support, phase and its third differences

Fix a cut character `λ₀` (the vector `w₀`: `⟨r, λ₀⟩ = q(r)/2` for every harmonic `r`). For a
harmonic `s` put `μ(s) = ν(s) + l (o ∘ s)`. For `Lap y = l o` and harmonic `s`,

  `λ(y + s) = λ(y) + μ(s) + Lap(y ∘ s)`,

and `⟨r, μ(s)⟩ = P_l(r, s) = P(r, s) + l ⟨o, r ∘ s⟩` for harmonic `r`, with `P(r, s)` half the
common cut. So

* (i) the solutions of `Lap y = l o` form a coset of the harmonic vectors, and the supported ones
  (`F(λ(y)) ≠ 0`) form a coset of the radical `S_l` of `P_l`, or the empty set;
* (ii) for supported `y` the phase `ψ(y) = θ(y) + q(γ) + 2 ⟨γ, λ₀⟩`, `Lap γ = λ(y) + λ₀`, does not
  depend on `γ`, and `Z_N(G) = 2^n conj F(λ₀) ∑_{y supported} i^(ψ(y))`;
* (iii) for supported `y₀` and `y₁, y₂, y₃ ∈ S_l`, `Δ³ψ(y₀; y₁, y₂, y₃) ≡ t₃ + 2 t₄ (mod 4)`, with
  `t₃ = |δy₁ ∩ δy₂ ∩ δy₃|` and `t₄ = |δy₀ ∩ δy₁ ∩ δy₂ ∩ δy₃|`.

All of this holds on every multigraph.
-/

namespace SymPlGH.Paper.OrderEightFamily

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open scoped Classical

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-! ### Solutions of `Lap y = l o` -/

theorem reduce_eq_zero_of_even {z : ZMod 4} (h : z + z = 0) : reduce z = 0 := by
  revert z h; decide

/-- The vector of the degree parities is orthogonal to the harmonic vectors. -/
theorem inner_degParity_harmonic {r : V → ZMod 2} (hr : IsHarmonic G r) :
    OrderEight.inner r (degParity G) = 0 := by
  rw [← sum_ends_bits]
  have h := reduce_eq_zero_of_even (cutForm_harmonic_even G hr)
  rw [cutForm, reduce_sum] at h
  simpa only [reduce_lift] using h

theorem inner_smul_degParity (l : ZMod 2) (r : V → ZMod 2) :
    OrderEight.inner r (fun v => l * degParity G v) = l * OrderEight.inner r (degParity G) := by
  simp only [OrderEight.inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **The equation `Lap y = l o` has a solution.** -/
theorem exists_isLapSolution (l : ZMod 2) : ∃ y, IsLapSolution G l y :=
  exists_laplacian_eq G _ fun r hr => by
    rw [inner_smul_degParity, inner_degParity_harmonic G hr, mul_zero]

omit [Fintype V] in
/-- **The solutions form a coset of the harmonic vectors.** -/
theorem isLapSolution_add_iff {l : ZMod 2} {y₀ : V → ZMod 2} (h₀ : IsLapSolution G l y₀)
    (s : V → ZMod 2) : IsLapSolution G l (y₀ + s) ↔ IsHarmonic G s := by
  unfold IsLapSolution IsHarmonic
  rw [laplacian_add, h₀]
  constructor
  · intro h
    funext v
    have := congrFun h v
    simp only [Pi.add_apply] at this
    simpa using add_left_eq_self₂ this
  · intro h
    rw [h, add_zero]

omit [Fintype V] in
theorem isLapSolution_add {l : ZMod 2} {y s : V → ZMod 2} (hy : IsLapSolution G l y)
    (hs : IsHarmonic G s) : IsLapSolution G l (y + s) := (isLapSolution_add_iff G hy s).mpr hs

/-! ### `λ` of a sum -/

/-- `μ(s) = ν(s) + l (o ∘ s)`. -/
def famMu (l : ZMod 2) (s : V → ZMod 2) : V → ZMod 2 :=
  halfLaplacian G s + fun v => l * (degParity G v * s v)

theorem two_lift_degree (l s : ZMod 2) (d : ZMod 4) :
    2 * lift l * d * lift s = twice (l * (reduce d * s)) := by
  revert l s d; decide

theorem lift_add_four (a b : ZMod 2) : lift (a + b) = lift a + lift b - 2 * (lift a * lift b) := by
  revert a b; decide

omit [Fintype V] in
/-- `λ(y + s) = λ(y) + μ(s) + Lap(y ∘ s)` for `Lap y = l o` and harmonic `s`. -/
theorem famLambda_add {k l : ZMod 2} {y s : V → ZMod 2} (hy : IsLapSolution G l y)
    (hs : IsHarmonic G s) :
    famLambda G k l (y + s) = famLambda G k l y + famMu G l s + laplacian G (y * s) := by
  funext v
  apply twice_injective
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [twice_famLambda G (isLapSolution_add G hy hs) v]
  simp only [famMu, Pi.add_apply, twice_add]
  rw [twice_famLambda G hy v, twice_halfLaplacian G hs v, ← reduce_degree4, ← two_lift_degree]
  simp only [famLambdaInt, laplacian4_add, Pi.add_apply, lift_add_four]
  have hL := laplacian4_even G hs v
  have hT : twice (laplacian G (y * s) v) + twice (laplacian G (y * s) v) = 0 := by
    rw [← twice_add, self_add_self, twice_zero]
  linear_combination (-(lift l * degree4 G v * lift (y v) * lift (s v))) * h4 - hL - hT

/-! ### The pairing `P_l` and its radical -/

/-- **The pairing** `P_l(r, s) = P(r, s) + l ⟨o, r ∘ s⟩`, `P(r, s)` half the common cut. -/
def famPairing (l : ZMod 2) (r s : V → ZMod 2) : ZMod 2 :=
  cutPairing G r s + l * OrderEight.inner (degParity G) (r * s)

theorem inner_famMu {l : ZMod 2} {r s : V → ZMod 2} (hr : IsHarmonic G r) (hs : IsHarmonic G s) :
    OrderEight.inner r (famMu G l s) = famPairing G l r s := by
  rw [famMu, OrderEight.inner_add_right, famPairing, ← nuPairing_eq_cutPairing G hr hs]
  congr 1
  simp only [OrderEight.inner, Finset.mul_sum, Pi.mul_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem famPairing_zero (l : ZMod 2) (r : V → ZMod 2) : famPairing G l r 0 = 0 := by
  have h0 : cutPairing G r 0 = 0 := by
    simp [cutPairing, cutCount]
  simp [famPairing, h0, OrderEight.inner]

theorem famPairing_add_right {l : ZMod 2} {r s s' : V → ZMod 2} (hr : IsHarmonic G r)
    (hs : IsHarmonic G s) (hs' : IsHarmonic G s') :
    famPairing G l r (s + s') = famPairing G l r s + famPairing G l r s' := by
  rw [← inner_famMu G hr hs, ← inner_famMu G hr hs', ← inner_famMu G hr (isHarmonic_add G hs hs'),
    famMu, famMu, famMu, halfLaplacian_add G hs hs']
  simp only [OrderEight.inner, Pi.add_apply, ← Finset.sum_add_distrib]
  have hL := inner_laplacian_harmonic G hr (s * s')
  simp only [OrderEight.inner] at hL
  rw [← sub_eq_zero]
  rw [← hL]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **The radical `S_l`** of `P_l` on the harmonic vectors. -/
def famRadical (l : ZMod 2) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {s | IsHarmonic G s ∧ ∀ r, IsHarmonic G r → famPairing G l r s = 0}
  add_mem' := by
    rintro s s' ⟨hs, hs0⟩ ⟨hs', hs'0⟩
    exact ⟨isHarmonic_add G hs hs', fun r hr => by
      rw [famPairing_add_right G hr hs hs', hs0 r hr, hs'0 r hr, add_zero]⟩
  zero_mem' := ⟨isHarmonic_zero G, fun r _ => famPairing_zero G l r⟩
  smul_mem' := by
    rintro c s ⟨hs, hs0⟩
    fin_cases c
    · show (0 : ZMod 2) • s ∈ _
      rw [zero_smul]
      exact ⟨isHarmonic_zero G, fun r _ => famPairing_zero G l r⟩
    · show (1 : ZMod 2) • s ∈ _
      rw [one_smul]
      exact ⟨hs, hs0⟩

theorem mem_famRadical (l : ZMod 2) (s : V → ZMod 2) :
    s ∈ famRadical G l ↔ IsHarmonic G s ∧ ∀ r, IsHarmonic G r → famPairing G l r s = 0 :=
  Iff.rfl

theorem famRadical_harmonic {l : ZMod 2} {s : V → ZMod 2} (h : s ∈ famRadical G l) :
    IsHarmonic G s := h.1

/-- A vector of `S_l` has `μ(s)` in the image of the Laplacian. -/
theorem exists_laplacian_famMu {l : ZMod 2} {s : V → ZMod 2} (h : s ∈ famRadical G l) :
    ∃ g, laplacian G g = famMu G l s :=
  exists_laplacian_eq G _ fun r hr => by rw [inner_famMu G hr h.1]; exact h.2 r hr

/-! ### The supported vectors -/

/-- A solution `y` of `Lap y = l o` is **supported** when `F(λ(y)) ≠ 0`. -/
def IsSupported (k l : ZMod 2) (y : V → ZMod 2) : Prop :=
  IsLapSolution G l y ∧ cutGaussSum G (famLambda G k l y) ≠ 0

theorem cutGaussSum_cutCharacter_ne_zero {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) :
    cutGaussSum G lam₀ ≠ 0 := by
  intro h
  have := cutGaussSum_mul_star G h₀
  rw [h, zero_mul] at this
  exact pow_ne_zero _ two_ne_zero this.symm

theorem cutGaussSum_ne_zero_iff {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (lam : V → ZMod 2) : cutGaussSum G lam ≠ 0 ↔ ∃ g, laplacian G g = lam + lam₀ := by
  constructor
  · exact exists_laplacian_of_cutGaussSum_ne_zero G h₀
  · rintro ⟨g, hg⟩
    have hl : lam = lam₀ + laplacian G g := by
      rw [hg, add_comm lam, ← add_assoc, self_add_self, zero_add]
    rw [hl, cutGaussSum_add_laplacian]
    exact mul_ne_zero (ipow_ne_zero _) (cutGaussSum_cutCharacter_ne_zero G h₀)

theorem isSupported_iff {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) (k l : ZMod 2)
    (y : V → ZMod 2) : IsSupported G k l y ↔
      IsLapSolution G l y ∧ ∃ g, laplacian G g = famLambda G k l y + lam₀ := by
  rw [IsSupported, cutGaussSum_ne_zero_iff G h₀]

theorem zmod2_cancel : ∀ a b c d : ZMod 2, a + b + c + d + (a + d) + c = b := by decide

/-- **Lemma (i).** The supported vectors form a coset of the radical `S_l`. -/
theorem isSupported_add_iff {k l : ZMod 2} {y₀ : V → ZMod 2} (h₀ : IsSupported G k l y₀)
    (s : V → ZMod 2) : IsSupported G k l (y₀ + s) ↔ s ∈ famRadical G l := by
  obtain ⟨lam₀, hlam⟩ := exists_cutCharacter G
  obtain ⟨hy₀, g₀, hg₀⟩ := (isSupported_iff G hlam k l y₀).mp h₀
  rw [isSupported_iff G hlam, isLapSolution_add_iff G hy₀]
  constructor
  · rintro ⟨hs, g, hg⟩
    refine ⟨hs, fun r hr => ?_⟩
    rw [← inner_famMu G hr hs]
    have h1 : laplacian G (g + g₀ + y₀ * s) = famMu G l s := by
      rw [laplacian_add, laplacian_add, hg, hg₀, famLambda_add G hy₀ hs]
      funext v
      simp only [Pi.add_apply]
      exact zmod2_cancel _ _ _ _
    rw [← h1]
    exact inner_laplacian_harmonic G hr _
  · intro hs
    obtain ⟨g, hg⟩ := exists_laplacian_famMu G hs
    refine ⟨hs.1, g + g₀ + y₀ * s, ?_⟩
    rw [laplacian_add, laplacian_add, hg, hg₀, famLambda_add G hy₀ hs.1]
    abel

/-- **Lemma 50.20 (i).**
For a multigraph `G` and `L = C₈^{ε,j,k,l}`, with the vector `o` of the parities of the
degrees, the form with its radical `S_l`, the supported vectors, their phase `ψ`, the vector `w₀`
and the numbers `t₃`, `t₄` as in Section 50: the solutions of `Lap y = l o` form a coset of the harmonic
vectors, and the supported ones form a coset of the radical `S_l` or the empty set. -/
theorem family_supported_coset (k l : ZMod 2) :
    (∃ y₀, IsLapSolution G l y₀ ∧ ∀ s, IsLapSolution G l (y₀ + s) ↔ IsHarmonic G s) ∧
      ((∀ y, ¬ IsSupported G k l y) ∨
        ∃ y₀, ∀ s, IsSupported G k l (y₀ + s) ↔ s ∈ famRadical G l) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := exists_isLapSolution G l
    exact ⟨y₀, hy₀, isLapSolution_add_iff G hy₀⟩
  · by_cases h : ∃ y₀, IsSupported G k l y₀
    · obtain ⟨y₀, hy₀⟩ := h
      exact Or.inr ⟨y₀, isSupported_add_iff G hy₀⟩
    · push Not at h
      exact Or.inl h

/-! ### The phase -/

/-- `θ(y) + q(γ) + 2 ⟨γ, λ₀⟩`, for a vector `γ`. -/
def famPhaseAt (e : ZMod 2) (j : ZMod 4) (lam₀ y g : V → ZMod 2) : ZMod 4 :=
  famTheta G e j y + cutForm G g + twice (OrderEight.inner g lam₀)

/-- **The phase `ψ`** on the supported vectors: `ψ(y) = θ(y) + q(γ) + 2 ⟨γ, λ₀⟩` with
`Lap γ = λ(y) + λ₀` (and `0` elsewhere). -/
noncomputable def famPhase (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (lam₀ y : V → ZMod 2) :
    ZMod 4 :=
  if h : ∃ g, laplacian G g = famLambda G k l y + lam₀ then famPhaseAt G e j lam₀ y h.choose
  else 0

/-- **Lemma (ii): `ψ` is well defined**: `θ(y) + q(γ) + 2 ⟨γ, λ₀⟩` depends on `γ` only through
`Lap γ`. -/
theorem famPhaseAt_eq_of_laplacian_eq {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (e : ZMod 2) (j : ZMod 4) (y : V → ZMod 2) {g g' : V → ZMod 2}
    (hgg : laplacian G g = laplacian G g') :
    famPhaseAt G e j lam₀ y g = famPhaseAt G e j lam₀ y g' := by
  have h := phaseAt_eq_of_laplacian_eq G h₀ y hgg
  unfold phaseAt at h
  unfold famPhaseAt
  linear_combination h

theorem famPhase_eq {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) (e : ZMod 2) (j : ZMod 4)
    (k l : ZMod 2) {y g : V → ZMod 2} (hg : laplacian G g = famLambda G k l y + lam₀) :
    famPhase G e j k l lam₀ y = famPhaseAt G e j lam₀ y g := by
  have h : ∃ g, laplacian G g = famLambda G k l y + lam₀ := ⟨g, hg⟩
  rw [famPhase, dite_eq_left h]
  exact famPhaseAt_eq_of_laplacian_eq G h₀ e j y (h.choose_spec.trans hg.symm)

/-- On a supported vector, `i^(θ(y)) conj F(λ(y)) = conj F(λ₀) i^(ψ(y))`. -/
theorem famSummand_eq_phase {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) (e : ZMod 2)
    (j : ZMod 4) {k l : ZMod 2} {y : V → ZMod 2} (hy : IsSupported G k l y) :
    ipow (famTheta G e j y) * star (cutGaussSum G (famLambda G k l y)) =
      star (cutGaussSum G lam₀) * ipow (famPhase G e j k l lam₀ y) := by
  obtain ⟨-, g, hg⟩ := (isSupported_iff G h₀ k l y).mp hy
  have hnu : famLambda G k l y = lam₀ + laplacian G g := by
    rw [hg, add_comm _ lam₀, ← add_assoc, self_add_self, zero_add]
  rw [famPhase_eq G h₀ e j k l hg, hnu, cutGaussSum_add_laplacian, star_mul, star_ipow, famPhaseAt]
  have : ipow (famTheta G e j y + cutForm G g + twice (OrderEight.inner g lam₀)) =
      ipow (famTheta G e j y) * ipow (-(-cutForm G g - twice (OrderEight.inner g lam₀))) := by
    rw [← ipow_add]; congr 1; ring
  rw [this]
  ring

/-- **Lemma 50.20 (ii): the phase formula.**
For a multigraph `G` and `L = C₈^{ε,j,k,l}`, with the vector `o` of the parities of the
degrees, the form with its radical `S_l`, the supported vectors, their phase `ψ`, the vector `w₀`
and the numbers `t₃`, `t₄` as in Section 50,
`Z_N(G) = 2^n conj F(λ₀) ∑_{y supported} i^(ψ(y))`. -/
theorem partitionFunction_family_eq_phaseSum {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    partitionFunction G (familyMatrix e j k l) = (2 : GaussianRat) ^ Fintype.card V *
      star (cutGaussSum G lam₀) *
        ∑ y ∈ Finset.univ.filter (IsSupported G k l), ipow (famPhase G e j k l lam₀ y) := by
  rw [partitionFunction_family_eq_solutionSum, mul_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (IsSupported G k l)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun y => ¬ IsSupported G k l y) _) fun y hy => by
    simp only [Finset.mem_filter] at hy
    have hF : cutGaussSum G (famLambda G k l y) = 0 := by
      by_contra hne
      exact hy.2 ⟨hy.1.2, hne⟩
    rw [hF, star_zero, mul_zero], add_zero, Finset.filter_filter]
  have hfilt : Finset.univ.filter (fun y => IsLapSolution G l y ∧ IsSupported G k l y) =
      Finset.univ.filter (IsSupported G k l) :=
    Finset.filter_congr fun y _ => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun y hy => ?_
  exact famSummand_eq_phase G h₀ e j (Finset.mem_filter.mp hy).2

/-- The phase formula over the coset `y₀ + S_l`. -/
theorem partitionFunction_family_eq_radicalSum {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀)
    (e : ZMod 2) (j : ZMod 4) {k l : ZMod 2} {y₀ : V → ZMod 2} (hy₀ : IsSupported G k l y₀) :
    partitionFunction G (familyMatrix e j k l) = (2 : GaussianRat) ^ Fintype.card V *
      star (cutGaussSum G lam₀) * ∑ s : famRadical G l, ipow (famPhase G e j k l lam₀ (y₀ + s)) := by
  rw [partitionFunction_family_eq_phaseSum G h₀]
  congr 1
  have hyy : ∀ y : V → ZMod 2, y₀ + (y + y₀) = y := fun y => by
    rw [add_comm y, ← add_assoc, self_add_self, zero_add]
  refine Finset.sum_bij' (fun y hy => ⟨y + y₀, (isSupported_add_iff G hy₀ _).mp (by
      rw [hyy]; exact (Finset.mem_filter.mp hy).2)⟩) (fun s _ => y₀ + s) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_univ _
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isSupported_add_iff G hy₀ s).mpr s.2
  · intro y _
    exact hyy y
  · intro s _
    apply Subtype.ext
    show y₀ + s + y₀ = s
    rw [add_comm y₀, add_assoc, self_add_self, add_zero]
  · intro y _
    simp only [hyy]

/-! ### Third differences -/

theorem edge_third_even (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ZMod 2) :
    (lift (a₀ + a₁ + a₂ + a₃) * lift (b₀ + b₁ + b₂ + b₃) -
        lift (a₀ + a₁ + a₂) * lift (b₀ + b₁ + b₂) - lift (a₀ + a₁ + a₃) * lift (b₀ + b₁ + b₃) -
        lift (a₀ + a₂ + a₃) * lift (b₀ + b₂ + b₃) + lift (a₀ + a₁) * lift (b₀ + b₁) +
        lift (a₀ + a₂) * lift (b₀ + b₂) + lift (a₀ + a₃) * lift (b₀ + b₃) - lift a₀ * lift b₀) * 2 =
      0 := by
  revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  decide

omit [Fintype V] [DecidableEq V] in
/-- The third differences of `θ` are those of `∑_{uv} y_u y_v`. -/
theorem thirdDiff_famTheta (e : ZMod 2) (j : ZMod 4) (x a b c : V → ZMod 2) :
    thirdDiff (famTheta G e j) x a b c = thirdDiff (edgeForm G) x a b c := by
  have hev : thirdDiff (edgeForm G) x a b c * 2 = 0 := by
    simp only [thirdDiff, edgeForm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun ed _ => ?_
    simp only [Pi.add_apply]
    exact edge_third_even _ _ _ _ _ _ _ _
  have hlin : thirdDiff (fun y : V → ZMod 2 => ∑ ed, (lift (y (G.src ed)) + lift (y (G.dst ed))))
      x a b c = 0 := by
    simp only [thirdDiff, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ed _ => ?_
    simp only [Pi.add_apply]
    have h1 := lift_thirdDiff (x (G.src ed)) (a (G.src ed)) (b (G.src ed)) (c (G.src ed))
    have h2 := lift_thirdDiff (x (G.dst ed)) (a (G.dst ed)) (b (G.dst ed)) (c (G.dst ed))
    simp only [add_assoc] at h1 h2 ⊢
    linear_combination h1 + h2
  simp only [thirdDiff, famTheta] at hev hlin ⊢
  linear_combination (lift e) * hev + j * hlin

omit [Fintype V] in
/-- One step of the choice of `γ`: from `z` to `z + y`. -/
theorem famLaplacian_step {k l : ZMod 2} {lam₀ z g y gy : V → ZMod 2} (hz : IsLapSolution G l z)
    (hy : IsHarmonic G y) (hg : laplacian G g = famLambda G k l z + lam₀)
    (hgy : laplacian G gy = famMu G l y) {g' : V → ZMod 2} (hg' : g' = g + (gy + z * y)) :
    laplacian G g' = famLambda G k l (z + y) + lam₀ := by
  rw [hg', laplacian_add, laplacian_add, hg, hgy, famLambda_add G hz hy]
  abel

/-- **Lemma 50.20 (iii): the third differences of the phase.**
For a multigraph `G` and `L = C₈^{ε,j,k,l}`, with the vector `o` of the parities of the
degrees, the form with its radical `S_l`, the supported vectors, their phase `ψ`, the vector `w₀`
and the numbers `t₃`, `t₄` as in Section 50: on every multigraph, for a supported
`y₀` and `y₁, y₂, y₃` in the radical `S_l`, `Δ³ψ(y₀; y₁, y₂, y₃) ≡ t₃ + 2 t₄ (mod 4)`. -/
theorem thirdDiff_famPhase {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) (e : ZMod 2)
    (j : ZMod 4) {k l : ZMod 2} {x : V → ZMod 2} (hx : IsSupported G k l x)
    {y₁ y₂ y₃ : V → ZMod 2} (h₁ : y₁ ∈ famRadical G l) (h₂ : y₂ ∈ famRadical G l)
    (h₃ : y₃ ∈ famRadical G l) :
    thirdDiff (famPhase G e j k l lam₀) x y₁ y₂ y₃ =
      (cutCount G ![y₁, y₂, y₃] : ZMod 4) + 2 * (cutCount G ![x, y₁, y₂, y₃] : ZMod 4) := by
  obtain ⟨hxh, gx, hgx⟩ := (isSupported_iff G h₀ k l x).mp hx
  have hy₁ : IsHarmonic G y₁ := h₁.1
  have hy₂ : IsHarmonic G y₂ := h₂.1
  have hy₃ : IsHarmonic G y₃ := h₃.1
  obtain ⟨g₁, hg₁⟩ := exists_laplacian_famMu G h₁
  obtain ⟨g₂, hg₂⟩ := exists_laplacian_famMu G h₂
  obtain ⟨g₃, hg₃⟩ := exists_laplacian_famMu G h₃
  set B₁ := g₁ + x * y₁
  set B₂ := g₂ + x * y₂
  set B₃ := g₃ + x * y₃
  set C₁₂ := y₁ * y₂
  set C₁₃ := y₁ * y₃
  set C₂₃ := y₂ * y₃
  have L1 := famLaplacian_step G hxh hy₁ hgx hg₁ (g' := gx + B₁) rfl
  have L2 := famLaplacian_step G hxh hy₂ hgx hg₂ (g' := gx + B₂) rfl
  have L3 := famLaplacian_step G hxh hy₃ hgx hg₃ (g' := gx + B₃) rfl
  have L12 := famLaplacian_step G (isLapSolution_add G hxh hy₁) hy₂ L1 hg₂
    (g' := gx + B₁ + B₂ + C₁₂) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₂, C₁₂]; ring)
  have L13 := famLaplacian_step G (isLapSolution_add G hxh hy₁) hy₃ L1 hg₃
    (g' := gx + B₁ + B₃ + C₁₃) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₃, C₁₃]; ring)
  have L23 := famLaplacian_step G (isLapSolution_add G hxh hy₂) hy₃ L2 hg₃
    (g' := gx + B₂ + B₃ + C₂₃) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₂, B₃, C₂₃]; ring)
  have L123 := famLaplacian_step G (isLapSolution_add G (isLapSolution_add G hxh hy₁) hy₂) hy₃
    L12 hg₃ (g' := gx + B₁ + B₂ + B₃ + C₁₂ + C₁₃ + C₂₃)
    (by funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₂, B₃, C₁₂, C₁₃, C₂₃]; ring)
  have hθ := thirdDiff_famTheta G e j x y₁ y₂ y₃
  unfold thirdDiff at hθ ⊢
  rw [famPhase_eq G h₀ e j k l L123, famPhase_eq G h₀ e j k l L12, famPhase_eq G h₀ e j k l L13,
    famPhase_eq G h₀ e j k l L23, famPhase_eq G h₀ e j k l L1, famPhase_eq G h₀ e j k l L2,
    famPhase_eq G h₀ e j k l L3, famPhase_eq G h₀ e j k l hgx]
  simp only [famPhaseAt]
  simp only [cutForm_add, cutBilinear_add_left, OrderEight.inner_add_left, twice_add]
  -- the cubic term `W = ⟨y₁ ∘ y₂ ∘ y₃, l o⟩`
  set W := OrderEight.inner (y₁ * y₂ * y₃) (fun v => l * degParity G v)
  have hg (gj y C : V → ZMod 2) (hy : IsHarmonic G y) (hgj : laplacian G gj = famMu G l y)
      (hW : OrderEight.inner C (fun v => l * (degParity G v * y v)) = W) :
      twice (cutBilinear G gj C) = pairForm G C y + twice W := by
    rw [cutBilinear_comm, ← inner_laplacian, hgj, famMu, OrderEight.inner_add_right, twice_add,
      pairForm_eq_twice_inner G C hy, hW]
  have w₁ : OrderEight.inner C₂₃ (fun v => l * (degParity G v * y₁ v)) = W := by
    simp only [W, C₂₃, OrderEight.inner, Pi.mul_apply]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w₂ : OrderEight.inner C₁₃ (fun v => l * (degParity G v * y₂ v)) = W := by
    simp only [W, C₁₃, OrderEight.inner, Pi.mul_apply]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w₃ : OrderEight.inner C₁₂ (fun v => l * (degParity G v * y₃ v)) = W := by
    simp only [W, C₁₂, OrderEight.inner, Pi.mul_apply]
    exact Finset.sum_congr rfl fun v _ => by ring
  have e1 : twice (cutBilinear G B₁ C₂₃) =
      pairForm G C₂₃ y₁ + twice W + twice (cutBilinear G (x * y₁) C₂₃) := by
    simp only [B₁, cutBilinear_add_left, twice_add, hg g₁ y₁ C₂₃ hy₁ hg₁ w₁]
  have e2 : twice (cutBilinear G B₂ C₁₃) =
      pairForm G C₁₃ y₂ + twice W + twice (cutBilinear G (x * y₂) C₁₃) := by
    simp only [B₂, cutBilinear_add_left, twice_add, hg g₂ y₂ C₁₃ hy₂ hg₂ w₂]
  have e3 : twice (cutBilinear G B₃ C₁₂) =
      pairForm G C₁₂ y₃ + twice W + twice (cutBilinear G (x * y₃) C₁₂) := by
    simp only [B₃, cutBilinear_add_left, twice_add, hg g₃ y₃ C₁₂ hy₃ hg₃ w₃]
  -- the ten terms with a harmonic or solving factor
  have z : ∀ c y, IsHarmonic G y → twice (cutBilinear G c y) = 0 := fun c y hy => by
    rw [cutBilinear_harmonic G hy, twice_zero]
  have zx : twice (cutBilinear G (y₁ * y₂ * y₃) x) = twice W := by
    rw [← inner_laplacian, hxh]
  have hzero : twice (cutBilinear G (y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₃) y₂) +
      twice (cutBilinear G (y₁ * y₂) y₃) + twice (cutBilinear G (y₁ * y₂ * y₃) x) +
      twice (cutBilinear G (y₁ * y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₂ * y₃) y₂) +
      twice (cutBilinear G (y₁ * y₂ * y₃) y₃) + twice (cutBilinear G (x * y₂ * y₃) y₁) +
      twice (cutBilinear G (x * y₁ * y₃) y₂) + twice (cutBilinear G (x * y₁ * y₂) y₃) =
        twice W := by
    rw [z _ _ hy₁, z _ _ hy₂, z _ _ hy₃, zx, z _ _ hy₁, z _ _ hy₂, z _ _ hy₃,
      z _ _ hy₁, z _ _ hy₂, z _ _ hy₃]
    simp
  have key :
      (edgeForm G (x + y₁ + y₂ + y₃) - edgeForm G (x + y₁ + y₂) - edgeForm G (x + y₁ + y₃) -
          edgeForm G (x + y₂ + y₃) + edgeForm G (x + y₁) + edgeForm G (x + y₂) +
          edgeForm G (x + y₃) - edgeForm G x) -
        (twice (cutBilinear G (x * y₁) C₂₃) + twice (cutBilinear G (x * y₂) C₁₃) +
          twice (cutBilinear G (x * y₃) C₁₂) + twice (cutBilinear G C₁₂ C₁₃) +
          twice (cutBilinear G C₁₂ C₂₃) + twice (cutBilinear G C₁₃ C₂₃)) +
        (pairForm G C₂₃ y₁ + pairForm G C₁₃ y₂ + pairForm G C₁₂ y₃) =
      (cutCount G ![y₁, y₂, y₃] : ZMod 4) + 2 * (cutCount G ![x, y₁, y₂, y₃] : ZMod 4) +
        (twice (cutBilinear G (y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₃) y₂) +
          twice (cutBilinear G (y₁ * y₂) y₃) + twice (cutBilinear G (y₁ * y₂ * y₃) x) +
          twice (cutBilinear G (y₁ * y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₂ * y₃) y₂) +
          twice (cutBilinear G (y₁ * y₂ * y₃) y₃) + twice (cutBilinear G (x * y₂ * y₃) y₁) +
          twice (cutBilinear G (x * y₁ * y₃) y₂) + twice (cutBilinear G (x * y₁ * y₂) y₃)) := by
    simp only [C₁₂, C₁₃, C₂₃, edgeForm, cutBilinear, pairForm, cutCount_cast, twice_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ed _ => ?_
    simp only [Pi.add_apply, Pi.mul_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
    have := third_local (x (G.src ed)) (y₁ (G.src ed)) (y₂ (G.src ed)) (y₃ (G.src ed))
      (x (G.dst ed)) (y₁ (G.dst ed)) (y₂ (G.dst ed)) (y₃ (G.dst ed))
    simp only [twice_add] at this
    linear_combination this
  rw [hzero] at key
  have hev : ∀ C y, IsHarmonic G y → pairForm G C y + pairForm G C y = 0 := fun C y hy => by
    rw [pairForm_eq_twice_inner G C hy, ← twice_add, self_add_self, twice_zero]
  have n₁ := hev C₂₃ y₁ hy₁
  have n₂ := hev C₁₃ y₂ hy₂
  have n₃ := hev C₁₂ y₃ hy₃
  have nW : twice W + twice W = 0 := by rw [← twice_add, self_add_self, twice_zero]
  rw [e1, e2, e3]
  linear_combination hθ + key - n₁ - n₂ - n₃ - nW
end Graph

end SymPlGH.Paper.OrderEightFamily
