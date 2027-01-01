module

public import SymPlGH.Paper.Execution.Stage3
public import SymPlGH.Paper.Choices.Executions

@[expose] public section

attribute [local simp] Function.swap

/-!
# A labelling that passes gives a normal form

Section 40, the step "a labelling that passes gives a normal form" of the theorem on the
procedure, for the stage data of `Side` and `Stage3`. Let the second stage pass on both sides
(Test 2 with a common order `h` of the relative phases, Test 3 at the degrees below `h`, and
admissible multiplicities), and let a labelling pass (T1) to (T4) with square roots `κ_j` of the
quotients and a common order `h'` of the phases. Then the labelling, read as a labelling of the
steps (`toLabelling`), passes the class tests, Step 8 and Step 9 (`steps_of_passes`); so the
block has a normal form.

The sign law of the steps is tested on the profile vectors, (T4) on their weighted sums. The
two agree under the profile law: at each degree the profiles are multiples of one profile `π`,
and the weighted sum of `π` is not zero by admissibility (`signLaw_of_weighted`).
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open SymPlGH.Structure SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
open scoped BigOperators

variable {l r : ℕ}

/-! ### The two laws from the tests, abstractly -/

section Abstract

variable {Cl : Type} {e m : ℕ} (τ : Cl ≃ (Fin e → Bool) × Fin m)

/-- **The profile law from Test 3**: if every nonzero profile is a root of unity times the
profile of `C₀`, then the profiles multiplied by roots of unity `g` are multiples of one vector
by roots of unity or zero. -/
theorem profileLaw_of_test (P : Cl → ℝ → ℂ) (C₀ : Cl)
    (hP : ∀ C, P C ≠ 0 → ∃ ε : ℂ, IsOfFinOrder ε ∧ P C = ε • P C₀) (g : Cl → ℂ)
    (hg : ∀ C, IsOfFinOrder (g C)) :
    ∃ π : ℂ → ℂ, ∀ C, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧ g C • onReals (P C) = ε • π := by
  refine ⟨onReals (P C₀), fun C => ?_⟩
  by_cases h0 : P C = 0
  · exact ⟨0, Or.inr rfl, by rw [h0, onReals_zero, smul_zero, zero_smul]⟩
  · obtain ⟨ε, hε, e⟩ := hP C h0
    exact ⟨g C * ε, Or.inl ((hg C).mul hε), by rw [e, onReals_smul, smul_smul]⟩

/-- **The sign law on the vectors from the sign law on the weighted sums.** Let every profile
be a multiple of the profile of `C₀`, let a linear form `N` not vanish at the profile of `C₀`
when it is not zero, and let the weighted sums `g_p N(π_p)` satisfy the sign law with the vector
`b`. Then the vectors `g_p π_p` satisfy the sign law with the same `b`. -/
theorem signLaw_of_weighted (P : Cl → ℝ → ℂ) (C₀ : Cl)
    (hP : ∀ C, P C ≠ 0 → ∃ ε : ℂ, P C = ε • P C₀) (N : (ℝ → ℂ) → ℂ)
    (hN : ∀ (k : ℂ) (f : ℝ → ℂ), N (k • f) = k * N f) (adm : P C₀ ≠ 0 → N (P C₀) ≠ 0)
    (g : (Fin e → Bool) × Fin m → ℂ) (b : Fin e → Bool)
    (hW : ∀ p, g p * N (P (τ.symm p)) = wordSign b p.1 * (g (fun _ => false, p.2) *
      N (P (τ.symm (fun _ => false, p.2))))) :
    ∀ (s : Fin e → Bool) (a : Fin m), g (s, a) • onReals (P (τ.symm (s, a))) =
      wordSign b s • (g (fun _ => false, a) • onReals (P (τ.symm (fun _ => false, a)))) := by
  classical
  intro s a
  by_cases h₀ : P C₀ = 0
  · have hz : ∀ C, P C = 0 := by
      intro C
      by_contra hC
      obtain ⟨ε, e⟩ := hP C hC
      rw [h₀, smul_zero] at e
      exact hC e
    rw [hz, hz, onReals_zero, smul_zero, smul_zero, smul_zero]
  · set ε : Cl → ℂ := fun C => if h : P C = 0 then 0 else (hP C h).choose
    have hε : ∀ C, P C = ε C • P C₀ := by
      intro C
      by_cases h : P C = 0
      · simp only [ε, h, dif_pos, zero_smul]
      · simp only [ε, h, dif_neg, not_false_eq_true]
        exact (hP C h).choose_spec
    have hN₀ := adm h₀
    have key := hW (s, a)
    simp only at key
    rw [hε (τ.symm (s, a)), hε (τ.symm (fun _ => false, a)), hN, hN] at key
    have key' : g (s, a) * ε (τ.symm (s, a)) =
        wordSign b s * (g (fun _ => false, a) * ε (τ.symm (fun _ => false, a))) :=
      mul_right_cancel₀ hN₀ (by linear_combination key)
    rw [hε (τ.symm (s, a)), hε (τ.symm (fun _ => false, a)), onReals_smul, onReals_smul,
      smul_smul, smul_smul, smul_smul, key', mul_assoc]

end Abstract

/-! ### The tests give the steps -/

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B') (σ : ClassLabelling (TwinClass B) (TwinClass B'))

theorem chosenTable_ne_zero (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (hB' : B' = transposeTable B) (p q : σ.Label) : chosenTable c c' σ p q ≠ 0 := by
  have lv' := live' live hB'
  unfold chosenTable
  exact div_ne_zero (live _ _) (mul_ne_zero (magnitude_ne_zero hl hr live _)
    (magnitude_ne_zero hr hl lv' _))

theorem relPhasesRoots_of_relOrder {T : Fin l → Fin r → ℂ} {d : ChosenColours T} {h : ℕ}
    (o : RelOrder d h) : RelPhasesRoots d :=
  fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨h, o.1, o.2 x⟩

/-- The linear form `f ↦ ∑_ρ n_ρ f(ρ)` of the weighted sums. -/
theorem weightedForm_smul (S : Finset ℝ) (n : ℝ → ℕ) (k : ℂ) (f : ℝ → ℂ) :
    ∑ ρ ∈ S, (n ρ : ℂ) * (k • f) ρ = k * ∑ ρ ∈ S, (n ρ : ℂ) * f ρ := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- The profile law on one side, from Test 3 and the periodicity of the profiles. -/
theorem colourProfileLaw_side {T : Fin l → Fin r → ℂ} (d : ChosenColours T) {e m : ℕ}
    (τ : TwinClass T ≃ (Fin e → Bool) × Fin m) {h : ℕ} (o : RelOrder d h) (t3 : ProfileTest d h)
    (g : (Fin e → Bool) × Fin m → ℂ) (hg : ∀ p, IsOfFinOrder (g p)) (deg : ℕ) :
    ∃ π : ℂ → ℂ, ∀ a : Fin m, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
      g (fun _ => false, a) ^ deg • onReals (profile d (τ.symm (fun _ => false, a)) deg) =
        ε • π := by
  obtain ⟨C₀, hC₀⟩ := t3 (deg % h) (Nat.mod_lt _ o.1)
  have hP : ∀ C, profile d C deg ≠ 0 → ∃ ε : ℂ, IsOfFinOrder ε ∧
      profile d C deg = ε • profile d C₀ deg := by
    intro C hC
    rw [profile_mod d o.2 C deg] at hC ⊢
    rw [profile_mod d o.2 C₀ deg]
    exact hC₀ C hC
  obtain ⟨π, hπ⟩ := profileLaw_of_test (fun C => profile d C deg) C₀ hP
    (fun C => g (τ C) ^ deg) (fun C => (hg _).pow)
  refine ⟨π, fun a => ?_⟩
  obtain ⟨ε, hε, e⟩ := hπ (τ.symm (fun _ => false, a))
  rw [Equiv.apply_symm_apply] at e
  exact ⟨ε, hε, e⟩

/-- The sign law on one side at one degree, from Test 3, admissibility and the sign law on the
weighted sums. -/
theorem colourSignLaw_side {T : Fin l → Fin r → ℂ} (d : ChosenColours T) {e m : ℕ}
    (τ : TwinClass T ≃ (Fin e → Bool) × Fin m) {h : ℕ} (o : RelOrder d h) (t3 : ProfileTest d h)
    {n : ℝ → ℕ} (adm : Admissible d h n) (g : (Fin e → Bool) × Fin m → ℂ) (deg : ℕ)
    (b : Fin e → Bool)
    (hW : ∀ p, g p ^ deg * ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) *
        profile d (τ.symm p) deg ρ = wordSign b p.1 * (g (fun _ => false, p.2) ^ deg *
        ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) *
          profile d (τ.symm (fun _ => false, p.2)) deg ρ)) :
    ∀ (s : Fin e → Bool) (a : Fin m), g (s, a) ^ deg • onReals (profile d (τ.symm (s, a)) deg) =
      wordSign b s • (g (fun _ => false, a) ^ deg •
        onReals (profile d (τ.symm (fun _ => false, a)) deg)) := by
  obtain ⟨C₀, hC₀⟩ := t3 (deg % h) (Nat.mod_lt _ o.1)
  have hP : ∀ C, profile d C deg ≠ 0 → ∃ ε : ℂ, profile d C deg = ε • profile d C₀ deg := by
    intro C hC
    rw [profile_mod d o.2 C deg] at hC ⊢
    rw [profile_mod d o.2 C₀ deg]
    obtain ⟨ε, -, e⟩ := hC₀ C hC
    exact ⟨ε, e⟩
  have hadm : profile d C₀ deg ≠ 0 → ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) *
      profile d C₀ deg ρ ≠ 0 := by
    intro hne
    rw [profile_mod d o.2 C₀ deg] at hne ⊢
    exact adm.2 C₀ (deg % h) (Nat.mod_lt _ o.1) hne
  exact signLaw_of_weighted τ (fun C => profile d C deg) C₀ hP
    (fun f => ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) * f ρ)
    (weightedForm_smul _ n) hadm (fun p => g p ^ deg) b hW

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (hB' : B' = transposeTable B)

include hl hr live hB' in
/-- **The steps pass when the stage passes.** If the second stage passes on both sides, with a
common order `h` of the relative phases and admissible multiplicities `n`, `n'`, and the
labelling passes (T1) to (T4) with square roots `κ_j` of the quotients and a common order `h'`
of the phases, then the labelling of the steps passes the class tests, Step 8 and Step 9. -/
theorem steps_of_passes {h : ℕ} (o : RelOrder c h) (o' : RelOrder c' h) (t3 : ProfileTest c h)
    (t3' : ProfileTest c' h) {n n' : ℝ → ℕ} (adm : Admissible c h n) (adm' : Admissible c' h n')
    (κ : Fin σ.e → ℂ) (hκ : ∀ j, κ j ^ 2 = couplingQuotient c c' σ j) {h' : ℕ}
    (oh : PhaseOrder c c' σ κ h') (pass : Passes c c' σ n n' κ h') :
    (toLabelling c c' σ κ).ClassPass ∧ (toLabelling c c' σ κ).Step8Pass ∧
      (toLabelling c c' σ κ).Step9Pass := by
  have lv' := live' live hB'
  obtain ⟨p1, ⟨p2h, p2g, p2g'⟩, p3, p4⟩ := pass
  have t2 := relPhasesRoots_of_relOrder o
  have t2' := relPhasesRoots_of_relOrder o'
  refine ⟨?_, ?_, ?_⟩
  · -- the class tests
    refine ⟨fun x x' => ?_, fun y y' => ?_, ?_, ?_⟩
    · change _ ↔ (σ.left (twinClass B x)).1 = (σ.left (twinClass B x')).1 ∧
        (σ.left (twinClass B x)).2 = (σ.left (twinClass B x')).2
      rw [← Prod.ext_iff, σ.left.injective.eq_iff, twinClass_eq_iff]
    · subst hB'
      change _ ↔ (σ.right (twinClass _ y)).1 = (σ.right (twinClass _ y')).1 ∧
        (σ.right (twinClass _ y)).2 = (σ.right (twinClass _ y')).2
      rw [← Prod.ext_iff, σ.right.injective.eq_iff, twinClass_eq_iff]
    · exact alignedMagnitudes_of_tests c hl hr live o.1 t2 t3
    · subst hB'
      exact alignedMagnitudes_of_tests c' hr hl lv' o.1 t2' t3'
  · -- Step 8
    refine
      { coupling_ne_zero := fun j h0 => ?_
        coupling_pow_four := p1
        coupling_sq := hκ
        hadamard := p2h
        rowGauge_torsion := fun a s => p2g (s, a)
        colGauge_torsion := fun a s => p2g' (s, a)
        rowTwin_torsion := fun x => by rw [rowTwin_eq c c' σ κ hl hr live hB']; exact t2 x
        colTwin_torsion := fun y => by rw [colTwin_eq c c' σ κ hl hr live hB']; exact t2' y
        display := fun x y => ?_ }
    · have e := hκ j
      have h0' : κ j = 0 := h0
      rw [h0', zero_pow two_ne_zero] at e
      unfold couplingQuotient at e
      have := chosenTable_ne_zero c c' σ hl hr live hB'
      exact (div_ne_zero (mul_ne_zero (this _ _) (this _ _))
        (mul_ne_zero (this _ _) (this _ _))) e.symm
    · rw [rowPhaseOf_eq c c' σ κ hl hr live hB', colPhaseOf_eq c c' σ κ hl hr live hB']
      have e3 := p3 (σ.left (twinClass B x)) (σ.right (twinClass B' y))
      simp only [chosenTable, Equiv.symm_apply_apply] at e3
      have e1 := row_eq_relPhase c hl hr live x y
      have e2 := row_eq_relPhase c' hr hl lv' y (c.rep x)
      have t1 : B' y (c.rep x) = B (c.rep x) y := by subst hB'; rfl
      have t2 : B' (c'.rep y) (c.rep x) = B (c.rep x) (c'.rep y) := by subst hB'; rfl
      rw [t1, t2] at e2
      change B x y / ((magnitude B x : ℂ) * (magnitude B' y : ℂ)) = scale c c' σ *
        wordFactor κ (σ.left (twinClass B x)).1 (σ.right (twinClass B' y)).1 *
        hadamard c c' σ (σ.left (twinClass B x)).2 (σ.right (twinClass B' y)).2 *
        (relPhase c x * gauge c c' σ κ (σ.left (twinClass B x))) *
        (relPhase c' y * gauge' c c' σ κ (σ.right (twinClass B' y)))
      have m1 := magnitude_ne_zero hl hr live x
      have m2 := magnitude_ne_zero hl hr live (c.rep x)
      have m3 := magnitude_ne_zero hr hl lv' y
      have m4 := magnitude_ne_zero hr hl lv' (c'.rep y)
      have e3' : B (c.rep x) (c'.rep y) = (magnitude B (c.rep x) : ℂ) *
          (magnitude B' (c'.rep y) : ℂ) * (scale c c' σ * gauge c c' σ κ (σ.left (twinClass B x)) *
          gauge' c c' σ κ (σ.right (twinClass B' y)) *
          hadamard c c' σ (σ.left (twinClass B x)).2 (σ.right (twinClass B' y)).2 *
          wordFactor κ (σ.left (twinClass B x)).1 (σ.right (twinClass B' y)).1) := by
        rw [← e3]; field_simp
      rw [e1, e2, e3']
      field_simp
  · -- Step 9
    have hθ : ∀ x, (toLabelling c c' σ κ).rowPhaseOf x ^ h' = 1 := by
      rw [rowPhaseOf_eq c c' σ κ hl hr live hB']; exact oh.2.1
    have hθ' : ∀ y, (toLabelling c c' σ κ).colPhaseOf y ^ h' = 1 := by
      rw [colPhaseOf_eq c c' σ κ hl hr live hB']; exact oh.2.2
    refine ⟨fun deg => ?_, ?_, fun deg => ?_, ?_⟩
    · obtain ⟨π, hπ⟩ := colourProfileLaw_side c σ.left o t3 (gauge c c' σ κ) p2g deg
      refine ⟨π, fun a => ?_⟩
      obtain ⟨ε, hε, e⟩ := hπ a
      exact ⟨ε, hε, (colourProfile_eq c c' σ κ hl hr live hB' _ a deg).trans e⟩
    · refine (signLaw_one_to_iff _ _ _ _ oh.1 hθ).mp fun deg hdeg => ?_
      obtain ⟨b, hb⟩ := (p4 deg hdeg).1
      refine ⟨b, fun s a => ?_⟩
      have hW : ∀ p, _ := fun p => (weightedSum_eq_gauge c c' σ κ n p deg).symm.trans
        ((hb p).trans (by rw [weightedSum_eq_gauge]))
      exact (colourProfile_eq c c' σ κ hl hr live hB' s a deg).trans
        ((colourSignLaw_side c σ.left o t3 adm (gauge c c' σ κ) deg b hW s a).trans
          (congrArg (wordSign b s • ·)
            (colourProfile_eq c c' σ κ hl hr live hB' (fun _ => false) a deg).symm))
    · obtain ⟨π, hπ⟩ := colourProfileLaw_side c' σ.right o' t3' (gauge' c c' σ κ) p2g' deg
      refine ⟨π, fun a => ?_⟩
      obtain ⟨ε, hε, e⟩ := hπ a
      exact ⟨ε, hε, (colourProfile_eq' c c' σ κ hl hr live hB' _ a deg).trans e⟩
    · refine (signLaw_one_to_iff _ _ _ _ oh.1 hθ').mp fun deg hdeg => ?_
      obtain ⟨b, hb⟩ := (p4 deg hdeg).2
      refine ⟨b, fun s a => ?_⟩
      have hW : ∀ q, _ := fun q => (weightedSum_eq_gauge' c c' σ κ n' q deg).symm.trans
        ((hb q).trans (by rw [weightedSum_eq_gauge']))
      exact (colourProfile_eq' c c' σ κ hl hr live hB' s a deg).trans
        ((colourSignLaw_side c' σ.right o' t3' adm' (gauge' c c' σ κ) deg b hW s a).trans
          (congrArg (wordSign b s • ·)
            (colourProfile_eq' c c' σ κ hl hr live hB' (fun _ => false) a deg).symm))

end SymPlGH.Paper.Stages
