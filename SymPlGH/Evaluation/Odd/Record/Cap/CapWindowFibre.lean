module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.TupleProgram
public import SymPlGH.Evaluation.Odd.Record.PrefixCupFibre

/-!
# The kernel of two fibre states as the pairing of their window densities

Lemma 15.23 (the pairing identity `tr_Y(M_z M_{z'}) = |s_{z'}^* s_z|²`), Theorem 15.22.

The kernel of two fibre states on a window, `Σ_{w,w'} |Σ_y G(w y) conj G'(w' y)|²` (`fibreKernelC`), is a positive count
times the pairing `Σ_{s,s'} conj ρ(s,s') ρ'(s,s')` of their reduced densities on the window (`windowDensityC`). Both are
a sum over two pairs of assignments, each pair agreeing off the window, with the letters on the window of the first pair
equal to those of the second (`windowPairSum`): the pairing by summing over the basis tuples of the window
(`sum_star_windowDensityC_mul`), the kernel by summing over the assignments `w`, `w'` off the window, which counts each
term once for every assignment agreeing with a given one off the window (`fibreKernelC_eq_agreeCount_mul`). So the
kernel vanishes exactly when the pairing does (`fibreKernelC_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

section Window

variable {S : SiteAlphabet} {m : ℕ}

/-- Agreement off `Y` is symmetric. -/
theorem agreeOff_symm {u : List (Fin S.types)} {Y : List ℕ} {x w : Overlap.Assignment u}
    (h : Overlap.AgreeOff Y x w) : Overlap.AgreeOff Y w x := fun i hi => (h i hi).symm

/-- Agreement off `Y` is transitive. -/
theorem agreeOff_trans {u : List (Fin S.types)} {Y : List ℕ} {x w v : Overlap.Assignment u}
    (h₁ : Overlap.AgreeOff Y x w) (h₂ : Overlap.AgreeOff Y w v) : Overlap.AgreeOff Y x v :=
  fun i hi => (h₁ i hi).trans (h₂ i hi)

open Classical in
/-- **The number of assignments agreeing with `x` off a window.** -/
def agreeCount {u : List (Fin S.types)} (Y : List ℕ) (x : Overlap.Assignment u) : ℂ :=
  ∑ w : Overlap.Assignment u, if Overlap.AgreeOff Y x w then 1 else 0

/-- **Every assignment agrees off a window with equally many assignments**: the bijection swapping the letters of `x`
and `y` off the window carries one class to the other. -/
theorem agreeCount_eq {u : List (Fin S.types)} (Y : List ℕ) (x y : Overlap.Assignment u) :
    agreeCount Y x = agreeCount Y y := by
  classical
  let φ : Overlap.Assignment u ≃ Overlap.Assignment u :=
    Equiv.piCongrRight fun i => if i.val ∈ Y then Equiv.refl _ else Equiv.swap (x i) (y i)
  unfold agreeCount
  refine Fintype.sum_equiv φ _ _ fun w => ?_
  have key : Overlap.AgreeOff Y x w ↔ Overlap.AgreeOff Y y (φ w) := by
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have e : φ w i = Equiv.swap (x i) (y i) (w i) := by simp [φ, Equiv.piCongrRight, hi]
      rw [e, ← h i hi, Equiv.swap_apply_left]
    · have e : φ w i = Equiv.swap (x i) (y i) (w i) := by simp [φ, Equiv.piCongrRight, hi]
      have h' := h i hi
      rw [e] at h'
      have := congrArg (Equiv.swap (x i) (y i)) h'
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact this
  simp only [key]

/-- The count of the assignments agreeing with `x` off a window is positive. -/
theorem agreeCount_ne_zero {u : List (Fin S.types)} (Y : List ℕ) (x : Overlap.Assignment u) : agreeCount Y x ≠ 0 := by
  classical
  unfold agreeCount
  rw [Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

variable (coeff : Fin m → List ℕ → ℂ)

open Classical in
/-- **The canonical form of the pairing of two fibre states through a window**: the sum over pairs of assignments of
each word, agreeing off the window, with the letters on the window of the first pair equal to those of the second. -/
def windowPairSum (raw raw' : RawProductPair S m) (Y : List ℕ) : ℂ :=
  ∑ x : Overlap.Assignment raw.1, ∑ x' : Overlap.Assignment raw.1, ∑ y : Overlap.Assignment raw'.1,
    ∑ y' : Overlap.Assignment raw'.1,
      if (Y.map (Overlap.letterAt x) = Y.map (Overlap.letterAt y) ∧
          Y.map (Overlap.letterAt x') = Y.map (Overlap.letterAt y')) ∧
          (Overlap.AgreeOff Y x x' ∧ Overlap.AgreeOff Y y y') then
        star (blockPartialOverlapC coeff raw x) * blockPartialOverlapC coeff raw x' *
          (blockPartialOverlapC coeff raw' y * star (blockPartialOverlapC coeff raw' y'))
      else 0

/-- **Two sums over the basis tuples of the window pick the tuples of the letters.** -/
theorem sum_sum_window_ite {UY : List (Fin S.types)} (l₁ l₂ m₁ m₂ : List ℕ)
    (h₁ : ∃ s : WordIdx S.spin UY, wordIdxNats s = l₁) (h₂ : ∃ s : WordIdx S.spin UY, wordIdxNats s = m₁)
    (P Q : Prop) [Decidable P] [Decidable Q] (c : ℂ) :
    (∑ s : WordIdx S.spin UY, ∑ s' : WordIdx S.spin UY,
      if (l₁ = wordIdxNats s ∧ m₁ = wordIdxNats s' ∧ P) ∧ (l₂ = wordIdxNats s ∧ m₂ = wordIdxNats s' ∧ Q) then c
      else 0) = if (l₁ = l₂ ∧ m₁ = m₂) ∧ (P ∧ Q) then c else 0 := by
  classical
  obtain ⟨s₀, hs₀⟩ := h₁
  obtain ⟨s₀', hs₀'⟩ := h₂
  rw [Finset.sum_eq_single s₀ (fun s _ hs => Finset.sum_eq_zero fun s' _ => ite_eq_right_iff.mpr fun h =>
      absurd (wordIdxNats_injective (h.1.1.symm.trans hs₀.symm)) hs) (by simp)]
  rw [Finset.sum_eq_single s₀' (fun s' _ hs' => ite_eq_right_iff.mpr fun h =>
      absurd (wordIdxNats_injective (h.1.2.1.symm.trans hs₀'.symm)) hs') (by simp)]
  subst hs₀ hs₀'
  by_cases ha : l₂ = wordIdxNats s₀
  · subst ha
    by_cases hb : m₂ = wordIdxNats s₀'
    · subst hb
      by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
    · have hb' : ¬wordIdxNats s₀' = m₂ := fun h => hb h.symm
      simp [hb, hb']
  · have ha' : ¬wordIdxNats s₀ = l₂ := fun h => ha h.symm
    simp [ha, ha']

/-- **The pairing of the window densities of two fibre states is the canonical window sum** (Lemma 15.23): summing
over the basis tuples of the window ties the letters on the window of the two pairs of assignments. -/
theorem sum_star_windowDensityC_mul (raw raw' : RawProductPair S m) (Y : List ℕ) (UY : List (Fin S.types))
    (hv : ∀ x : Overlap.Assignment raw.1, ∃ s : WordIdx S.spin UY, wordIdxNats s = Y.map (Overlap.letterAt x)) :
    ∑ s, ∑ s', star (windowDensityC coeff raw Y UY s s') * windowDensityC coeff raw' Y UY s s' =
      windowPairSum coeff raw raw' Y := by
  classical
  unfold windowDensityC windowPairSum
  simp only [Matrix.of_apply, star_sum, Finset.sum_mul_sum, apply_ite star, star_zero,
    ite_zero_mul_ite_zero]
  have hre : ∀ F : WordIdx S.spin UY → WordIdx S.spin UY → Overlap.Assignment raw.1 → Overlap.Assignment raw'.1 →
      Overlap.Assignment raw.1 → Overlap.Assignment raw'.1 → ℂ,
      (∑ s, ∑ s', ∑ a, ∑ b, ∑ a', ∑ b', F s s' a b a' b') = ∑ a, ∑ a', ∑ b, ∑ b', ∑ s, ∑ s', F s s' a b a' b' := by
    intro F
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun p => (p.2.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1),
        fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.1, q.2.2.1, q.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun _ => rfl
  rw [hre]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => ?_
  rw [sum_sum_window_ite _ _ _ _ (hv x) (hv x')]
  congr 1
  rw [star_mul', star_star]

/-- **Two sums over the assignments agreeing off the window count the classes.** -/
theorem sum_sum_agree_ite {u u' : List (Fin S.types)} (Y : List ℕ) (a a' : Overlap.Assignment u)
    (b b' : Overlap.Assignment u') (P Q : Prop) (c : ℂ)
    {d₁ : ∀ (w : Overlap.Assignment u) (w' : Overlap.Assignment u'),
      Decidable ((Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ P) ∧
        (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧ Q))}
    [d₂ : Decidable ((Overlap.AgreeOff Y a a' ∧ Overlap.AgreeOff Y b b') ∧ (P ∧ Q))] :
    (∑ w : Overlap.Assignment u, ∑ w' : Overlap.Assignment u',
      @ite ℂ ((Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ P) ∧
          (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧ Q)) (d₁ w w') c 0) =
      @ite ℂ ((Overlap.AgreeOff Y a a' ∧ Overlap.AgreeOff Y b b') ∧ (P ∧ Q)) d₂
        (agreeCount Y a * agreeCount Y b * c) 0 := by
  classical
  by_cases ha : Overlap.AgreeOff Y a a'
  · by_cases hb : Overlap.AgreeOff Y b b'
    · have e : ∀ (w : Overlap.Assignment u) (w' : Overlap.Assignment u'),
          ((Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ P) ∧
            (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧ Q)) ↔
            (Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w') ∧ (P ∧ Q) := fun w w' =>
        ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2, h.2.2.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.1⟩,
          agreeOff_trans (agreeOff_symm ha) h.1.1, agreeOff_trans (agreeOff_symm hb) h.1.2, h.2.2⟩⟩
      simp only [e, ha, hb, true_and]
      by_cases hpq : P ∧ Q
      · simp only [hpq, and_true, ↓reduceIte]
        have hsplit : ∀ (w : Overlap.Assignment u) (w' : Overlap.Assignment u'),
            (if Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' then c else 0) =
              (if Overlap.AgreeOff Y a w then (1 : ℂ) else 0) *
                ((if Overlap.AgreeOff Y b w' then (1 : ℂ) else 0) * c) := by
          intro w w'
          split_ifs <;> simp_all
        simp only [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
        unfold agreeCount
        ring
      · simp [hpq]
    · have e : ∀ (w : Overlap.Assignment u) (w' : Overlap.Assignment u'),
          ¬((Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ P) ∧
            (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧ Q)) := fun w w' h =>
        hb (agreeOff_trans h.1.2.1 (agreeOff_symm h.2.2.1))
      rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ =>
        ite_eq_right_iff.mpr fun h => absurd h (e w w')]
      exact (ite_eq_right_iff.mpr fun h => absurd h.1.2 hb).symm
  · have e : ∀ (w : Overlap.Assignment u) (w' : Overlap.Assignment u'),
        ¬((Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ P) ∧
          (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧ Q)) := fun w w' h =>
      ha (agreeOff_trans h.1.1 (agreeOff_symm h.2.1))
    rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ =>
      ite_eq_right_iff.mpr fun h => absurd h (e w w')]
    exact (ite_eq_right_iff.mpr fun h => absurd h.1.1 ha).symm

/-- **The kernel of two fibre states on a window is a positive count times the canonical window sum**
(Theorem 15.22 and Lemma 15.23). -/
theorem fibreKernelC_eq_agreeCount_mul (raw raw' : RawProductPair S m) (Y : List ℕ)
    (x₀ : Overlap.Assignment raw.1) (y₀ : Overlap.Assignment raw'.1) :
    fibreKernelC coeff raw raw' Y = agreeCount Y x₀ * agreeCount Y y₀ * windowPairSum coeff raw raw' Y := by
  classical
  unfold fibreKernelC kernelPairC
  simp only [star_sum, Finset.sum_mul_sum, apply_ite star, star_zero, ite_zero_mul_ite_zero]
  have hre : ∀ F : Overlap.Assignment raw.1 → Overlap.Assignment raw'.1 → Overlap.Assignment raw.1 →
      Overlap.Assignment raw.1 → Overlap.Assignment raw'.1 → Overlap.Assignment raw'.1 → ℂ,
      (∑ w, ∑ w', ∑ a, ∑ a', ∑ b, ∑ b', F w w' a a' b b') = ∑ a, ∑ a', ∑ b, ∑ b', ∑ w, ∑ w', F w w' a a' b b' := by
    intro F
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1),
        fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun _ => rfl
  rw [hre]
  have hinner : ∀ (a a' : Overlap.Assignment raw.1) (b b' : Overlap.Assignment raw'.1),
      (∑ w : Overlap.Assignment raw.1, ∑ w' : Overlap.Assignment raw'.1,
        if (Overlap.AgreeOff Y a w ∧ Overlap.AgreeOff Y b w' ∧ ∀ p ∈ Y, Overlap.letterAt a p = Overlap.letterAt b p) ∧
            (Overlap.AgreeOff Y a' w ∧ Overlap.AgreeOff Y b' w' ∧
              ∀ p ∈ Y, Overlap.letterAt a' p = Overlap.letterAt b' p) then
          blockPartialOverlapC coeff raw a * star (blockPartialOverlapC coeff raw' b) *
            star (blockPartialOverlapC coeff raw a' * star (blockPartialOverlapC coeff raw' b'))
        else 0) =
      agreeCount Y x₀ * agreeCount Y y₀ * (if (Y.map (Overlap.letterAt a') = Y.map (Overlap.letterAt b') ∧
          Y.map (Overlap.letterAt a) = Y.map (Overlap.letterAt b)) ∧
          (Overlap.AgreeOff Y a' a ∧ Overlap.AgreeOff Y b' b) then
        star (blockPartialOverlapC coeff raw a') * blockPartialOverlapC coeff raw a *
          (blockPartialOverlapC coeff raw' b' * star (blockPartialOverlapC coeff raw' b))
        else 0) := by
    intro a a' b b'
    rw [sum_sum_agree_ite, agreeCount_eq Y a x₀, agreeCount_eq Y b y₀]
    have hc : ((Overlap.AgreeOff Y a a' ∧ Overlap.AgreeOff Y b b') ∧
        ((∀ p ∈ Y, Overlap.letterAt a p = Overlap.letterAt b p) ∧
          ∀ p ∈ Y, Overlap.letterAt a' p = Overlap.letterAt b' p)) ↔
        ((Y.map (Overlap.letterAt a') = Y.map (Overlap.letterAt b') ∧
          Y.map (Overlap.letterAt a) = Y.map (Overlap.letterAt b)) ∧
          (Overlap.AgreeOff Y a' a ∧ Overlap.AgreeOff Y b' b)) := by
      simp only [List.map_inj_left]
      exact ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, agreeOff_symm h.1.1, agreeOff_symm h.1.2⟩,
        fun h => ⟨⟨agreeOff_symm h.2.1, agreeOff_symm h.2.2⟩, h.1.2, h.1.1⟩⟩
    by_cases h : (Y.map (Overlap.letterAt a') = Y.map (Overlap.letterAt b') ∧
        Y.map (Overlap.letterAt a) = Y.map (Overlap.letterAt b)) ∧
        (Overlap.AgreeOff Y a' a ∧ Overlap.AgreeOff Y b' b)
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h, star_mul', star_star]
      ring
    · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h, mul_zero]
  simp only [hinner, ← Finset.mul_sum]
  refine congrArg (fun t => agreeCount Y x₀ * agreeCount Y y₀ * t) ?_
  unfold windowPairSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]

/-- **The kernel of two fibre states on a window vanishes exactly when the pairing of their window densities does**
(Theorem 15.22 and Lemma 15.23), when the letters of every assignment on the window are those of a basis tuple of the
pieces of the window. -/
theorem fibreKernelC_ne_zero_iff (raw raw' : RawProductPair S m) (Y : List ℕ) (UY : List (Fin S.types))
    (hv : ∀ x : Overlap.Assignment raw.1, ∃ s : WordIdx S.spin UY, wordIdxNats s = Y.map (Overlap.letterAt x)) :
    fibreKernelC coeff raw raw' Y ≠ 0 ↔
      ∑ s, ∑ s', star (windowDensityC coeff raw Y UY s s') * windowDensityC coeff raw' Y UY s s' ≠ 0 := by
  rw [sum_star_windowDensityC_mul coeff raw raw' Y UY hv]
  rcases isEmpty_or_nonempty (Overlap.Assignment raw.1) with h | ⟨⟨x₀⟩⟩
  · simp [fibreKernelC, windowPairSum]
  rcases isEmpty_or_nonempty (Overlap.Assignment raw'.1) with h' | ⟨⟨y₀⟩⟩
  · simp [fibreKernelC, windowPairSum]
  rw [fibreKernelC_eq_agreeCount_mul coeff raw raw' Y x₀ y₀]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
    mul_ne_zero (mul_ne_zero (agreeCount_ne_zero Y x₀) (agreeCount_ne_zero Y y₀))⟩

end Window

end SymPlGH.Evaluation.Odd.Record
