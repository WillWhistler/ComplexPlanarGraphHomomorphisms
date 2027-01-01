module

public import SymPlGH.Problem.Odd.OddSpectrumQuotientReturns
public import SymPlGH.Problem.Odd.OddSpectrumChartGroup

/-!
# Prime-power returns of a closed spectrum sweep

Induct on the order of the ambient group. A nontrivial common
kernel can be removed without identifying distinct spectrum points.
With trivial common kernel, the chart group supplies a nontrivial
stabilizer, whose two offsets lift the quotient return times.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

universe u v w x y

private theorem inverseSweep_powerReturns_aux (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ {A : Type u} {I : Type v} {C : Type w} {D : Type x} {F : Type y}
      [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
      [Finite A] [Finite I] [Finite C] [Finite D] [Finite F]
      {spectrum : I ↪ A} (_size : Nat.card A = n) (_ambient : IsPGroup p (Multiplicative A))
      (odd : Odd (Nat.card A)) (first : SpectrumChart spectrum C)
      (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F),
      first.ClosesWith second third → first.ClosesWith third second → second.ClosesWith third first →
      ∀ t, ∃ k : ℕ, ((first.inverseSweepLegs second third odd)^[p ^ k]) t = t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A I C D F _ _ _ _ _ _ _ _ _ spectrum size ambient odd first second third closed₁₂ closed₁₃ closed₂₃
    by_cases subsingleton : Subsingleton I
    · let _ := subsingleton
      exact fun t => ⟨0, Subsingleton.elim _ _⟩
    have _ : Nontrivial I := not_subsingleton_iff_nontrivial.mp subsingleton
    have descend (H : AddSubgroup A) (nontrivial : H ≠ ⊥)
        (sep₁ : first.SeparatesQuotient H) (sep₂ : second.SeparatesQuotient H) (sep₃ : third.SeparatesQuotient H) :
        ∀ t, ∃ k : ℕ, (((first.quotientChart H sep₁).inverseSweepLegs
          (second.quotientChart H sep₂) (third.quotientChart H sep₃) (odd_quotient_card H odd))^[p ^ k]) t = t := by
      let _ : Finite (QuotientPoints spectrum H) := Finite.of_surjective _ (quotientPoint_surjective spectrum H)
      exact ih (Nat.card (A ⧸ H)) ((quotient_card_lt H nontrivial).trans_eq size) rfl
        (isPGroup_quotient H p ambient) (odd_quotient_card H odd)
        (first.quotientChart H sep₁) (second.quotientChart H sep₂) (third.quotientChart H sep₃)
        (first.quotientChart_closesWith second third H sep₁ sep₂ sep₃ closed₁₂)
        (first.quotientChart_closesWith third second H sep₁ sep₃ sep₂ closed₁₃)
        (second.quotientChart_closesWith third first H sep₂ sep₃ sep₁ closed₂₃)
    let K := (first.read.ker ⊓ second.read.ker) ⊓ third.read.ker
    by_cases trivial : K = ⊥
    · have intersection (a : A) (a₁ : first.read a = 0) (a₂ : second.read a = 0) (a₃ : third.read a = 0) : a = 0 := by
        have live : a ∈ K := ⟨⟨a₁, a₂⟩, a₃⟩
        exact AddSubgroup.mem_bot.mp (trivial ▸ live)
      obtain ⟨a, nonzero, moves⟩ := first.exists_stabilizing_translation p ambient second third
        closed₁₂ closed₁₃ closed₂₃ intersection
      let H := stabilizingTranslations spectrum
      have member : a ∈ H := (mem_stabilizingTranslations_iff spectrum a).mpr moves
      have nontrivial : H ≠ ⊥ := fun eq => nonzero (AddSubgroup.mem_bot.mp (eq ▸ member))
      have stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a := exists_point_of_stabilizingTranslation spectrum
      let sep₁ := first.separatesQuotient_of_stable H stable
      let sep₂ := second.separatesQuotient_of_stable H stable
      let sep₃ := third.separatesQuotient_of_stable H stable
      exact inverseSweep_returns_of_stable_quotient p ambient first second third odd H stable
        sep₁ sep₂ sep₃ (descend H nontrivial sep₁ sep₂ sep₃)
    · have sub₁ : K ≤ first.read.ker := le_trans inf_le_left inf_le_left
      have sub₂ : K ≤ second.read.ker := le_trans inf_le_left inf_le_right
      have sub₃ : K ≤ third.read.ker := inf_le_right
      let sep₁ := first.separatesQuotient_of_le_ker K sub₁
      let sep₂ := second.separatesQuotient_of_le_ker K sub₂
      let sep₃ := third.separatesQuotient_of_le_ker K sub₃
      have projInj := first.quotientPoint_injective_of_le_ker K sub₁
      have legsInj : Function.Injective (quotientLegs spectrum K) := fun _ _ eq =>
        Prod.ext (projInj (congrArg Prod.fst eq)) (projInj (congrArg Prod.snd eq))
      have equivariant := first.quotientLegs_semiconj_inverseSweep second third K sep₁ sep₂ sep₃ odd
      intro t
      obtain ⟨k, fixed⟩ := descend K trivial sep₁ sep₂ sep₃ (quotientLegs spectrum K t)
      exact ⟨k, legsInj ((equivariant.iterate_right (p ^ k) t).trans fixed)⟩

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable [Finite A] [Finite I] [Finite C] [Finite D] [Finite F] {spectrum : I ↪ A}

/-- Every state of the sweep has a p-power return when its three
p-group charts satisfy support closure. -/
theorem sweep_exists_powerReturn (p : ℕ) [Fact p.Prime] (ambient : IsPGroup p (Multiplicative A))
    (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (odd₁ : Odd (Nat.card C)) (odd₂ : Odd (Nat.card D)) (odd₃ : Odd (Nat.card F))
    (closed₁₂ : first.ClosesWith second third) (closed₁₃ : first.ClosesWith third second)
    (closed₂₃ : second.ClosesWith third first) :
    ∀ t, ∃ k : ℕ, ((first.sweep second third odd odd₁ odd₂)^[p ^ k]) t = t := by
  let step := first.sweep second third odd odd₁ odd₂
  have inverse : ⇑step.symm = first.inverseSweepLegs second third odd :=
    funext (first.sweep_symm_eq_inverseSweepLegs second third odd odd₁ odd₂ odd₃)
  intro t
  obtain ⟨k, fixed⟩ := inverseSweep_powerReturns_aux p (Nat.card A) rfl ambient odd first second third
    closed₁₂ closed₁₃ closed₂₃ t
  have inverseFixed : (step.symm^[p ^ k]) t = t := by rwa [inverse]
  have undo := (show Function.LeftInverse step step.symm from step.apply_symm_apply).iterate (p ^ k) t
  exact ⟨k, (congrArg (step^[p ^ k]) inverseFixed).symm.trans undo⟩

/-- An odd prime gives an odd return in the exponent convention of
the two-step sweep diagonal. -/
theorem sweep_exists_oddReturn (p : ℕ) [Fact p.Prime] (oddPrime : Odd p)
    (ambient : IsPGroup p (Multiplicative A))
    (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (odd₁ : Odd (Nat.card C)) (odd₂ : Odd (Nat.card D)) (odd₃ : Odd (Nat.card F))
    (closed₁₂ : first.ClosesWith second third) (closed₁₃ : first.ClosesWith third second)
    (closed₂₃ : second.ClosesWith third first) :
    ∀ t, ∃ k : ℕ, ((first.sweep second third odd odd₁ odd₂)^[2 * k + 1]) t = t := by
  intro t
  obtain ⟨n, fixed⟩ := first.sweep_exists_powerReturn p ambient second third odd odd₁ odd₂ odd₃
    closed₁₂ closed₁₃ closed₂₃ t
  obtain ⟨k, eq⟩ := oddPrime.pow (n := n)
  have exponent : p ^ n = 2 * k + 1 := by omega
  exact ⟨k, exponent ▸ fixed⟩

end SymPlGH.TwoSorted.SpectrumChart
