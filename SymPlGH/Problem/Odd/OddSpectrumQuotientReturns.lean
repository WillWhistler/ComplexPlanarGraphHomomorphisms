module

public import SymPlGH.Problem.Odd.OddSpectrumQuotientSweep
public import SymPlGH.Problem.Odd.OddSpectrumTranslationAction
public import SymPlGH.Problem.Odd.OddSweepFibreLift
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Lifting p-power sweep returns

The quotient by a common kernel has singleton fibres. A quotient
by stable translations instead has fibres on which the two offsets
act transitively. The inverse sweep commutes with those offsets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A} [Finite A]

private theorem isPGroup_prod {G H : Type*} [Group G] [Group H] {p : ℕ}
    (first : IsPGroup p G) (second : IsPGroup p H) : IsPGroup p (G × H) := by
  intro xy
  obtain ⟨a, power₁⟩ := first xy.1
  obtain ⟨b, power₂⟩ := second xy.2
  refine ⟨a + b, Prod.ext ?_ ?_⟩
  · change xy.1 ^ p ^ (a + b) = 1
    rw [pow_add, pow_mul, power₁, one_pow]
  · change xy.2 ^ p ^ (a + b) = 1
    rw [Nat.add_comm a b, pow_add, pow_mul, power₂, one_pow]

omit [Finite A] in
/-- If an ambient subgroup lies in the kernel of a chart, projecting
spectrum points by it is injective. -/
theorem quotientPoint_injective_of_le_ker (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (sub : H ≤ chart.read.ker) : Function.Injective (quotientPoint spectrum H) := by
  intro t u eq
  have diff := (quotientPoint_eq_iff spectrum H t u).mp eq
  have zero : chart.read (spectrum t - spectrum u) = 0 := sub diff
  rw [map_sub, sub_eq_zero] at zero
  exact chart.read_injective zero

/-- A quotient by a nontrivial subgroup has strictly smaller finite
ambient group. -/
theorem quotient_card_lt (H : AddSubgroup A) (nontrivial : H ≠ ⊥) : Nat.card (A ⧸ H) < Nat.card A := by
  have card : Nat.card H * Nat.card (A ⧸ H) = Nat.card A := H.card_mul_index
  have positive : 0 < Nat.card (A ⧸ H) := Nat.card_pos
  have more : 1 < Nat.card H := H.one_lt_card_iff_ne_bot.mpr nontrivial
  calc
    _ = 1 * Nat.card (A ⧸ H) := (one_mul _).symm
    _ < Nat.card H * Nat.card (A ⧸ H) := Nat.mul_lt_mul_of_pos_right more positive
    _ = _ := card

omit [Finite A] in
/-- The ambient p-group condition survives the quotient. -/
theorem isPGroup_quotient (H : AddSubgroup A) (p : ℕ) (ambient : IsPGroup p (Multiplicative A)) :
    IsPGroup p (Multiplicative (A ⧸ H)) :=
  ambient.of_surjective (QuotientAddGroup.mk' H).toMultiplicative (QuotientAddGroup.mk'_surjective H)

/-- The inverse sweep lifts p-power returns along a quotient by
stable translations. Independent offsets act transitively on each
projected pair of legs. -/
theorem inverseSweep_returns_of_stable_quotient (p : ℕ) (ambient : IsPGroup p (Multiplicative A))
    (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ t, ∃ u, spectrum u = spectrum t + a)
    (sep₁ : first.SeparatesQuotient H) (sep₂ : second.SeparatesQuotient H) (sep₃ : third.SeparatesQuotient H)
    (returns : ∀ t, ∃ n : ℕ, (((first.quotientChart H sep₁).inverseSweepLegs
      (second.quotientChart H sep₂) (third.quotientChart H sep₃) (odd_quotient_card H odd))^[p ^ n]) t = t) :
    ∀ t, ∃ n : ℕ, ((first.inverseSweepLegs second third odd)^[p ^ n]) t = t := by
  let _ : MulAction (Multiplicative H × Multiplicative H) (I × I) := first.translationAction H stable
  let step := first.inverseSweepLegs second third odd
  let quotientStep := (first.quotientChart H sep₁).inverseSweepLegs
    (second.quotientChart H sep₂) (third.quotientChart H sep₃) (odd_quotient_card H odd)
  have sub : IsPGroup p (Multiplicative H) :=
    ambient.of_injective H.subtype.toMultiplicative Subtype.val_injective
  apply exists_power_return_of_fibre_translation p (isPGroup_prod sub sub) step quotientStep
    (quotientLegs spectrum H) (first.quotientLegs_semiconj_inverseSweep second third H sep₁ sep₂ sep₃ odd) _ _ returns
  · intro x y same
    let a : H := ⟨spectrum y.1 - spectrum x.1,
      (quotientPoint_eq_iff spectrum H y.1 x.1).mp (congrArg Prod.fst same).symm⟩
    let b : H := ⟨spectrum y.2 - spectrum x.2,
      (quotientPoint_eq_iff spectrum H y.2 x.2).mp (congrArg Prod.snd same).symm⟩
    let g : Multiplicative H × Multiplicative H := (Multiplicative.ofAdd a, Multiplicative.ofAdd b)
    have reads := first.translationAction_reads H stable g x
    refine ⟨g, Prod.ext (spectrum.injective ?_) (spectrum.injective ?_)⟩
    · rw [reads.1]
      change spectrum x.1 + (spectrum y.1 - spectrum x.1) = _
      abel
    · rw [reads.2]
      change spectrum x.2 + (spectrum y.2 - spectrum x.2) = _
      abel
  · intro g t
    have reads := first.translationAction_reads H stable g t
    have moved := first.inverseSweepLegs_retains_offsets second third odd H stable t (g • t)
      g.1.toAdd.val g.2.toAdd.val g.1.toAdd.property g.2.toAdd.property reads.1 reads.2
    have target := first.translationAction_reads H stable g (step t)
    exact Prod.ext (spectrum.injective (moved.1.trans target.1.symm))
      (spectrum.injective (moved.2.trans target.2.symm))

end SymPlGH.TwoSorted.SpectrumChart
