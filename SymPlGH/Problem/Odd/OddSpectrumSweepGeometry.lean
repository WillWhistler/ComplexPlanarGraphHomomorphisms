module

public import SymPlGH.Problem.Odd.OddSpectrumSweepLabels

/-!
# The inverse sweep in chart coordinates

The inverse sweep chooses a midpoint in the first chart and
reflects successively in the second and third charts. If a
subgroup translates the spectrum into itself, the two legs
keep their respective offsets throughout these reflections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A} [Finite A]

/-- The inverse sweep on a pair of legs, computed in the coordinates of the three spectrum charts. -/
def inverseSweepLegs (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (leg : I × I) : I × I :=
  let middle := spectrum (first.hubOfLegs odd leg)
  let left := second.representative ((2 : ℕ) • middle - spectrum leg.2)
  let right := third.representative ((2 : ℕ) • middle - spectrum left)
  (left, right)

/-- The output labels of the inverse sweep legs are the input labels. -/
theorem outputLabels_inverseSweepLegs [Finite F] (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (oddF : Odd (Nat.card F)) (leg : I × I) :
    first.outputLabels second third odd (first.inverseSweepLegs second third odd leg) =
      first.inputLabels second leg := by
  let middle := first.hubOfLegs odd leg
  let left := second.representative ((2 : ℕ) • spectrum middle - spectrum leg.2)
  let right := third.representative ((2 : ℕ) • spectrum middle - spectrum left)
  have rightRead : third.read (spectrum right) =
      third.read ((2 : ℕ) • spectrum middle - spectrum left) := third.read_representative _
  have hub : third.hubOfLegs odd (left, right) = middle := by
    apply third.read_injective
    apply (oddDouble oddF).injective
    change (2 : ℕ) • third.read (spectrum (third.hubOfLegs odd (left, right))) =
      (2 : ℕ) • third.read (spectrum middle)
    rw [third.double_read_hubOfLegs odd (left, right)]
    change third.read (spectrum left + spectrum right) = _
    rw [map_add, rightRead, map_sub, map_nsmul]
    abel
  apply Prod.ext
  · change first.read (-((2 : ℕ) • spectrum (third.hubOfLegs odd (left, right)))) =
      first.read (-(spectrum leg.1 + spectrum leg.2))
    rw [hub, map_neg, map_neg, map_nsmul]
    exact congrArg Neg.neg (first.double_read_hubOfLegs odd leg)
  · change second.read ((4 : ℕ) • spectrum (third.hubOfLegs odd (left, right)) -
      (2 : ℕ) • spectrum left) = second.read ((2 : ℕ) • spectrum leg.2)
    have leftRead : second.read (spectrum left) =
        second.read ((2 : ℕ) • spectrum middle - spectrum leg.2) := second.read_representative _
    simp only [hub, map_sub, map_nsmul, leftRead]
    abel

/-- The explicit reflections implement the inverse of the label
permutation used by the weighted transfer. -/
theorem sweep_symm_eq_inverseSweepLegs [Finite I] [Finite C] [Finite D] [Finite F]
    (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (oddC : Odd (Nat.card C))
    (oddD : Odd (Nat.card D)) (oddF : Odd (Nat.card F)) (leg : I × I) :
    (first.sweep second third odd oddC oddD).symm leg =
      first.inverseSweepLegs second third odd leg := by
  let inp := first.inputLabelEquiv second oddD
  let out := first.outputLabelEquiv second third odd oddC oddD
  apply out.injective
  change out (out.symm (inp leg)) = out (first.inverseSweepLegs second third odd leg)
  rw [Equiv.apply_symm_apply]
  exact (first.outputLabels_inverseSweepLegs second third odd oddF leg).symm

private theorem half_mem_of_mem (odd : Odd (Nat.card A)) (H : AddSubgroup A) {n : A}
    (live : n ∈ H) : (oddDouble odd).symm n ∈ H := by
  obtain ⟨m, size⟩ := show Odd (Nat.card A) from odd
  have half : (oddDouble odd).symm n = (m + 1) • n := by
    apply (oddDouble odd).injective
    rw [AddEquiv.apply_symm_apply]
    change n = (2 : ℕ) • ((m + 1) • n)
    rw [← mul_nsmul, show (m + 1) * 2 = Nat.card A + 1 by omega,
      add_nsmul, card_nsmul_eq_zero', one_nsmul, zero_add]
  rw [half]
  exact H.nsmul_mem live _

omit [Finite A] in
/-- The spectrum of a translated representative is the translated spectrum. -/
theorem representative_add_of_stable (chart : SpectrumChart spectrum C) (a offset : A)
    (stable : ∀ i, ∃ j, spectrum j = spectrum i + offset) :
    spectrum (chart.representative (a + offset)) = spectrum (chart.representative a) + offset := by
  obtain ⟨j, move⟩ := stable (chart.representative a)
  have read : chart.read (spectrum j) = chart.read (a + offset) := by
    rw [move, map_add, chart.read_representative, map_add]
  rw [chart.read_injective ((chart.read_representative _).trans read.symm), move]

/-- Under a subgroup translating the spectrum, each leg of the
inverse sweep retains its own translation offset. -/
theorem inverseSweepLegs_retains_offsets (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (H : AddSubgroup A)
    (stable : ∀ a ∈ H, ∀ i, ∃ j, spectrum j = spectrum i + a)
    (leg other : I × I) (a b : A) (ha : a ∈ H) (hb : b ∈ H)
    (left : spectrum other.1 = spectrum leg.1 + a)
    (right : spectrum other.2 = spectrum leg.2 + b) :
    spectrum (first.inverseSweepLegs second third odd other).1 =
      spectrum (first.inverseSweepLegs second third odd leg).1 + a ∧
    spectrum (first.inverseSweepLegs second third odd other).2 =
      spectrum (first.inverseSweepLegs second third odd leg).2 + b := by
  let half := (oddDouble odd).symm
  have shift : half (spectrum other.1 + spectrum other.2) =
      half (spectrum leg.1 + spectrum leg.2) + half (a + b) := by
    rw [left, right, show spectrum leg.1 + a + (spectrum leg.2 + b) =
      (spectrum leg.1 + spectrum leg.2) + (a + b) by abel, map_add]
  have hubs : spectrum (first.hubOfLegs odd other) =
      spectrum (first.hubOfLegs odd leg) + half (a + b) := by
    change spectrum (first.representative (half (spectrum other.1 + spectrum other.2))) = _
    rw [shift, first.representative_add_of_stable _ _ (stable _ (half_mem_of_mem odd H (H.add_mem ha hb)))]
    rfl
  have firstArg : (2 : ℕ) • spectrum (first.hubOfLegs odd other) - spectrum other.2 =
      ((2 : ℕ) • spectrum (first.hubOfLegs odd leg) - spectrum leg.2) + a := by
    rw [hubs, right, nsmul_add, show (2 : ℕ) • half (a + b) = a + b from double_oddDouble_symm odd _]
    abel
  have firstLeg : spectrum (first.inverseSweepLegs second third odd other).1 =
      spectrum (first.inverseSweepLegs second third odd leg).1 + a := by
    change spectrum (second.representative ((2 : ℕ) • spectrum (first.hubOfLegs odd other) -
      spectrum other.2)) = _
    rw [firstArg, second.representative_add_of_stable _ _ (stable a ha)]
    rfl
  have secondArg : (2 : ℕ) • spectrum (first.hubOfLegs odd other) -
      spectrum (first.inverseSweepLegs second third odd other).1 =
      ((2 : ℕ) • spectrum (first.hubOfLegs odd leg) -
        spectrum (first.inverseSweepLegs second third odd leg).1) + b := by
    rw [hubs, firstLeg, nsmul_add,
      show (2 : ℕ) • half (a + b) = a + b from double_oddDouble_symm odd _]
    abel
  refine ⟨firstLeg, ?_⟩
  change spectrum (third.representative ((2 : ℕ) • spectrum (first.hubOfLegs odd other) -
    spectrum (first.inverseSweepLegs second third odd other).1)) = _
  rw [secondArg, third.representative_add_of_stable _ _ (stable b hb)]
  rfl

end SymPlGH.TwoSorted.SpectrumChart
