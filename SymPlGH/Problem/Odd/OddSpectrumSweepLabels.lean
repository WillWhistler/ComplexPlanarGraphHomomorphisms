module

public import SymPlGH.Problem.Odd.OddSpectrumChartMass

/-!
# The two labels of a spectrum-sweep state

The two legs determine the hub in the third chart. The input
and output labels both enumerate the states. Their difference
is read from the same ambient defect on the two label charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

theorem bijective_double_of_odd {A : Type*} [AddCommGroup A] [Finite A]
    (odd : Odd (Nat.card A)) : Function.Bijective (fun a : A => (2 : ℕ) • a) := by
  obtain ⟨m, size⟩ := odd
  have scale : (m + 1) * 2 = Nat.card A + 1 := by omega
  have left : Function.LeftInverse (fun a : A => (m + 1) • a) (fun a : A => (2 : ℕ) • a) := by
    intro a
    change (m + 1) • ((2 : ℕ) • a) = a
    rw [← mul_nsmul, Nat.mul_comm 2, scale, add_nsmul, card_nsmul_eq_zero', one_nsmul, zero_add]
  have right : Function.RightInverse (fun a : A => (m + 1) • a) (fun a : A => (2 : ℕ) • a) := by
    intro a
    change (2 : ℕ) • ((m + 1) • a) = a
    rw [← mul_nsmul, scale, add_nsmul, card_nsmul_eq_zero', one_nsmul, zero_add]
  exact ⟨left.injective, right.surjective⟩

/-- Doubling is an automorphism on a finite group of odd order. -/
def oddDouble {A : Type*} [AddCommGroup A] [Finite A] (odd : Odd (Nat.card A)) : A ≃+ A :=
  AddEquiv.ofBijective (nsmulAddMonoidHom 2) (bijective_double_of_odd odd)

/-- In a finite group of odd order, doubling and odd halving are inverse. -/
theorem double_oddDouble_symm {A : Type*} [AddCommGroup A] [Finite A] (odd : Odd (Nat.card A)) (a : A) :
    (2 : ℕ) • (oddDouble odd).symm a = a :=
  (oddDouble odd).apply_symm_apply a

namespace SpectrumChart

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A}
variable [Finite A]

/-- The hub of a pair of legs: the index whose spectrum value is half the sum of the leg values,
    halving being possible since the group has odd order. -/
def hubOfLegs (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (leg : I × I) : I :=
  third.representative ((oddDouble odd).symm (spectrum leg.1 + spectrum leg.2))

/-- Twice the chart read of the spectrum at the hub of two legs is the chart read of the sum of the
    spectra of the legs. -/
theorem double_read_hubOfLegs (third : SpectrumChart spectrum F)
    (odd : Odd (Nat.card A)) (leg : I × I) :
    (2 : ℕ) • third.read (spectrum (third.hubOfLegs odd leg)) =
      third.read (spectrum leg.1 + spectrum leg.2) := by
  rw [hubOfLegs, third.read_representative, ← map_nsmul, double_oddDouble_symm]

/-- The input labels of a sweep state in the first two charts, read from the leg values. -/
def inputLabels (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (leg : I × I) : C × D :=
  (first.read (-(spectrum leg.1 + spectrum leg.2)), second.read ((2 : ℕ) • spectrum leg.2))

/-- The output labels of a sweep state in the first two charts, read from the hub and the second
    leg. -/
def outputLabels (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (leg : I × I) : C × D :=
  let hub := spectrum (third.hubOfLegs odd leg)
  (first.read (-((2 : ℕ) • hub)), second.read ((4 : ℕ) • hub - (2 : ℕ) • spectrum leg.1))

variable [Finite I] [Finite C] [Finite D]

omit [Finite A] [Finite I] [Finite C] in
theorem inputLabels_injective (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (oddD : Odd (Nat.card D)) : Function.Injective (first.inputLabels second) := by
  intro a b same
  have last := congrArg Prod.snd same
  change second.read ((2 : ℕ) • spectrum a.2) = second.read ((2 : ℕ) • spectrum b.2) at last
  rw [map_nsmul, map_nsmul] at last
  have eq₂ : a.2 = b.2 := second.read_injective ((oddDouble oddD).injective last)
  have front := congrArg Prod.fst same
  change first.read (-(spectrum a.1 + spectrum a.2)) =
    first.read (-(spectrum b.1 + spectrum b.2)) at front
  rw [eq₂, map_neg, map_neg, map_add, map_add] at front
  exact Prod.ext (first.read_injective (add_right_cancel (neg_injective front))) eq₂

omit [Finite I] in
theorem outputLabels_injective (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (oddC : Odd (Nat.card C))
    (oddD : Odd (Nat.card D)) :
    Function.Injective (first.outputLabels second third odd) := by
  intro a b same
  let h₁ := spectrum (third.hubOfLegs odd a)
  have front := congrArg Prod.fst same
  change first.read (-((2 : ℕ) • h₁)) =
    first.read (-((2 : ℕ) • spectrum (third.hubOfLegs odd b))) at front
  rw [map_neg, map_neg, map_nsmul, map_nsmul] at front
  have sameHub : third.hubOfLegs odd a = third.hubOfLegs odd b :=
    first.read_injective ((oddDouble oddC).injective (neg_injective front))
  have last := congrArg Prod.snd same
  change second.read ((4 : ℕ) • spectrum (third.hubOfLegs odd a) - (2 : ℕ) • spectrum a.1) =
    second.read ((4 : ℕ) • spectrum (third.hubOfLegs odd b) - (2 : ℕ) • spectrum b.1) at last
  simp only [sameHub, map_sub, map_nsmul] at last
  have eq₁ : a.1 = b.1 :=
    second.read_injective ((oddDouble oddD).injective (sub_right_inj.mp last))
  have mid := (third.double_read_hubOfLegs odd a).symm.trans
    ((congrArg (fun t => (2 : ℕ) • third.read (spectrum t)) sameHub).trans
      (third.double_read_hubOfLegs odd b))
  rw [eq₁, map_add, map_add] at mid
  exact Prod.ext eq₁ (third.read_injective (add_left_cancel mid))

/-- The input labels enumerate the pairs of chart coordinates. -/
def inputLabelEquiv (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (oddD : Odd (Nat.card D)) : I × I ≃ C × D :=
  Equiv.ofBijective (first.inputLabels second)
    ⟨first.inputLabels_injective second oddD,
      (Finite.injective_iff_surjective_of_equiv (first.coords.prodCongr second.coords)).mp
        (first.inputLabels_injective second oddD)⟩

/-- The output labels enumerate the same pairs of chart coordinates. -/
def outputLabelEquiv (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (oddC : Odd (Nat.card C))
    (oddD : Odd (Nat.card D)) : I × I ≃ C × D :=
  Equiv.ofBijective (first.outputLabels second third odd)
    ⟨first.outputLabels_injective second third odd oddC oddD,
      (Finite.injective_iff_surjective_of_equiv (first.coords.prodCongr second.coords)).mp
        (first.outputLabels_injective second third odd oddC oddD)⟩

/-- The permutation induced by matching an output label to its input state. -/
def sweep (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (oddC : Odd (Nat.card C))
    (oddD : Odd (Nat.card D)) : Equiv.Perm (I × I) :=
  (first.outputLabelEquiv second third odd oddC oddD).trans (first.inputLabelEquiv second oddD).symm

/-- The sweep defect of a pair of legs: twice the hub value minus the sum of the leg values. -/
def sweepDefect (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (leg : I × I) : A :=
  (2 : ℕ) • spectrum (third.hubOfLegs odd leg) - (spectrum leg.1 + spectrum leg.2)

omit [Finite I] in
/-- The third chart reads zero on the sweep defect. -/
theorem read_sweepDefect_eq_zero (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A))
    (leg : I × I) : third.read (third.sweepDefect odd leg) = 0 := by
  rw [sweepDefect, map_sub, map_nsmul, double_read_hubOfLegs, sub_self]

omit [Finite I] [Finite C] [Finite D] in
/-- Along a sweep leg, the output labels minus the input labels are minus the first read and twice
    the second read of the sweep defect. -/
theorem labels_change_by_defect (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (leg : I × I) :
    first.outputLabels second third odd leg - first.inputLabels second leg =
      (-first.read (third.sweepDefect odd leg), (2 : ℕ) • second.read (third.sweepDefect odd leg)) := by
  apply Prod.ext <;>
    simp only [outputLabels, inputLabels, sweepDefect, Prod.fst_sub, Prod.snd_sub,
      map_sub, map_add, map_neg, map_nsmul] <;> abel

/-- The fixed states are exactly the genuine ambient midpoints. -/
theorem sweep_fixed_iff_midpoint (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (odd : Odd (Nat.card A)) (oddC : Odd (Nat.card C))
    (oddD : Odd (Nat.card D)) (leg : I × I)
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0) :
    first.sweep second third odd oddC oddD leg = leg ↔
      (2 : ℕ) • spectrum (third.hubOfLegs odd leg) = spectrum leg.1 + spectrum leg.2 := by
  let inp := first.inputLabelEquiv second oddD
  let out := first.outputLabelEquiv second third odd oddC oddD
  have fixed : first.sweep second third odd oddC oddD leg = leg ↔ out leg = inp leg := by
    change inp.symm (out leg) = leg ↔ out leg = inp leg
    rw [Equiv.symm_apply_eq]
  rw [fixed, ← sub_eq_zero]
  change first.outputLabels second third odd leg - first.inputLabels second leg = 0 ↔ _
  rw [labels_change_by_defect]
  change (-first.read (third.sweepDefect odd leg), (2 : ℕ) • second.read (third.sweepDefect odd leg)) =
      (0, 0) ↔ _
  refine ⟨fun eq => sub_eq_zero.mp (intersection _ ?_ ?_ (third.read_sweepDefect_eq_zero odd leg)), ?_⟩
  · exact neg_eq_zero.mp (congrArg Prod.fst eq)
  · apply (oddDouble oddD).injective
    change (2 : ℕ) • second.read (third.sweepDefect odd leg) = (2 : ℕ) • (0 : D)
    rw [nsmul_zero]
    exact congrArg Prod.snd eq
  · intro midpoint
    have zero : third.sweepDefect odd leg = 0 := sub_eq_zero.mpr midpoint
    rw [zero, map_zero, map_zero, neg_zero, nsmul_zero]

end SpectrumChart
end SymPlGH.TwoSorted
