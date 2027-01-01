module

public import SymPlGH.Problem.Odd.OddSpectrumQuotientChart
public import SymPlGH.Problem.Odd.OddSpectrumSweepGeometry

/-!
# Support closure and the sweep on a quotient spectrum

The two translated corners and their kernel defect project to a
completion in the new chart. Representatives and halving commute
with the ambient projection, which preserves all three reflections
of the inverse sweep.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A}

/-- A chart parallelogram in the image is completed by projecting
one of the original defects. -/
theorem quotientChart_closesWith (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F) (H : AddSubgroup A)
    (sep₁ : first.SeparatesQuotient H) (sep₂ : second.SeparatesQuotient H) (sep₃ : third.SeparatesQuotient H)
    (closed : first.ClosesWith second third) :
    (first.quotientChart H sep₁).ClosesWith (second.quotientChart H sep₂) (third.quotientChart H sep₃) := by
  intro a b
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (H.map first.read) a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (H.map second.read) b
  obtain ⟨defect, kernel, complete⟩ := closed x y
  refine ⟨QuotientAddGroup.mk' H defect, ?_, ?_⟩
  · change third.quotientRead H (QuotientAddGroup.mk' H defect) = 0
    rw [quotientRead_mk, kernel, map_zero]
  · intro t
    obtain ⟨s, rfl⟩ := quotientPoint_surjective spectrum H t
    obtain ⟨u, read⟩ := complete s
    refine ⟨quotientPoint spectrum H u, ?_⟩
    rw [← quotientPoint_translate first H sep₁, ← quotientPoint_translate second H sep₂]
    simpa only [quotientSpectrum_point, map_add, map_sub] using congrArg (QuotientAddGroup.mk' H) read

/-- Project the two sweep legs independently. -/
def quotientLegs (spectrum : I ↪ A) (H : AddSubgroup A) (legs : I × I) :
    QuotientPoints spectrum H × QuotientPoints spectrum H :=
  (quotientPoint spectrum H legs.1, quotientPoint spectrum H legs.2)

/-- Every quotient of a group of odd order has odd order. -/
theorem odd_quotient_card (H : AddSubgroup A) (odd : Odd (Nat.card A)) : Odd (Nat.card (A ⧸ H)) :=
  odd.of_dvd_nat (AddSubgroup.card_dvd_of_surjective (QuotientAddGroup.mk'_surjective H))

variable [Finite A]

private theorem map_half {B : Type*} [AddCommGroup B] [Finite B]
    (f : A →+ B) (odd : Odd (Nat.card A)) (oddB : Odd (Nat.card B)) (a : A) :
    f ((oddDouble odd).symm a) = (oddDouble oddB).symm (f a) := by
  apply (oddDouble oddB).injective
  rw [AddEquiv.apply_symm_apply]
  change (2 : ℕ) • f ((oddDouble odd).symm a) = _
  rw [← map_nsmul, double_oddDouble_symm]

private theorem quotientPoint_hubOfLegs (chart : SpectrumChart spectrum C) (H : AddSubgroup A)
    (separates : chart.SeparatesQuotient H) (odd : Odd (Nat.card A)) (legs : I × I) :
    quotientPoint spectrum H (chart.hubOfLegs odd legs) =
      (chart.quotientChart H separates).hubOfLegs (odd_quotient_card H odd) (quotientLegs spectrum H legs) := by
  unfold hubOfLegs
  rw [quotientPoint_representative chart H separates,
    map_half (QuotientAddGroup.mk' H) odd (odd_quotient_card H odd), map_add]
  rfl

/-- The projected positions semiconjugate the actual inverse sweep
with the inverse sweep of the quotient charts. -/
theorem quotientLegs_semiconj_inverseSweep (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (third : SpectrumChart spectrum F) (H : AddSubgroup A)
    (sep₁ : first.SeparatesQuotient H) (sep₂ : second.SeparatesQuotient H) (sep₃ : third.SeparatesQuotient H)
    (odd : Odd (Nat.card A)) :
    Function.Semiconj (quotientLegs spectrum H) (first.inverseSweepLegs second third odd)
      ((first.quotientChart H sep₁).inverseSweepLegs (second.quotientChart H sep₂)
        (third.quotientChart H sep₃) (odd_quotient_card H odd)) := by
  intro t
  let q := QuotientAddGroup.mk' H
  let t' := quotientLegs spectrum H t
  let mid := first.hubOfLegs odd t
  let mid' := (first.quotientChart H sep₁).hubOfLegs (odd_quotient_card H odd) t'
  let left := second.representative ((2 : ℕ) • spectrum mid - spectrum t.2)
  let left' := (second.quotientChart H sep₂).representative
    ((2 : ℕ) • quotientSpectrum spectrum H mid' - quotientSpectrum spectrum H t'.2)
  have midRead : q (spectrum mid) = quotientSpectrum spectrum H mid' :=
    congrArg (quotientSpectrum spectrum H) (quotientPoint_hubOfLegs first H sep₁ odd t)
  have leftRead : quotientPoint spectrum H left = left' := by
    unfold left left'
    rw [quotientPoint_representative second H sep₂]
    change (second.quotientChart H sep₂).representative (q (2 • spectrum mid - spectrum t.2)) = _
    rw [map_sub, map_nsmul, midRead]
    rfl
  change (quotientPoint spectrum H left,
      quotientPoint spectrum H (third.representative ((2 : ℕ) • spectrum mid - spectrum left))) =
    (left', (third.quotientChart H sep₃).representative
      ((2 : ℕ) • quotientSpectrum spectrum H mid' - quotientSpectrum spectrum H left'))
  apply Prod.ext leftRead
  change quotientPoint spectrum H (third.representative ((2 : ℕ) • spectrum mid - spectrum left)) = _
  rw [quotientPoint_representative third H sep₃]
  change (third.quotientChart H sep₃).representative (q (2 • spectrum mid - spectrum left)) = _
  rw [map_sub, map_nsmul, midRead, ← leftRead]
  rfl

end SymPlGH.TwoSorted.SpectrumChart
