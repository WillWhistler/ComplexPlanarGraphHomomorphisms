module

public import SymPlGH.Problem.Odd.OddSpectrumSweepLabels
public import SymPlGH.Problem.Odd.OddSpectrumMixedExpansion

/-!
# Fourier expansion of the cube transfer

The third side of the cube supplies an orthogonality sum. For each
pair of leg characters it keeps precisely the hub chosen in the
third chart. The first two sides read the two remaining labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}

/-- The normalized Fourier table of the cube. -/
def spectrumAverage (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ) (u : A) : ℂ :=
  spectrumSum spectrum phase u / (Fintype.card I : ℂ)

/-- A pair of side characters evaluated at a cube position. -/
def pairCharacterValue {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (χ : AddChar B ℂ × AddChar C ℂ) (v : B × C) : ℂ := χ.1 v.1 * χ.2 v.2

/-- The local three-column transfer, in the order of its two
physical positions. -/
def cubeKernel (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ)
    (side₁ side₂ side₃ : AddSubgroup A) : Matrix (side₁ × side₂) (side₁ × side₂) ℂ :=
  fun x y => ∑ c : side₃, spectrumAverage spectrum (fun i => phase i ^ 2)
      (2 • (2 • x.2.val - x.1.val - c.val)) *
    conj (spectrumAverage spectrum phase (2 • x.2.val - c.val - y.1.val)) *
    conj (spectrumAverage spectrum phase (2 • y.2.val - c.val - y.1.val))

namespace SpectrumChart

variable {F : Type*} [AddCommGroup F]

/-- The weight of the state with two legs and their chart hub. -/
def cubeSweepWeight (third : SpectrumChart spectrum F) (odd : Odd (Nat.card (AddChar A ℂ)))
    (phase : I → ℂ) (legs : I × I) : ℂ :=
  phase (third.hubOfLegs odd legs) ^ 2 * conj (phase legs.1) * conj (phase legs.2)

/-- An odd ambient group gives an odd chart because its readout is
surjective. -/
theorem odd_card {B J : Type*} [AddCommGroup B] {points : J ↪ B}
    (chart : SpectrumChart points F) (odd : Odd (Nat.card B)) : Odd (Nat.card F) :=
  odd.of_dvd_nat (AddSubgroup.card_dvd_of_surjective (f := chart.read) (fun a =>
    ⟨points (chart.coords.symm a), by rw [chart.agrees, Equiv.apply_symm_apply]⟩))

end SpectrumChart

private theorem character_factors (χ₁ χ₂ χ₃ : AddChar A ℂ) (a b d e c : A) :
    χ₁ (2 • (2 • b - a - c)) * conj (χ₂ (2 • b - c - d)) * conj (χ₃ (2 • e - c - d)) =
      (-(2 • χ₁)) a * ((4 • χ₁) - (2 • χ₂)) b *
        conj ((-(χ₂ + χ₃)) d) * conj ((2 • χ₃) e) * (χ₂ + χ₃ - (2 • χ₁)) c := by
  simp only [AddChar.map_nsmul_eq_pow, AddChar.nsmul_apply, sub_eq_add_neg, AddChar.add_apply,
    AddChar.neg_apply, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    map_mul, map_pow, starRingEnd_self_apply]
  ring

omit [Fintype A] in
private theorem spectrumSum_three_factors (phase : I → ℂ) (u v w : A) :
    spectrumSum spectrum (fun i => phase i ^ 2) u * conj (spectrumSum spectrum phase v) *
        conj (spectrumSum spectrum phase w) =
      ∑ h : I, ∑ j : I, ∑ k : I, (phase h ^ 2 * conj (phase j) * conj (phase k)) *
        (spectrum h u * conj (spectrum j v) * conj (spectrum k w)) := by
  simp only [spectrumSum, map_sum]
  let a (h : I) := phase h ^ 2 * spectrum h u
  let b (j : I) := conj (phase j * spectrum j v)
  let c (k : I) := conj (phase k * spectrum k w)
  change (∑ h, a h) * (∑ j, b j) * (∑ k, c k) = _
  rw [Finset.sum_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [show a h * (∑ j, b j) = ∑ j, a h * b j from Finset.mul_sum _ _ _, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [a, b, c, map_mul]
  ring

namespace SpectrumChart

/-- Summing over the common internal colour gives a rank-one
summand for each pair of legs, with the output character on the
first physical index and the input character on the second. -/
theorem cubeKernel_eq_sum_labels (side₁ side₂ side₃ : AddSubgroup A)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ) (x y : side₁ × side₂) :
    cubeKernel spectrum phase side₁ side₂ side₃ x y =
      (Fintype.card (I × I) : ℂ)⁻¹ * ∑ legs : I × I,
        third.cubeSweepWeight odd phase legs *
        (pairCharacterValue (first.outputLabels second third odd legs) x *
          conj (pairCharacterValue (first.inputLabels second legs) y)) := by
  let e (h j k : I) : ℂ := phase h ^ 2 * conj (phase j) * conj (phase k)
  let χ (h j k : I) : AddChar A ℂ := spectrum j + spectrum k - 2 • spectrum h
  let labels (h j k : I) : ℂ :=
    pairCharacterValue (first.read (-(2 • spectrum h)), second.read (4 • spectrum h - 2 • spectrum j)) x *
    conj (pairCharacterValue (first.inputLabels second (j, k)) y)
  let parts (c : side₃) : ℂ :=
    spectrumSum spectrum (fun i => phase i ^ 2) (2 • (2 • x.2.val - x.1.val - c.val)) *
      conj (spectrumSum spectrum phase (2 • x.2.val - c.val - y.1.val)) *
      conj (spectrumSum spectrum phase (2 • y.2.val - c.val - y.1.val))
  have expansion (c : side₃) : parts c = ∑ h : I, ∑ j : I, ∑ k : I,
      (e h j k * labels h j k) * third.read (χ h j k) c := by
    unfold parts
    rw [spectrumSum_three_factors]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [e, χ, labels, inputLabels, pairCharacterValue,
      restrict₁, restrict₂, restrict₃, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
      character_factors, map_mul]
    ring
  have hub (h j k : I) : third.read (χ h j k) = 0 ↔ h = third.hubOfLegs odd (j, k) := by
    let mid := third.hubOfLegs odd (j, k)
    have summed : third.read (spectrum j + spectrum k) = (2 : ℕ) • third.read (spectrum mid) :=
      (third.double_read_hubOfLegs odd (j, k)).symm
    let double := oddDouble (third.odd_card odd)
    rw [show χ h j k = spectrum j + spectrum k - 2 • spectrum h from rfl,
      map_sub, sub_eq_zero, summed, map_nsmul]
    change double (third.read (spectrum mid)) = double (third.read (spectrum h)) ↔ h = mid
    rw [double.injective.eq_iff, third.read_injective.eq_iff]
    exact eq_comm
  have card : Fintype.card side₃ = Fintype.card I :=
    AddChar.card_eq.symm.trans (Fintype.card_congr third.coords).symm
  have collapse (j k : I) :
      (∑ h : I, (e h j k * labels h j k) * ∑ c : side₃, third.read (χ h j k) c) =
        (Fintype.card I : ℂ) *
          (e (third.hubOfLegs odd (j, k)) j k * labels (third.hubOfLegs odd (j, k)) j k) := by
    simp only [AddChar.sum_eq_ite, hub, card, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have total : (∑ c : side₃, parts c) =
      (Fintype.card I : ℂ) * ∑ legs : I × I,
        third.cubeSweepWeight odd phase legs *
        (pairCharacterValue (first.outputLabels second third odd legs) x *
          conj (pairCharacterValue (first.inputLabels second legs) y)) := by
    calc
      _ = ∑ j : I, ∑ k : I, ∑ h : I,
          (e h j k * labels h j k) * ∑ c : side₃, third.read (χ h j k) c := by
        simp only [expansion]
        rw [Finset.sum_comm]
        have reorder (h : I) :
            (∑ c : side₃, ∑ j : I, ∑ k : I, (e h j k * labels h j k) * third.read (χ h j k) c) =
              ∑ j : I, ∑ k : I, (e h j k * labels h j k) * ∑ c : side₃, third.read (χ h j k) c := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        simp only [reorder]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        have read := collapse j k
        simp only [Finset.mul_sum] at read
        exact read
  have count : (Fintype.card I : ℂ) ≠ 0 := by
    let _ : Nonempty I := ⟨third.coords.symm 0⟩
    exact_mod_cast Fintype.card_ne_zero (α := I)
  have normalized (c : side₃) : spectrumAverage spectrum (fun i => phase i ^ 2)
      (2 • (2 • x.2.val - x.1.val - c.val)) *
      conj (spectrumAverage spectrum phase (2 • x.2.val - c.val - y.1.val)) *
      conj (spectrumAverage spectrum phase (2 • y.2.val - c.val - y.1.val)) =
      parts c / (Fintype.card I : ℂ) ^ 3 := by
    simp only [spectrumAverage, map_div₀, map_natCast, parts, div_mul_div_comm]
    rw [pow_succ, pow_two]
  rw [cubeKernel]
  simp only [normalized, ← Finset.sum_div, total, Fintype.card_prod, Nat.cast_mul]
  field_simp [count]

end SpectrumChart
end SymPlGH.TwoSorted
