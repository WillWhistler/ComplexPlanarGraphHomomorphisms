module

public import Mathlib

/-!
# Fibre mass of a factored spectrum measure

One nonzero defect column contains a contribution at every chart
coordinate. Since the contributions are indexed by the same finite
spectrum, they cover that column bijectively. A saturated total mass
forces this to happen in every member of the family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {I K T : Type*} [Fintype I] [Fintype K]

/-- Sum the phase weights of all points with the indicated image. -/
def spectrumFibreSum (location : I → I × K) (weight : I → ℂ) (p : I × K) : ℂ :=
  ∑ t, if location t = p then weight t else 0

/-- The fibre mass of a factored spectrum measure: the sum over fibres of the squared norm of the
    fibre sums of the weight. -/
def spectrumFibreMass (location : I → I × K) (weight : I → ℂ) : ℝ :=
  ∑ p, ‖spectrumFibreSum location weight p‖ ^ 2

omit [Fintype K] in
private theorem preimage_of_spectrumFibreSum_ne_zero
    (location : I → I × K) (weight : I → ℂ) (p : I × K)
    (live : spectrumFibreSum location weight p ≠ 0) : ∃ t, location t = p := by
  by_contra absent
  apply live
  exact Finset.sum_eq_zero (fun t _ => ite_eq_right (fun h => absent ⟨t, h⟩))

omit [Fintype K] in
private theorem exists_fibreEquiv_of_nonzero_defect
    (location : I → I × K) (weight θ : I → ℂ) (defects : K → ℂ)
    (unit : ∀ t, θ t ≠ 0)
    (factor : ∀ p, spectrumFibreSum location weight p = θ p.1 * defects p.2)
    (a : K) (live : defects a ≠ 0) :
    ∃ e : I ≃ I, ∀ t, location t = (e t, a) := by
  have preimage (i : I) : ∃ t, location t = (i, a) := by
    apply preimage_of_spectrumFibreSum_ne_zero location weight
    rw [factor]
    exact mul_ne_zero (unit i) live
  choose atColumn reads using preimage
  have inj : Function.Injective atColumn := by
    intro i j h
    have q := congrArg location h
    rw [reads, reads] at q
    exact congrArg Prod.fst q
  let e := Equiv.ofBijective atColumn ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨e.symm, fun t => ?_⟩
  have read := reads (e.symm t)
  change location (e (e.symm t)) = _ at read
  rwa [Equiv.apply_symm_apply] at read

omit [Fintype K] in
private theorem spectrumFibreSum_eq_of_defect
    (location : I → I × K) (weight : I → ℂ) (e : I ≃ I) (a : K)
    (shape : ∀ t, location t = (e t, a)) (p : I × K) :
    spectrumFibreSum location weight p = if a = p.2 then weight (e.symm p.1) else 0 := by
  rcases p with ⟨i, c⟩
  by_cases same : a = c
  · subst c
    simp only [ite_true]
    unfold spectrumFibreSum
    rw [Finset.sum_eq_single (e.symm i)]
    · simp [shape, Equiv.apply_symm_apply]
    · intro t _ ne
      have different : e t ≠ i := fun h =>
        ne (e.injective (h.trans (e.apply_symm_apply i).symm))
      simp [shape, different]
    · simp
  · rw [ite_eq_right same]
    exact Finset.sum_eq_zero (fun t _ => by simp [shape, same])

private theorem spectrumFibreMass_eq_card_of_defect
    (location : I → I × K) (weight : I → ℂ) (unit : ∀ t, ‖weight t‖ = 1)
    (e : I ≃ I) (a : K) (shape : ∀ t, location t = (e t, a)) :
    spectrumFibreMass location weight = Fintype.card I := by
  unfold spectrumFibreMass
  rw [Fintype.sum_prod_type]
  have each (i : I) :
      (∑ c : K, ‖spectrumFibreSum location weight (i, c)‖ ^ 2) = 1 := by
    simp only [spectrumFibreSum_eq_of_defect location weight e a shape]
    rw [Finset.sum_eq_single a]
    · simp [unit]
    · intro c _ ne
      simp [Ne.symm ne]
    · simp
  simp [each]

/-- If the total mass reaches the full chart cardinality at every
parameter on average, each measure has one defect and the phase at
each location is read from the corresponding point in that column. -/
theorem exists_defects_of_factored_fibreMass [Fintype T] [Nonempty I]
    (location : T → I → I × K) (weight : T → I → ℂ) (θ : I → ℂ) (defects : T → K → ℂ)
    (nonzero : ∀ i, θ i ≠ 0) (unit : ∀ t i, ‖weight t i‖ = 1)
    (factor : ∀ t p, spectrumFibreSum (location t) (weight t) p = θ p.1 * defects t p.2)
    (mass : ∑ t, spectrumFibreMass (location t) (weight t) =
      (Fintype.card T : ℝ) * (Fintype.card I : ℝ)) :
    ∀ t, ∃ a : K, ∃ e : I ≃ I,
      (∀ i, location t i = (e i, a)) ∧ (∀ i, weight t i = θ (e i) * defects t a) := by
  have zeroMass (t : T) (absent : ¬ ∃ a, defects t a ≠ 0) :
      spectrumFibreMass (location t) (weight t) = 0 := by
    have dead (a : K) : defects t a = 0 := not_not.mp (fun h => absent ⟨a, h⟩)
    simp [spectrumFibreMass, factor, dead]
  have bound (t : T) : spectrumFibreMass (location t) (weight t) ≤ Fintype.card I := by
    by_cases h : ∃ a, defects t a ≠ 0
    · obtain ⟨a, ha⟩ := h
      obtain ⟨e, shape⟩ := exists_fibreEquiv_of_nonzero_defect (location t) (weight t) θ
        (defects t) nonzero (factor t) a ha
      exact (spectrumFibreMass_eq_card_of_defect (location t) (weight t) (unit t) e a shape).le
    · rw [zeroMass t h]
      positivity
  have total : (∑ t, spectrumFibreMass (location t) (weight t)) = ∑ _ : T, (Fintype.card I : ℝ) := by
    rw [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have all := (Finset.sum_eq_sum_iff_of_le (fun t _ => bound t)).mp total
  intro t
  have live : ∃ a, defects t a ≠ 0 := by
    by_contra h
    have eq := (zeroMass t h).symm.trans (all t (Finset.mem_univ t))
    have pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    exact pos.ne' eq.symm
  obtain ⟨a, ha⟩ := live
  obtain ⟨e, shape⟩ := exists_fibreEquiv_of_nonzero_defect (location t) (weight t) θ
    (defects t) nonzero (factor t) a ha
  refine ⟨a, e, shape, ?_⟩
  intro i
  have read := spectrumFibreSum_eq_of_defect (location t) (weight t) e a shape (e i, a)
  rw [factor t] at read
  simpa using read.symm

end SymPlGH.TwoSorted
