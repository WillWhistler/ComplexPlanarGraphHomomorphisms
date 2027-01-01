module

public import Mathlib

/-!
# Proportional finite rows and two by two minors

For two nonzero finite vectors over a field, all two by two minors
vanish exactly when the vectors are proportional by a nonzero scalar.
-/

@[expose] public section

namespace SymPlGH

variable {K ι : Type*} [Field K]

/-- `second` is a nonzero scalar multiple of `first`. -/
def NonzeroRowProportional (first second : ι → K) : Prop :=
  ∃ scalar : K, scalar ≠ 0 ∧
    ∀ i, second i = scalar * first i

/-- Of two proportional rows, one is nonzero exactly when the other is. -/
theorem NonzeroRowProportional.nonzero_iff
    (first second : ι → K)
    (hproportional : NonzeroRowProportional first second) :
    first ≠ 0 ↔ second ≠ 0 := by
  obtain ⟨scalar, hscalar, hpoint⟩ := hproportional
  constructor
  · intro hfirst hsecond
    apply hfirst
    funext i
    have hz := congrFun hsecond i
    rw [hpoint i] at hz
    exact (mul_eq_zero.mp hz).resolve_left hscalar
  · intro hsecond hfirst
    apply hsecond
    funext i
    simp [hpoint i, congrFun hfirst i]

/-- Proportional rows have vanishing two-by-two minors. -/
theorem all_minors_zero_of_nonzeroRowProportional
    (first second : ι → K)
    (hproportional : NonzeroRowProportional first second) :
    ∀ i j,
      first i * second j = first j * second i := by
  obtain ⟨scalar, _, hscalar⟩ := hproportional
  intro i j
  rw [hscalar i, hscalar j]
  ring

/-- Two nonzero rows are proportional exactly when all their two by two minors vanish. -/
theorem nonzeroRowProportional_iff_all_minors_zero
    (first second : ι → K)
    (hfirst : first ≠ 0)
    (hsecond : second ≠ 0) :
    NonzeroRowProportional first second ↔
      ∀ i j,
        first i * second j = first j * second i := by
  constructor
  · exact all_minors_zero_of_nonzeroRowProportional first second
  · intro hminor
    have hex : ∃ anchor : ι, first anchor ≠ 0 := by
      by_contra h
      push_neg at h
      exact hfirst (funext h)
    obtain ⟨anchor, hanchor⟩ := hex
    have hsecondAnchor : second anchor ≠ 0 := by
      intro hz
      apply hsecond
      funext i
      have h := hminor anchor i
      rw [hz, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hanchor
    refine ⟨second anchor / first anchor,
      div_ne_zero hsecondAnchor hanchor, ?_⟩
    intro i
    have h := hminor anchor i
    apply (mul_left_cancel₀ hanchor)
    calc
      first anchor * second i = first i * second anchor := h
      _ = first anchor *
          ((second anchor / first anchor) * first i) := by
            field_simp

end SymPlGH
