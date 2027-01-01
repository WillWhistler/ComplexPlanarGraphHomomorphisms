module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments

/-!
# Two-shore gauge invariance of proportional classes

The root-of-unity side factors are nonzero.
Consequently moving them between the rectangular quotient and its
amplitudes cannot create or merge proportional-row or proportional-
column classes. Zero rows are included in the relation.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

variable {K : Type*} [Field K]
variable {leftClasses rightClasses : ℕ}

/-- Nonzero-scalar proportionality of rows, including zero rows. -/
def RectRowProportional
    (core : Fin leftClasses → Fin rightClasses → K)
    (i i' : Fin leftClasses) : Prop :=
  ∃ scalar : K, scalar ≠ 0 ∧
    ∀ j, core i j = scalar * core i' j

/-- Column proportionality is row proportionality of the transpose. -/
def RectColumnProportional
    (core : Fin leftClasses → Fin rightClasses → K)
    (j j' : Fin rightClasses) : Prop :=
  RectRowProportional (fun b a => core a b) j j'

/-- Proportionality includes all zero rows in one class. -/
def rectRowSetoid
    (core : Fin leftClasses → Fin rightClasses → K) :
    Setoid (Fin leftClasses) where
  r := RectRowProportional core
  iseqv := by
    constructor
    · intro i
      refine ⟨1, one_ne_zero, ?_⟩
      intro j
      simp
    · intro i i' h
      obtain ⟨scalar, hscalar, hrow⟩ := h
      refine ⟨scalar⁻¹, inv_ne_zero hscalar, ?_⟩
      intro j
      calc
        core i' j = scalar⁻¹ * (scalar * core i' j) := by
          simp [hscalar]
        _ = scalar⁻¹ * core i j := by rw [← hrow j]
    · intro i i' i'' hii' hi'i''
      obtain ⟨first, hfirst, hrowFirst⟩ := hii'
      obtain ⟨second, hsecond, hrowSecond⟩ := hi'i''
      refine ⟨first * second, mul_ne_zero hfirst hsecond, ?_⟩
      intro j
      rw [hrowFirst j, hrowSecond j]
      ring

/-- The proportionality equivalence on the columns of a rectangular core. -/
def rectColumnSetoid
    (core : Fin leftClasses → Fin rightClasses → K) :
    Setoid (Fin rightClasses) :=
  rectRowSetoid (fun b a => core a b)

end SymPlGH.TwoSorted
