module

public import SymPlGH.Paper.Census.ParityCheck

/-!
# The first parity check, split by its first vector

For a code with many harmonic masks the quadruples of `fourCheck` are checked separately for
each first mask (`fourFrom`, `fourCheck_eq_true_of_fourFrom`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

namespace ParityCheck

/-- The quadruples of `fourCheck` with first mask `a`. -/
def fourFrom (g : GraphCode) (a : ℕ) : Bool :=
  (harmMasks g).all fun b => (harmMasks g).all fun c => (harmMasks g).all fun d =>
    cutB g [a, b, c, d] % 2 == 0

theorem fourCheck_eq_true_of_fourFrom (g : GraphCode) (H : List ℕ) (hH : harmMasks g = H)
    (h : ∀ a ∈ H, fourFrom g a = true) : fourCheck g = true := by
  unfold fourCheck
  rw [List.all_eq_true]
  intro a ha
  rw [hH] at ha
  have := h a ha
  unfold fourFrom at this
  exact this

end ParityCheck

end SymPlGH.Paper.Census
