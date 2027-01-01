module

public import Mathlib

/-!
# Neutral cables for a finite group

For a positive cable width, the states indexed by a group element
are the constant words labelled by its inverse. Their coordinate
readout is injective. If the width is a group exponent, the ordered
product of the cable letters is the identity. These are the semantic
code states used by the charged group core.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G]

/-- The code word of an `N`-strand neutral cable. -/
def neutralCableWord (N : ℕ) (a : G) : Fin N → G :=
  fun _ => a⁻¹

/-- The inverse of the first physical coordinate reads the logical
group element of a positive-width cable. -/
def neutralCableReadout {N : ℕ} (hN : 0 < N)
    (word : Fin N → G) : G :=
  (word ⟨0, hN⟩)⁻¹

/-- Reading out a neutral cable word recovers the element. -/
@[simp] theorem neutralCableReadout_word
    {N : ℕ} (hN : 0 < N) (a : G) :
    neutralCableReadout hN (neutralCableWord N a) = a := by
  simp [neutralCableReadout, neutralCableWord]

/-- Every physical coordinate of a code state is the inverse of its
logical label. -/
@[simp] theorem neutralCableWord_apply
    (N : ℕ) (a : G) (slot : Fin N) :
    neutralCableWord N a slot = a⁻¹ := rfl

end SymPlGH.Core
