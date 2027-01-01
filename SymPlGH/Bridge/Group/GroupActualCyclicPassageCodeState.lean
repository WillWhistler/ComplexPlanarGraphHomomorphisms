module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
/-!
# Encoded state recurrence for actual cyclic charged passages

A state records the ordered physical group labels and a cable charge.
One actual passage rotates the first physical label to the end and
changes the charge by its inverse. The full recurrence retains the
named actual gate resources and the exact ordered boundary table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Ordered physical labels and one charged cable label. -/
structure CyclicPassageCodeState (G : Type) (a : ℕ) where
  physical : Fin (a+1) → G
  charge : G

/-- The positive boundary assignment represented by a code state. -/
def CyclicPassageCodeState.assignment (a k : ℕ)
    (basis : G ≃ Domain d)
    (state : CyclicPassageCodeState G a) :
    Fin (a+((k+1)+1)) → Domain d :=
  (Fin.append (basis ∘ state.physical)
    (fun _ : Fin (k+1) => basis state.charge⁻¹)) ∘
      Fin.cast (by omega : a+((k+1)+1) = (a+1)+(k+1))

/-- Reverse the cyclic cut after one actual mirror passage. -/
def CyclicPassageCodeState.advance (a : ℕ)
    (state : CyclicPassageCodeState G a) :
    CyclicPassageCodeState G a where
  physical := Fin.snoc (Fin.tail state.physical) (state.physical 0)
  charge := state.charge * (state.physical 0)⁻¹

end SymPlGH.Bridge
