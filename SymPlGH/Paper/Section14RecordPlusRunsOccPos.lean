module

public import Mathlib.Data.Nat.Notation

/-!
# The place of a letter of an occurrence

An occurrence `kd` of a string of `n` letters starts at the place `kd.1` and is reversed when `kd.2`; `occPos n kd p`
is the place of its letter `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- The place of the letter `p` of an occurrence `kd` of a string of `n` letters. -/
def occPos (n : ℕ) (kd : ℕ × Bool) (p : ℕ) : ℕ := if kd.2 then kd.1 + n - 1 - p else kd.1 + p

end SymPlGH.Paper.Section14Record
