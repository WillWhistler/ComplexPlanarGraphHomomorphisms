module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricCubeBinarySeed
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSP

/-!
# Open CSP witnesses for the symmetric binary seed constructions

These literal witnesses use only the original ternary row and the
original unary ratio row. Their values are the two binary tables
selected by the symmetric seed algebra. An encoded planar compiler
must additionally place these occurrences in the host rotation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open scoped Classical BigOperators

/-- For a symmetric source, every allowed physical cyclic turn has
the same table. This identifies the cube-root Gram witness with the
original named ternary rather than a derived symbol. -/
theorem caiFuTernaryCyclicTurns_eq_of_symmetric
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (turns : Fin 3) :
    caiFuTernaryCyclicTurns turns table = table := by
  have hturn :
      caiFuTernaryPermute caiFuTernaryLastFirst table = table := by
    funext bits
    exact hsymmetric caiFuTernaryLastFirst bits
  fin_cases turns <;>
    simp [caiFuTernaryCyclicTurns, hturn]

end SymPlGH.Bridge
