module

public import SymPlGH.Source.Map.MapOrbitPortList
public import Mathlib.Data.List.Cycle

/-!
# Cyclic changes of orbit-row start

Two starting darts in one permutation orbit produce the same cyclic
row up to rotation. This applies to both moved cycles and singleton
fixed points in the map rotation.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation

/-- Orbit rows based at darts in the same cycle differ by a cyclic
rotation. -/
theorem orbitPortList_isRotated_of_sameCycle
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    {first second : Fin n}
    (hsame : rotation.SameCycle first second) :
    orbitPortList rotation first ~r
      orbitPortList rotation second := by
  by_cases hfixed : rotation first = first
  · have heq := Permutation.sameCycle_eq_of_fixed hsame hfixed
    subst second
    exact List.IsRotated.refl _
  · have hsecond : rotation second ≠ second := by
      intro hfixedSecond
      have heq := Permutation.sameCycle_eq_of_fixed
        hsame.symm hfixedSecond
      exact hfixed (heq.symm ▸ hfixedSecond)
    simp only [orbitPortList, hfixed, hsecond, ↓reduceIte]
    exact hsame.toList_isRotated

end SymPlGH.Source.MapCode
