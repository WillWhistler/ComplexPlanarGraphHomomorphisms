module

public import SymPlGH.Source.Permutation.PermutationCanonicalOrbitNumbering

/-!
# Membership in a canonically numbered rotation orbit

A point belongs to the forward orbit word at its least-dart orbit
number. The same statement works for a supplied equal orbit number.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Source.Permutation

/-- A point lies in the orbit of the seed with its canonical orbit index. -/
theorem mem_orbitPortList_of_canonicalOrbitIndex_eq
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    (point : Fin n)
    (index : Fin (canonicalOrbitSeeds rotation).length)
    (hindex : canonicalOrbitIndex rotation point = index) :
    point ∈ MapCode.orbitPortList rotation
      ((canonicalOrbitSeeds rotation).get index) := by
  apply (MapCode.mem_orbitPortList_iff_sameCycle
    rotation _ point).2
  have hquot :
      (⟦(canonicalOrbitSeeds rotation).get index⟧ :
        OrbitQuotient rotation) = ⟦point⟧ := calc
    (⟦(canonicalOrbitSeeds rotation).get index⟧ :
        OrbitQuotient rotation) =
      canonicalOrbitEquiv rotation index := rfl
    _ = canonicalOrbitEquiv rotation
        (canonicalOrbitIndex rotation point) := by rw [hindex]
    _ = ⟦point⟧ := canonicalOrbitEquiv_apply_index rotation point
  exact Quotient.exact hquot

end SymPlGH.Source
