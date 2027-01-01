module

public import SymPlGH.Source.Map.MapOrbitPortList

/-!
# Rotating a cyclic orbit row to put one dart last

Starting a permutation orbit row at the successor of a chosen dart
places that dart in the final position, including singleton orbits.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- An orbit port list starts at its seed. -/
theorem orbitPortList_head
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    (seed : Fin n) :
    (orbitPortList rotation seed).head
        (by
          have hpos := orbitPortList_nonempty rotation seed
          intro hnil
          simp [hnil] at hpos) = seed := by
  by_cases hfixed : rotation seed = seed
  · simp [orbitPortList, hfixed]
  · have hsupport : seed ∈ rotation.supportFinset :=
      Equiv.Perm.mem_supportFinset_iff.mpr hfixed
    have hfirst := Equiv.Perm.toList_getElem_zero
      rotation seed hsupport
    simpa [orbitPortList, hfixed, List.head_eq_getElem] using
      hfirst

end SymPlGH.Source.MapCode
