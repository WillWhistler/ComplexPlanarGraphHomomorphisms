module

public import SymPlGH.Problem.Matching.MatchingNumericMaskedSkewCorrect

/-!
# Physical Boolean masks and finite labelled-edge support

These identities translate the fixed-width list edited by the standard
TM2 selector into the finite edge set used by the Pfaffian proof.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open scoped Classical

/-- The all-true mask keeps every edge. -/
theorem bitKeepFinset_replicate_true (e : ℕ) :
    bitKeepFinset (e := e) (List.replicate e true) =
      Finset.univ := by
  ext edge
  simp [bitKeepFinset]

/-- Setting a mask bit to false removes that edge. -/
theorem bitKeepFinset_set_false
    {e : ℕ} (bits : List Bool)
    (hlength : bits.length = e)
    (edge : Fin e) :
    bitKeepFinset (bits.set edge.val false) =
      (bitKeepFinset bits).erase edge := by
  ext row
  have hrow : row.val < bits.length := by
    simpa only [hlength] using row.isLt
  rw [mem_bitKeepFinset, Finset.mem_erase,
    mem_bitKeepFinset]
  rw [List.getElem?_set_of_lt false bits hrow]
  by_cases heq : edge = row
  · subst row
    simp
  · have hne : edge.val ≠ row.val :=
      fun h => heq (Fin.ext h)
    simp [hne, Ne.symm heq]

end SymPlGH.Problem.Matching
