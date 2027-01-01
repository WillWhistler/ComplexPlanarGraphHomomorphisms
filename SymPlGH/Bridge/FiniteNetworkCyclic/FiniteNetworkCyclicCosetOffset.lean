module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract

/-!
# Base point of a canonical cyclic coset

A nonempty canonical coset always contains its printed offset, using
zero generator coefficients. This supplies a concrete solution word
for fixed-modulus search readouts.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The canonical offset of a valid coset belongs to that coset. -/
theorem CosetValid.offset_mem
    {modulus : ℕ} {coset : CosetWord}
    (hvalid : CosetValid modulus coset) :
    CosetContains modulus coset coset.2.1 := by
  refine ⟨hvalid, hvalid.2.1, hvalid.2.2.1,
    List.replicate coset.2.2.length 0, by simp, ?_, ?_⟩
  · simp [hvalid.1]
  · intro coordinate
    have hindex : coordinate.val < coset.2.1.length := by
      rw [hvalid.2.1]
      exact coordinate.isLt
    have hvalue : coset.2.1[coordinate.val] < modulus :=
      hvalid.2.2.1 _ (List.getElem_mem hindex)
    simp only [List.getElem?_eq_getElem hindex, Option.getD_some]
    have hzero :
        ((List.range coset.2.2.length).map fun generator =>
          ((List.replicate coset.2.2.length 0)[generator]?.getD 0) *
            ((coset.2.2[generator]?.getD [])[coordinate.val]?.getD 0)).sum = 0 := by
      simp
    rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt hvalue]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
