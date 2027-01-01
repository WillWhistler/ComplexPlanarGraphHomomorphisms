module

public import SymPlGH.Source.Map.MapPermutations

/-!
# Face-walk certificates for map corners

An explicit positive-length face walk in the executable `faceRotation`
table certifies membership in one face orbit of the proof-side
permutation.  This is useful for checking fixed planar gadget ports by
small table computations.
-/

@[expose] public section

namespace SymPlGH.Source

namespace MapCode

/-- A power of the face permutation applied to a dart is the iterated face step. -/
theorem facePermutation_pow_apply_eq_iterate
    (code : MapCode) (hwell : code.WellFormed)
    (count : ℕ) (dart : Fin code.dartCount) :
    ((code.facePermutation hwell) ^ count) dart =
      (code.faceRotation^[count]) dart := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        facePermutation_apply,
        Function.iterate_succ_apply']

/-- A literal finite face walk yields a same-face certificate. -/
theorem sameFace_of_faceRotation_iterate
    (code : MapCode) (hwell : code.WellFormed)
    (count : ℕ) (first second : Fin code.dartCount)
    (hwalk : (code.faceRotation^[count]) first = second) :
    (code.facePermutation hwell).SameCycle first second := by
  refine ⟨(count : ℤ), ?_⟩
  rw [zpow_natCast, code.facePermutation_pow_apply_eq_iterate hwell]
  exact hwalk

end MapCode

end SymPlGH.Source
