module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardCosetProgram

/-!
# Exact forward column coset printing on valid words

The negated source scalar represents the inverse-shear coefficient.
On valid cosets, the framed printer agrees with the algebraic forward
transport and preserves the exact membership predicate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The source-paid numeric negation has the intended modular value. -/
theorem negatedScalar_cast
    (modulus scalar : ℕ) (hpositive : 0 < modulus) :
    ((negatedScalar modulus scalar : ℕ) : ZMod modulus) =
      -(scalar : ZMod modulus) := by
  have hle : scalar % modulus ≤ modulus :=
    Nat.le_of_lt (Nat.mod_lt scalar hpositive)
  simp [negatedScalar, Nat.cast_sub hle, ZMod.natCast_mod]

/-- The forward word printer outputs the exact algebraic forward
shear whenever the input row is canonical and dimension matched. -/
theorem cyclicColumnForwardFramedWordProgram_run_eq
    (modulus count scalar : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (hdistinct : source ≠ target)
    (word : List ℕ)
    (hlength : word.length = count)
    (hbound : ∀ value ∈ word, value < modulus) :
    (cyclicColumnForwardFramedWordProgram modulus).run
        (((scalar, source.val), target.val), word) =
      columnForwardWord modulus count hpositive source target
        (scalar : ZMod modulus) hdistinct word := by
  rw [cyclicColumnForwardFramedWordProgram_run]
  rw [columnBackwardFramedWord_eq modulus count
    (negatedScalar modulus scalar) hpositive source target
      hdistinct word hlength hbound]
  rw [negatedScalar_cast modulus scalar hpositive]
  rfl

/-- On valid cosets, the standard TM2 output is exactly the printed
forward shear used in the algebraic membership theorem. -/
theorem cyclicColumnForwardCosetProgram_run_eq
    (modulus scalar : ℕ)
    (coset : CosetWord) (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (hdistinct : source ≠ target) :
    (cyclicColumnForwardCosetProgram modulus).run
        (((scalar, source.val), target.val), coset) =
      columnForwardCoset modulus coset hvalid.1 source target
        (scalar : ZMod modulus) hdistinct := by
  rw [cyclicColumnForwardCosetProgram_run]
  have hback := cyclicColumnBackwardCosetProgram_run_eq modulus
    (negatedScalar modulus scalar) coset hvalid source target hdistinct
  rw [cyclicColumnBackwardCosetProgram_run] at hback
  rw [hback, negatedScalar_cast modulus scalar hvalid.1]
  rfl

/-- Membership in the source-paid forward-printed coset is exactly
membership in the original coset after the matching forward label
word printer. -/
theorem cyclicColumnForwardCosetProgram_contains_iff
    (modulus scalar : ℕ)
    (coset : CosetWord) (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (hdistinct : source ≠ target)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus) :
    CosetContains modulus
        ((cyclicColumnForwardCosetProgram modulus).run
          (((scalar, source.val), target.val), coset))
        ((cyclicColumnForwardFramedWordProgram modulus).run
          (((scalar, source.val), target.val), labels)) ↔
      CosetContains modulus coset labels := by
  rw [cyclicColumnForwardCosetProgram_run_eq modulus scalar coset hvalid
    source target hdistinct,
    cyclicColumnForwardFramedWordProgram_run_eq modulus coset.1 scalar
      hvalid.1 source target hdistinct labels hlength hbound]
  exact columnForwardCoset_contains_iff modulus coset hvalid source
    target (scalar : ZMod modulus) hdistinct labels hlength hbound

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
