module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import Mathlib.Tactic.Abel

/-!
# A homogeneous Smith coset is the span of its printed generators

The Smith solver returns an affine coset even for a homogeneous
system. Once zero belongs to the returned coset, its offset lies in
the printed generator span. Membership then equals membership in the
range of the typed generator homomorphism.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- A canonical coefficient vector written as natural residues is
read back as the same typed vector. -/
theorem cosetTypedVector_ofFn_val
    (modulus width : ℕ) [NeZero modulus]
    (coefficients : Fin width → ZMod modulus) :
    cosetTypedVector modulus width
        (List.ofFn fun i : Fin width =>
          (coefficients i).val) = coefficients := by
  funext coordinate
  simp [cosetTypedVector]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
