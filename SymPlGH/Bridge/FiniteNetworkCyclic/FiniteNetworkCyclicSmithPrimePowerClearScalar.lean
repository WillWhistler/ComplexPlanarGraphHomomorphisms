module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotSelectorExhaustive
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Canonical clearing scalar for a prime-power pivot

The fixed modulus permits a finite table on canonical pivot and target
entries. Its output is the canonical residue of the row or column
addition scalar. The arithmetic proof uses the common valuation of a
minimum-valuation pivot and does not change the pivot coefficient.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithPrimePowerClearScalar := natBitEncoding
abbrev Pair_finiteNetworkCyclicSmithPrimePowerClearScalar := prodBitEncoding N_finiteNetworkCyclicSmithPrimePowerClearScalar N_finiteNetworkCyclicSmithPrimePowerClearScalar

/-- Negative quotient times the inverse unit factor, represented by
its canonical residue in the fixed prime-power ring. -/
noncomputable def primePowerClearScalar
    (p exponent pivot entry : ℕ) : ℕ :=
  (-( ((entry / p ^ truncatedPVal p exponent pivot : ℕ) :
      ZMod (p ^ exponent)) *
      ((Nat.divMaxPow pivot p : ℕ) : ZMod (p ^ exponent))⁻¹)).val

/-- A fixed finite canonical-pair table, with zero for malformed pairs. -/
noncomputable def primePowerClearScalarProgram
    (p exponent : ℕ) : Program (ℕ × ℕ) ℕ Pair_finiteNetworkCyclicSmithPrimePowerClearScalar N_finiteNetworkCyclicSmithPrimePowerClearScalar :=
  fixedFiniteValueTableProgram Pair_finiteNetworkCyclicSmithPrimePowerClearScalar N_finiteNetworkCyclicSmithPrimePowerClearScalar
    ((List.range (p ^ exponent)).product
      (List.range (p ^ exponent)))
    (fun pair => primePowerClearScalar p exponent pair.1 pair.2) 0

/-- For a pivot and an entry that are residues below `p ^ exponent`, the clearing-scalar program
    returns `primePowerClearScalar p exponent pivot entry`. -/
theorem primePowerClearScalarProgram_canonical
    (p exponent pivot entry : ℕ)
    (hpivot : pivot < p ^ exponent)
    (hentry : entry < p ^ exponent) :
    (primePowerClearScalarProgram p exponent).run
        (pivot, entry) =
      primePowerClearScalar p exponent pivot entry := by
  apply fixedFiniteValueTableProgram_mem
  exact List.mem_product.mpr
    ⟨List.mem_range.mpr hpivot, List.mem_range.mpr hentry⟩

/-- Every common-factor entry clears against a nonzero canonical
prime-power pivot. The printed scalar is used directly by the dense
row and column addition programs. -/
theorem primePowerClearScalar_clears
    (p exponent pivot entry : ℕ)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hpivotNonzero : pivot ≠ 0)
    (hpivotCanonical : pivot < p ^ exponent)
    (hdiv : p ^ truncatedPVal p exponent pivot ∣ entry) :
    (entry : ZMod (p ^ exponent)) +
      (primePowerClearScalar p exponent pivot entry :
        ZMod (p ^ exponent)) *
        (pivot : ZMod (p ^ exponent)) = 0 := by
  obtain ⟨_, hpivotFactor, hunit⟩ :=
    canonicalPrimePowerEntry_unitFactor p exponent pivot hp
      hexponent hpivotNonzero hpivotCanonical
  have hentryFactor :
      entry = p ^ truncatedPVal p exponent pivot *
        (entry / p ^ truncatedPVal p exponent pivot) := by
    exact (Nat.mul_div_cancel' hdiv).symm
  have hinverse := ZMod.inv_mul_of_unit
    ((Nat.divMaxPow pivot p : ℕ) : ZMod (p ^ exponent)) hunit
  haveI : NeZero (p ^ exponent) :=
    ⟨pow_ne_zero _ hp.ne_zero⟩
  have hscalar :
      (primePowerClearScalar p exponent pivot entry :
        ZMod (p ^ exponent)) =
        -( ((entry / p ^ truncatedPVal p exponent pivot : ℕ) :
            ZMod (p ^ exponent)) *
          ((Nat.divMaxPow pivot p : ℕ) : ZMod (p ^ exponent))⁻¹) := by
    exact ZMod.natCast_zmod_val _
  have hentryCast :
      (entry : ZMod (p ^ exponent)) =
        (p ^ truncatedPVal p exponent pivot : ZMod (p ^ exponent)) *
          (entry / p ^ truncatedPVal p exponent pivot : ℕ) := by
    conv_lhs => rw [hentryFactor]
    push_cast
    ring
  have hpivotCast :
      (pivot : ZMod (p ^ exponent)) =
        (p ^ truncatedPVal p exponent pivot : ZMod (p ^ exponent)) *
          (Nat.divMaxPow pivot p : ℕ) := by
    conv_lhs => rw [hpivotFactor]
    push_cast
    ring
  rw [hscalar, hentryCast, hpivotCast]
  calc
    _ =
      (p ^ truncatedPVal p exponent pivot : ZMod (p ^ exponent)) *
        (entry / p ^ truncatedPVal p exponent pivot : ℕ) *
          (1 - ((Nat.divMaxPow pivot p : ℕ) : ZMod (p ^ exponent))⁻¹ *
            (Nat.divMaxPow pivot p : ℕ)) := by ring
    _ = 0 := by rw [hinverse]; ring

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
