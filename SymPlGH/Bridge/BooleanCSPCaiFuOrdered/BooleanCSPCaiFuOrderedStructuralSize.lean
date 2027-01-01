module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathCountProgram
public import SymPlGH.Statement.RawCodeSizeUpper

/-!
# Structural bit bound for valid EQc incidence codes

A valid code lists each edge on both shores. If its edge count, row
count, and labels are bounded by one natural, the complete framed
numeric code has a uniform quadratic bit bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The numeric code size is bounded by the cube of the structural size. -/
theorem caiFuNumericCode_size_le_structuralCube
    (code : RawCode) (bound : ℕ)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hedge : code.edgeCount ≤ bound)
    (hrows : code.left.length + code.right.length ≤ bound)
    (hleftLabels : ∀ row ∈ code.left, row.label ≤ bound)
    (hrightLabels : ∀ row ∈ code.right, row.label ≤ bound) :
    numericCodeBitEncoding.size code.toNumeric ≤
      256 * (bound + 1) ^ 3 := by
  have hleftPorts := sidePorts_length_of_count_one code.left hleft
  have hrightPorts := sidePorts_length_of_count_one code.right hright
  have hsource := encodeRawCode_length_le_structure code bound
    hleftLabels hrightLabels
  have hframe := rawCodeBitEncoding_size_le_encodeRawCode_length code
  have hsize : numericCodeBitEncoding.size code.toNumeric =
      rawCodeBitEncoding.size code := by
    simpa only [BitEncoding.size] using congrArg List.length
      (rawCode_toNumeric_encode code)
  rw [hsize]
  have hrowsBound : (7 + bound) *
      (code.left.length + code.right.length) ≤
      (7 + bound) * bound :=
    Nat.mul_le_mul_left _ hrows
  have hportsBound : (code.edgeCount + 1) *
      ((sidePorts code.left).length +
        (sidePorts code.right).length) ≤
      (bound + 1) * (2 * bound) := by
    rw [hleftPorts, hrightPorts]
    exact Nat.mul_le_mul
      (Nat.add_le_add_right hedge 1) (by omega)
  have hpolynomial :
      8 * (9 + bound + (7 + bound) * bound +
        (bound + 1) * (2 * bound)) ≤
      256 * (bound + 1) ^ 3 := by
    nlinarith [sq_nonneg (bound : ℤ)]
  omega

end SymPlGH.Bridge
