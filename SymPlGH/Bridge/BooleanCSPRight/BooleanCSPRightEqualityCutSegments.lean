module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityUnchangedLeftRotation
/-!
# Exact two-segment form of the physical equality cut

The selected left-row cut starts immediately after its chosen port.
The remaining ordered row is the old suffix followed by the old
prefix, with the two selected edge IDs removed and shifted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- At any cut within a row, left rotation is exactly suffix then
prefix, including an empty or singleton row. -/
theorem rightEquality_rotateLeft_eq_drop_append_take
    {α : Type*} (ports : List α) (cut : ℕ)
    (hcut : cut ≤ ports.length) :
    ports.rotateLeft cut = ports.drop cut ++ ports.take cut := by
  by_cases hsmall : ports.length ≤ 1
  · have hlength : ports.length = 0 ∨ ports.length = 1 := by omega
    rcases hlength with hzero | hone
    · have hnil : ports = [] := List.length_eq_zero_iff.mp hzero
      subst ports
      simp
    · obtain ⟨entry, hsingle⟩ := List.length_eq_one_iff.mp hone
      subst ports
      have hcutCases : cut = 0 ∨ cut = 1 := by omega
      rcases hcutCases with rfl | rfl <;>
        simp [List.rotateLeft]
  · by_cases hlt : cut < ports.length
    · simp [List.rotateLeft, hsmall, Nat.mod_eq_of_lt hlt]
    · have hfull : cut = ports.length := by omega
      subst cut
      simp [List.rotateLeft, hsmall]

end SymPlGH.Bridge
