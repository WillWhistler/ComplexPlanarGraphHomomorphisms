module

public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Encoding.Basic

/-!
# Fixed-modulus residue conversion

The binary long-division machine prints the canonical remainder. Its
natural encoding is byte-for-byte the encoding of the corresponding
element of `Fin modulus`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Convert an arbitrary binary natural to its canonical residue for
one fixed positive modulus in standard TM2 polynomial time. -/
noncomputable def canonicalResidueProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program ℕ (Fin modulus)
      natBitEncoding (finBitEncoding modulus) := by
  let divisor : Program ℕ ℕ natBitEncoding natBitEncoding :=
    constant natBitEncoding natBitEncoding modulus
  let raw : Program ℕ ℕ natBitEncoding natBitEncoding :=
    (projectSecond natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp
        ((Program.identity natBitEncoding).fanout divisor))
  exact {
    run := fun value =>
      ⟨value % modulus, Nat.mod_lt _ hpositive⟩
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := fun value : ℕ =>
          (⟨value % modulus, Nat.mod_lt _ hpositive⟩ : Fin modulus))
        (raw := raw.outputSize)
      · intro value
        rfl
      · intro value
        simp [raw, divisor, constant_run]
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := fun value : ℕ =>
          (⟨value % modulus, Nat.mod_lt _ hpositive⟩ : Fin modulus))
        (raw := raw.polytime)
      · intro value
        rfl
      · intro value
        simp [raw, divisor, constant_run]
  }

/-- The residue program reduces a value modulo the modulus. -/
@[simp] theorem canonicalResidueProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus) (value : ℕ) :
    (canonicalResidueProgram modulus hpositive).run value =
      ⟨value % modulus, Nat.mod_lt _ hpositive⟩ :=
  rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
