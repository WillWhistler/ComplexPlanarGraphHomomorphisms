module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnaryBinaryEncodedHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuVirtualEqualityNonsingularPublicHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightHadamardUnary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Exact payment of a right unary on the Hadamard parity shore

For `t = (1-w)/(1+w)`, the inverse-Hadamard image of the literal
projective unary `[1,t]` is `[1,w]/(1+w)`. Thus a physical right unary
`a[1,w]` pays for that appended transformed row with scalar
`a(1+w)` per occurrence. The structured query below performs the
physical substitution and scalar recovery within one fixed parity
presentation; a raw instance compiler for a uniform unrestricted-EQc
source is not part of this file.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The literal transformed projective row has the original
projective weight after paying its denominator. -/
theorem caiFuRightHadamard_projective_inverse_table
    {F : Type} [Field F] [CharZero F]
    (w : F) (hplus : 1 + w ≠ 0) (state : Fin 2) :
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      (caiFuProjectiveUnarySignature
        ((1 - w) / (1 + w)))).table ![state] =
      (1 + w)⁻¹ * (if state = 0 then 1 else w) := by
  rw [caiFuProjectiveRightUnary_hadamard_table]
  fin_cases state <;> simp <;> field_simp <;> ring

/-- An actual right unary `a[1,w]` is exactly `a(1+w)` times the
appended Hadamard-shore row, with every field factor retained. -/
theorem caiFuActualRightUnary_paysHadamardProjective
    {F : Type} [Field F] [CharZero F]
    {palette : Palette F 2}
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (a w : F) (hplus : 1 + w ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        a * (if state = 0 then 1 else w))
    (ports : Fin 1 → Fin 2) :
    actual.sourceValue ports =
      (a * (1 + w)) *
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := F))
          (caiFuProjectiveUnarySignature
            ((1 - w) / (1 + w)))).table ports := by
  have hports : ports = ![ports 0] := by
    funext i
    fin_cases i
    rfl
  rw [hports, htable,
    caiFuRightHadamard_projective_inverse_table w hplus]
  have hcases : ports 0 = 0 ∨ ports 0 = 1 := by omega
  rcases hcases with h | h
  · simp [h, hplus]
  · simp [h]
    field_simp

/-- The physical original-palette unary eliminates every occurrence
of the temporary transformed row by one paid planar query. -/
noncomputable def caiFuActualRightUnaryHadamardProjectiveFiniteQuery
    (P : Presentation 2) [CharZero P.K]
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (a w : P.K) (ha : a ≠ 0)
    (hplus : 1 + w ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        a * (if state = 0 then 1 else w)) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (caiFuProjectiveUnarySignature
            ((1 - w) / (1 + w)))]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (caiFuProjectiveUnarySignature
            ((1 - w) / (1 + w)))]))
      (planarHolantTarget P) :=
  caiFuRightSignatureStructuredFiniteQuery P _ actual
    (a * (1 + w)) (mul_ne_zero ha hplus)
    (caiFuActualRightUnary_paysHadamardProjective
      actual a w hplus htable)

end SymPlGH.Bridge
