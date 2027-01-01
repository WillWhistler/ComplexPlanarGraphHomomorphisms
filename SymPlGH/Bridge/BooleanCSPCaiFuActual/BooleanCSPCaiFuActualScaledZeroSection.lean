module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedSections
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauSupportSplit

/-!
# An ordered zero section from an actual scaled pin

The basic ordered section uses a named unit δ₀ row. The section here
closes the same physical port using any actual left one-port boundary
with table `scalar · δ₀`, retaining the scalar and port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The ordered zero section obtained from a source boundary and a scaled zero pin. -/
def caiFuActualOrderedScaledZeroSection (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (port : Fin (k + 2)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  let capped := caiFuActualFreeUnaryCapAfterRotation palette k
    (k + 1 - port.val) source zero_pin
  (capped.rotateN port.val).relabelColour
    (caiFuAllNegative_rotateWord port.val (k + 1))

/-- Exact ordered zero section; every supported coefficient receives
the same nonzero pin scalar. -/
theorem caiFuActualOrderedScaledZeroSection_value (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : K)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (port : Fin (k + 2))
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualOrderedScaledZeroSection
      k source zero_pin port).sourceValue bits =
      source.sourceValue (Fin.insertNth port 0 bits) * zeroScalar := by
  rw [caiFuActualOrderedScaledZeroSection,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    caiFuActualFreeUnaryCapAfterRotation_delta
      palette k (k + 1 - port.val) source zero_pin 0 zeroScalar hzero]
  rw [caiFuOrderedCopyTrace_assignment k port bits 0]

/-- Affine support ignores the nonzero scalar of an actual zero
section; this is the exact support interface used by the tableau. -/
theorem caiFuActualOrderedScaledZeroSection_affineSupport_iff
    (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : K) (hzeroScalar : zeroScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (port : Fin (k + 2)) :
    SymPlGH.GHStatement.IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedScaledZeroSection
          k source zero_pin port).sourceValue⟩ ↔
      SymPlGH.GHStatement.IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt source.sourceValue port 0⟩ := by
  let physical :=
    (caiFuActualOrderedScaledZeroSection k source zero_pin port).sourceValue
  let sec := caiFuBooleanSectionAt source.sourceValue port 0
  have hnonzero (bits : Fin (k + 1) → Fin 2) :
      physical bits ≠ 0 ↔ sec bits ≠ 0 := by
    rw [show physical bits = sec bits * zeroScalar by
      exact caiFuActualOrderedScaledZeroSection_value
        k source zero_pin zeroScalar hzero port bits]
    exact mul_ne_zero_iff_right hzeroScalar
  exact ⟨isBinaryAffineSupport_of_sameNonzero physical sec hnonzero,
    isBinaryAffineSupport_of_sameNonzero sec physical
      (fun bits => (hnonzero bits).symm)⟩

end SymPlGH.Bridge
