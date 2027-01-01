module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedCopyTrace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScaledOneCap

/-!
# Ordered physical sections of a right table

A selected left delta pin removes one physical right port. The two
cyclic rotations retain the `Fin.removeNth` order of all other ports.
The one pin may have a nonzero scale, which stays in the exact table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The zero section at an arbitrary ordered physical port. -/
def caiFuActualOrderedZeroSection (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : CaiFuZeroPinResource palette)
    (port : Fin (k + 2)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  let rotated := (source.rotateN (k + 1 - port.val)).relabelColour
    (caiFuAllNegative_rotateWord (k + 1 - port.val) (k + 2))
  let capped := caiFuActualZeroCapLast palette k rotated zero_pin
  (capped.rotateN port.val).relabelColour
    (caiFuAllNegative_rotateWord port.val (k + 1))

/-- The one section, retaining the scalar of an actual left one pin. -/
def caiFuActualOrderedOneSection (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (port : Fin (k + 2)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  let rotated := (source.rotateN (k + 1 - port.val)).relabelColour
    (caiFuAllNegative_rotateWord (k + 1 - port.val) (k + 2))
  let capped := caiFuActualScaledOneCapLast palette k rotated onePin
  (capped.rotateN port.val).relabelColour
    (caiFuAllNegative_rotateWord port.val (k + 1))

/-- Pinning one port of a right boundary to one gives, up to the pin's scalar, the source value
    with one inserted at that port, the other ports kept in order. -/
theorem caiFuActualOrderedOneSection_value (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : K)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (port : Fin (k + 2)) (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualOrderedOneSection k source onePin port).sourceValue bits =
      source.sourceValue (Fin.insertNth port 1 bits) * scalar := by
  rw [caiFuActualOrderedOneSection,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    caiFuActualScaledOneCapLast_value palette k _ onePin scalar hpin]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuOrderedCopyTrace_assignment k port bits 1]

end SymPlGH.Bridge
