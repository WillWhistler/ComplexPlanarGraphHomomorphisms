module

public import SymPlGH.Complexity.TM2.FramedListLength.Bounds

/-!
# Standard endpoint for framed-list length

The finite framing scanner, exact canonical counter run, quadratic bit-time
bound, and binary output-size theorem are packaged here under SymPlGH's
standard polynomial-time endpoint.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2FramedListLength

open Turing
open SymPlGH.Complexity.TM2Run

/-- Explicit standard-machine witness for the physical length of a
self-delimiting semantic list. -/
noncomputable def lengthPolytimeWitness
    {α : Type}
    (encoding : BitEncoding α) :
    Turing.TM2ComputableInPolyTime
      (inputEncoding encoding).encode
      outputEncoding.encode
      lengthValues where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := lengthTimePolynomial
  outputsFun values := by
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((inputEncoding encoding).encode
              values).length
            lengthTimePolynomial)
        (length_evalsInTime encoding values)
        (by
          rw [lengthTimePolynomial_eval]
          simpa [BitEncoding.size] using
            lengthTime_le encoding values)
    convert run using 1 <;> simp

/-- Framed semantic list length is polynomial-time under every element
encoding, with no inspection of element payloads. -/
theorem length_polytime
    {α : Type}
    (encoding : BitEncoding α) :
    PolytimeComputable
      (inputEncoding encoding)
      outputEncoding
      lengthValues :=
  ⟨lengthPolytimeWitness encoding⟩

end SymPlGH.Complexity.TM2FramedListLength
