module

public import SymPlGH.Source.Fixed.FixedPairingChordAddressSearch

/-!
# Bounded execution of the decreasing chord switches

A round applies the first legal addressed switch. The iteration
stops at a missing address or its supplied budget. Starting with
at least the closed-curve count ensures every curve in a physical
component with boundary is open.
-/

@[expose] public section

namespace SymPlGH.Source.FixedPortPairing

open SymPlGH.Diagram

variable {code : ShapeCode}

def LegalChordSwitch.perform {pairing : FixedPortPairing code} (step : pairing.LegalChordSwitch) :
    FixedPortPairing code := step.val.apply pairing step.property.1

/-- Exactly this many addressed switches connect the two pairings. -/
inductive ChordSwitchSequence : FixedPortPairing code → ℕ → FixedPortPairing code → Prop
  | stop (pairing : FixedPortPairing code) : ChordSwitchSequence pairing 0 pairing
  | step {pairing result : FixedPortPairing code} {n : ℕ} (first : pairing.LegalChordSwitch)
      (rest : ChordSwitchSequence first.perform n result) : ChordSwitchSequence pairing (n+1) result

variable (well : code.WellFormed)

end SymPlGH.Source.FixedPortPairing
