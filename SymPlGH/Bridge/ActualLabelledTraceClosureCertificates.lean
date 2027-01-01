module

public import SymPlGH.Bridge.ActualLabelledPositiveWordSize
public import SymPlGH.Bridge.ActualLabelledReindexMachine
public import SymPlGH.Core.PortOrder

/-!
# Certificate labels through the two parity-deposit joins

Each intermediate formal boundary carries a specific actual palette
certificate. The equations here expose that certificate without
unfolding the complete signed value proof.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH.Statement
open SymPlGH.Diagram

namespace PaletteFormalBoundary

variable {F : Type} [Field F] {d m : ℕ}
variable {palette : Palette F d} {word : Fin m → Bool}

/-- Relabelling the colour word does not change the labelled code of a boundary diagram. -/
theorem relabelColour_labelledCode
    {newWord : Fin m → Bool}
    (h : word = newWord)
    (diagram : PaletteFormalBoundary palette word) :
    (diagram.relabelColour h).cert.labelledCode =
      diagram.cert.labelledCode := by
  cases h
  rfl

/-- Closing two adjacent boundary points of different colours canonically gives the labelled code
    obtained by closing that pair in the certificate. -/
theorem closeAdjacentCanonical_labelledCode
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin m)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate m).symm first = third)
    (hsecond : (finRotate m).symm second = first)
    (hcolour : word first ≠ word second) :
    (diagram.closeAdjacentCanonical first second third
      hdistinct hthirdFirst hthirdSecond hfirst hsecond
      hcolour).cert.labelledCode =
      (diagram.cert.closePair first second hdistinct
        (diagram.boundaryColour_ne_of_word_ne first second
          hcolour)).labelledCode := by
  rw [closeAdjacentCanonical]
  rw [relabelColour_labelledCode]
  rfl

end PaletteFormalBoundary

variable {K : Type} [Field K] {d : ℕ} {Γ : Grading d}
variable {sort : Fin Γ.sortCount} {epsilonColour : Fin 2 → Bool}

end SymPlGH.Bridge
