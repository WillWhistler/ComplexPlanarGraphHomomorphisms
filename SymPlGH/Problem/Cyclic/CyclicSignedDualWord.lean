module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareTwoEndReaders
public import SymPlGH.Problem.Native.NativeSingletonWordCancellation

/-!
# The two native orientations of a signed left cut

The signed edge outputs the positive left square carrier.
The site's original output is its dual. The edge enclosure uses
the conjugate transpose of the double edge, while the site uses
the genuine dual of the double edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "K" => P.field.K
local notation "N" => Fin q
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "L" => one[false]
local notation "W" => one[true]
local notation "pinL" => decoderOutput false
local notation "pinR" => decoderOutput true
private abbrev two := ((2 : ℕ) : R.PortCurrent)

variable (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ i x, P.leftFields.get (M.leftLabel i) x = conj (P.leftFields.get i x))
    (right : ∀ i y, P.rightFields.get (M.rightLabel i) y = conj (P.rightFields.get i y))

end SymPlGH.TwoSorted.FieldReaderCycle
