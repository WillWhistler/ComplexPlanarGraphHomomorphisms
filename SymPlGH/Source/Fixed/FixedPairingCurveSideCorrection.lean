module

public import SymPlGH.Source.Fixed.FixedPairingCurveIndicator
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapModTwoComplex
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Source.Fixed.FixedPairingCurveLocalSide
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
/-!
# Side certificate from a face potential and alternating correction

The planar face potential changes by the selected curve indicator across
a physical reference edge. An alternating correction cancels that edge
change and the corresponding extra endpoint term on a local matched
pass. Their sum gives the exact Boolean side certificate. The finite
two-matching colouring theorem supplying the correction is stated
separately, so this file does not hide that remaining construction.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical

/-- The exact correction equations needed on actual shape flags.
Outside the selected complete component the right-hand side is zero. -/
structure CompleteCurveAlternatingCorrection
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (start : Fin code.flag_count) where
  bit : Fin code.flag_count → ZMod 2
  edge_toggle : ∀ flag,
    bit (code.pairing flag) + bit flag =
      curveComponentIndicator pairing start flag
  mate_toggle : ∀ vertex port,
    bit (code.portFlag vertex (pairing.mate vertex port)) +
      bit (code.portFlag vertex port) =
        curveComponentIndicator pairing start
          (code.portFlag vertex port)

end SymPlGH.Source
